import Force
namespace Ladder
open Theta Mode
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
variable {n i j k p q r : Nat} {m l s : B}

def skip (n : Nat) (m : B) (i : Nat) :=
  (if i=0 then m.a.p else 0) + (if i+1=n then m.a.q else 0)
def freeGap (n : Nat) (m : B) (d : Bool) (i : Nat) :=
  1-m.x i-(if d then skip n m i else 0)
def del (n : Nat) (m : B) (d : Bool) : B :=
  ⟨⟨0,if d then 1-m.a.c else 0,0,0⟩,
    fun i => if d=true ∨ i<2 then freeGap n m d i else 0,
    fun i => if d=true ∨ i<2 then 0 else freeGap n m d i,
    fun i => if i%2=1 then 1-m.v i else 0⟩
theorem skipTotal (hn : 4≤n) (m : B) : num n (skip n m) = m.a.p+m.a.q := by
  have g : num (n-1) (skip n m) = num (n-1) (fun i => if i=0 then m.a.p else 0) := by
    apply numEq
    intro i hi
    simp [skip,show i+1≠n by omega]
  have u := step (n-1) (skip n m)
  rw [show n-1+1=n by omega,g,sumHead (n:=n-1) (fun i => if i=0 then m.a.p else 0) (by omega) (by intro z hz; simp [show z≠0 by omega])] at u
  simpa [skip,show n-1≠0 by omega,show n-1+1=n by omega] using u
theorem noPay (hn : 4≤n) (f : Fit n m) (a : Valid m.a o) (i : Nat) (hi : i<n) :
    m.x i + skip n m i ≤ 1 := by
  have := gapEq f i hi
  have := f.1
  have := f.2.2
  simp only [Valid] at a
  unfold skip
  split <;> split <;> grind
theorem delSize (hp : 2≤p) (f : Fit (2*p) m) (a : Valid m.a o) (d : Bool) :
    slots (2*p) (del (2*p) m d) + (if d then m.a.p+m.a.q else 0) = 2*p := by
  have x := countO f a
  have g : num (2*p) (fun i => (del (2*p) m d).x i+(del (2*p) m d).y i)+
       num (2*p) m.x + num (2*p) (fun i => if d then skip (2*p) m i else 0) =
       num (2*p) (fun _ => 1) := by
    rw [← add,← add]
    apply numEq; intro i hi
    have := noPay (by omega) f a i hi
    simp only [del,freeGap]
    split <;> split <;> omega
  have h : num (2*p+1) (del (2*p) m d).v +
         num (2*p+1) (fun i => if i%2=1 then m.v i else 0)=
         num (2*p+1) (fun i => if i%2=1 then 1 else 0) := by
    rw [← add]
    apply numEq; intro i hi
    have := (rungSpec (by omega) f i (by omega)).1
    simp only [del]; split <;> omega
  have e := oddCount p false
  simp only [Bool.false_eq_true,ite_false] at e
  rw [step (2*p) (fun i => if i%2=1 then 1 else 0),e,ite_eq_right (by omega)] at h
  unfold slots
  cases d <;> simp only [constant,Bool.false_eq_true,ite_false,ite_true,skipTotal (show 4≤2*p by omega)] at g ⊢ <;> omega

theorem delBlock {d : Bool} (hn : 4≤n) (f : Fit n m) (a : Valid m.a o)
    (g : Fit n l) (r : Keep n (del n m d) l m) :
    l.a.p≤l.a.c ∧ (d=false → Valid l.a o) := by
  have H : ∀ z, z+1<n → (d=true → 0<z ∧ z+2<n) →
      (d=true ∨ z=0 → ¬ Valid l.a x) ∧ (d=false → z=2 → ¬Valid l.a y) := by
    intro z h hd
    have : ∃ w, (w=z ∨ w=z+1) ∧ m.x w=0 := by
      have := gapEq f z (by omega)
      have := f.2.1 z h
      simp only [Valid] at a
      by_cases e : m.x z=0
      · exact ⟨z,Or.inl rfl,e⟩
      exact ⟨z+1,Or.inr rfl,by omega⟩
    obtain ⟨w,hw,v⟩ := this
    have q := r.1 w (by omega)
    have := gapEq f w (by omega)
    have := gapEq g w (by omega)
    simp only [del,freeGap,skip,Valid] at q a ⊢
    grind
  have := valid (by omega) g
  have b : ¬Valid l.a x := by
    cases d
    · exact (H 0 (by omega) (by simp)).1 (Or.inr rfl)
    · exact (H 1 (by omega) (by intro; omega)).1 (Or.inl rfl)
  have e : d=false → ¬Valid l.a y := fun hd => (H 2 (by omega) (by simp [hd])).2 hd rfl
  simp only [Valid] at *
  grind

theorem delRec {d : Bool} (hn : 4≤n) (en : n%2=0) (f : Fit n m) (a : Valid m.a o)
    (g : Fit n l) (r : Keep n (del n m d) l m) (eq : m.a=l.a) : Same n m l := by
  have b : Valid l.a o := eq ▸ a
  have noNew : ∀ i, i<n → l.x i≤m.x i := by
    intro i hi
    have := gapEq f i hi
    have := gapEq g i hi
    have := noPay hn g b i hi
    have z := r.1 i hi
    simp only [skip,← eq] at this
    simp only [del,freeGap,skip,Valid] at *
    grind
  have z := keepT hn en g f false (by
    constructor
    · intro i hi
      have := noNew i hi
      have := gapEq f i hi
      have := gapEq g i hi
      simp only [Valid] at a b
      omega
    intro i hi u v
    have h := r.2 i hi
    have := (rungSpec (by omega) f i hi).1
    simp [mark] at u
    simp [del,u,v] at h
    grind)
  obtain ⟨_,x,y⟩ := z.2 eq.symm
  exact ⟨eq,fun i hi => ⟨(x i hi).1.symm,(x i hi).2.symm⟩,fun i hi => (y i hi).symm⟩


def block (m : B) : B :=
  ⟨ZeroP,fun i => if i=0 then 0 else m.y i,fun i => if i=0 then 0 else m.x i,
    fun i => if i=2 then 1 else 0⟩
theorem blockSize (hn : 4≤n) (f : Fit n m) (a : ¬Valid m.a o) :
    slots n (block m) + outside (block m)=n := by
  have e : num n (toll (block m))=n-1 := by
    have r := firstSum (toll (block m)) (n-1)
    rw [show n-1+1=n by omega] at r
    have h : num (n-1) (fun i => toll (block m) (i+1)) = num (n-1) (fun _ => 1) := by
      apply numEq; intro i hi
      have := gapEq f (i+1) (by omega)
      have := valid (by omega) f
      simp [Valid,toll,block] at *
      omega
    rw [r,h]; simp [constant,toll,block]
  have w : num (n+1) (block m).v=1 := by
    rw [firstSum,sumHead _ (by omega) (by intro z hz; simp [block,show z+1≠2 by omega])]
    rfl
  change num n (toll (block m)) + num (n+1) (block m).v + 0=n
  omega
theorem blockRec (hn : 4≤n) (f : Fit n m) (a : ¬Valid m.a o) (g : Fit n l)
    (r : Keep n (block m) l m) : Same n m l := by
  apply uniqCross hn f g a
  apply portEq
  have := valid (by omega) f
  have := valid (by omega) g
  have := gapEq f 1 (by omega)
  have := gapEq f 2 (by omega)
  have := gapEq g 1 (by omega)
  have := gapEq g 2 (by omega)
  have := g.2.1 1 (by omega)
  have := f.2.1 1 (by omega)
  have := r.1 1 (by omega)
  have := r.1 2 (by omega)
  have := r.2 2 (by omega)
  simp [block,Valid] at *
  grind (splits := 25)

theorem cheapA (hp : 2≤p) (f : Fit (2*p) m) :
    ∃ s, slots (2*p) s + outside s ≤ 2*p ∧ LocalFix (2*p) m s Stable true := by
  by_cases a : Valid m.a o
  · refine ⟨del (2*p) m false,?_,?_⟩
    · have := delSize hp f a false
      change slots (2*p) (del (2*p) m false)+0≤2*p
      simpa using Nat.le_of_eq this
    intro l g h
    have b := (delBlock (d:=false) (by omega) f a g h).2 rfl
    exact ⟨⟨by simp only [Valid,Paired] at a b ⊢; omega,fun y => (y a).elim⟩,
        delRec (d:=false) (by omega) (by omega) f a g h⟩
  refine ⟨block m,Nat.le_of_eq (blockSize (by omega) f a),?_⟩
  intro l g h
  have w := blockRec (by omega) f a g h
  exact ⟨⟨by simp [Paired,w.1],fun _ => w.1⟩,fun _ => w⟩
theorem forceC (hn : 4≤n) (f : Fit n m) (a : Valid m.a o) (g : Fit n l)
    (r : Keep n (del n m true) l m) (e : Ext (del n m true) l m) :
    l.a.p ≤ l.a.c ∧ l.a.c ≤ m.a.c := by
  have := (delBlock hn f a g r).1
  have := g.1
  have h := e.2.1
  simp [K,del] at h
  grind
theorem noChange {u v : Boundary} (h : Valid u.a o ∧ Valid u.b o ∧ Valid u.c o)
    (a : v.a.p≤v.a.c ∧ v.a.c≤u.a.c) (b : v.b.p≤v.b.c ∧ v.b.c≤u.b.c)
    (c : v.c.p≤v.c.c ∧ v.c.c≤u.c.c) : u=v := by
  rcases u with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_⟩
  rcases v with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_⟩
  simp only [Boundary.mk.injEq,Port.mk.injEq,Valid] at *
  dsimp at *
  omega
theorem theta_Af (p q r : Nat) (hp : 2≤p) (hq : 2≤q) (hr : 2≤r) :
    Maximum (2*p) (2*q) (2*r) true (2*(p+q+r)) := by
  refine ⟨?_,⟨_,pathPM (by omega) (by omega) (by omega),fun _ => antiLow hp hq hr⟩⟩
  intro a f
  by_cases h : Plain a
  · refine ⟨⟨del (2*p) a.u true,del (2*q) a.v true,del (2*r) a.w true⟩,?_,?_⟩
    · intro l g w
      have z : bdry (by omega) (by omega) (by omega) f = bdry (by omega) (by omega) (by omega) g :=
        noChange h (forceC (by omega) f.1 h.1 g.1 w.1 w.2.2.2.1)
        (forceC (by omega) f.2.1 h.2.1 g.2.1 w.2.1 w.2.2.2.2.1)
        (forceC (by omega) f.2.2.1 h.2.2 g.2.2.1 w.2.2.1 w.2.2.2.2.2)
      exact ⟨delRec (d:=true) (by omega) (by omega) f.1 h.1 g.1 w.1 (congrArg Boundary.a z),
        delRec (d:=true) (by omega) (by omega) f.2.1 h.2.1 g.2.1 w.2.1 (congrArg Boundary.b z),
        delRec (d:=true) (by omega) (by omega) f.2.2.1 h.2.2 g.2.2.1 w.2.2.1 (congrArg Boundary.c z)⟩
    have A := delSize hp f.1 h.1 true
    have B' := delSize hq f.2.1 h.2.1 true
    have C := delSize hr f.2.2.1 h.2.2 true
    have G := f.2.2.2.2.2.2
    have e : ∀ i m, outside (del i m true)=1-m.a.c := by intros; simp [outside,del]
    simp only [Plain,Valid,Pole,ite_true,cost3,e] at A B' C h G ⊢
    omega
  obtain ⟨s,hs,us⟩ := cheapA hp f.1
  obtain ⟨t,ht,ut⟩ := cheapA hq f.2.1
  obtain ⟨u,hu,uu⟩ := cheapA hr f.2.2.1
  exact ⟨⟨s,t,u⟩,joinStable (by omega) (by omega) (by omega) f h us ut uu,
    by dsimp only [cost3]; omega⟩
end Ladder
