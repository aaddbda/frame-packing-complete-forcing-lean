import Individual
namespace Ladder
open Theta Mode
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
variable {n i j k p q r : Nat} {m l s : B}

theorem numEq {f g : Nat → Nat} (h : ∀ i, i<n → f i=g i) : num n f=num n g :=
  Nat.le_antisymm (mono fun i e => Nat.le_of_eq (h i e)) (mono fun i e => Nat.le_of_eq (h i e).symm)
theorem sumPair (f : Nat → Nat) (p : Nat) :
    num (2*p) f=num p (fun i => f (2*i)+f (2*i+1)) := by
  simpa [show num 0 f=0 by rfl] using pairSum p f 0

theorem countO (f : Fit (2*p) m) (a : Valid m.a o) :
    num (2*p) m.x + num (2*p+1) (fun i => if i%2=1 then m.v i else 0) = p := by
  rw [step (2*p),sumPair,sumPair,← Nat.add_assoc,← add]
  have e := numEq (n:=p)
      (f:=fun i => m.x (2*i)+m.x (2*i+1)+((if 2*i%2=1 then m.v (2*i) else 0)+
                 (if (2*i+1)%2=1 then m.v (2*i+1) else 0))) (g:=fun _ => 1) (by
    intro i hi
    have := gapEq f (2*i) (by omega)
    have := f.2.1 (2*i) (by omega)
    simp only [Valid] at a
    split <;> split <;> omega)
  rw [e,constant]; split <;> omega

theorem countAll (hp : 0<p) (f : Fit (2*p) m) (a : Valid m.a o) :
    2*num (2*p) m.x + num (2*p+1) m.v +m.a.p +m.a.q=2*p+1 := by
  have z : num (2*p-1) (fun i => m.x i + m.x (i+1)+m.v (i+1)) = num (2*p-1) (fun _ => 1) := by
    apply numEq; intro i hi
    have := gapEq f i (by omega)
    have := f.2.1 i (by omega)
    simp only [Valid] at a
    omega
  rw [add,add,constant] at z
  have e := firstSum m.x (2*p-1)
  have d := firstSum m.v (2*p-1)
  have g := step (2*p-1) m.x
  rw [show 2*p-1+1=2*p by omega] at e d g
  rw [step (2*p)]
  have := f.1
  have := f.2.2
  simp only [Valid] at a
  omega

def chosen (n : Nat) (e : Bool) (m : B) : B :=
  ⟨ZeroP,fun i => (mark n e).x i * m.x i, fun i => (mark n e).y i*m.y i,
         fun i => if i%2=(if e then 0 else 1) then m.v i else 0⟩
theorem chosenSize (hp : 2≤p) (f : Fit (2*p) m) (a : Valid m.a o) (e : Bool) :
    slots (2*p) (chosen (2*p) e m) + (if e then m.a.p+m.a.q else 0) =
       p+(if e then 1 else 0) := by
  have h : num (2*p) (fun i => (chosen (2*p) e m).x i+(chosen (2*p) e m).y i) =
      num (2*p) m.x := by
    apply numEq; intro i hi
    have := gapEq f i hi
    simp only [Valid] at a
    cases e <;> simp [chosen,mark] <;> split <;> simp <;> omega
  unfold slots
  rw [h]
  have b := countO f a
  cases e
  · simpa [chosen] using b
  · have d := countAll (by omega) f a
    have t : num (2*p+1) m.v =
        num (2*p+1) (fun i => if i%2=0 then m.v i else 0) +
        num (2*p+1) (fun i => if i%2=1 then m.v i else 0) := by
      rw [← add]; apply numEq; intro i _
      split <;> split <;> omega
    simp only [chosen,ite_true]
    omega

theorem chosenKeep {e : Bool} (h : Keep n (chosen n e m) m l) : Keep n (mark n e) m l := by
  constructor
  · intro i hi
    obtain ⟨x,y⟩ := h.1 i hi
    exact ⟨fun z a => x (by simp [chosen,a,z]) a,fun z a => y (by simp [chosen,a,z]) a⟩
  · intro i hi r a
    apply h.2 i hi _ a
    simp [mark] at r
    simp [chosen,r,a]

def firstTwo (m : B) : B :=
  ⟨ZeroP,fun i => if i<2 then m.x i else 0,fun i => if i<2 then m.y i else 0,fun _ => 0⟩
theorem sumHead (f : Nat → Nat) (h : 2≤n) (q : ∀ i, 2≤i → f i=0) :
    num n f=f 0+f 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=1
    · subst n; rfl
    rw [step,ih (by omega),q n (by omega),Nat.add_zero]

theorem portEq {a b : Port} (h : a.p=b.p ∧ a.c=b.c ∧ a.d=b.d ∧ a.q=b.q) : a=b := by
  cases a; cases b; simp_all

theorem uniqCross (hn : 4≤n) (f : Fit n m) (g : Fit n l) (a : ¬Valid m.a o)
    (b : m.a=l.a) : Same n m l := by
  have := valid (by omega) f
  have v : ¬Valid l.a o := b ▸ a
  refine ⟨b,?_,?_⟩
  · intro i hi
    have h := gapEq g i hi
    rw [← b] at h
    have := gapEq f i hi
    simp only [Valid] at *; omega
  · intro i hi
    have := rungSpec (by omega) f i hi
    have := rungSpec (by omega) g i hi
    grind
theorem holdsTwo (hn : 4≤n) (f : Fit n m) (g : Fit n l) (a : ¬Valid m.a o)
    (h : Keep n (firstTwo m) m l) : Same n m l := by
  have H : ∀ i, i<2 → m.x i≤l.x i ∧ m.y i≤l.y i := by
    intro i hi
    have := h.1 i (by omega)
    have := gapEq f i (by omega)
    simp [firstTwo,hi] at *
    omega
  apply uniqCross hn f g a
  have := H 0 (by decide)
  have := H 1 (by decide)
  have := valid (by omega) f
  have := valid (by omega) g
  have := gapEq f 0 (by omega)
  have := gapEq f 1 (by omega)
  have := gapEq g 0 (by omega)
  have := g.2.1 0 (by omega)
  suffices m.a.p=l.a.p ∧ m.a.c=l.a.c ∧ m.a.d=l.a.d ∧ m.a.q=l.a.q by
    exact portEq this
  simp only [Valid,Nat.zero_add] at *
  omega


def Plain (a : Tri) := Valid a.u.a o ∧ Valid a.v.a o ∧ Valid a.w.a o
def Stable (a b : Port) := Paired a b ∧ (¬Valid a o → a=b)
theorem locked {u v : Boundary} (h : ¬(Valid u.a o ∧ Valid u.b o ∧ Valid u.c o))
    (a : Stable u.a v.a) (b : Stable u.b v.b) (c : Stable u.c v.c) : u=v := by
  have e : u.a=v.a ∨ u.b=v.b ∨ u.c=v.c := by
    by_cases ha : Valid u.a o
    · by_cases hb : Valid u.b o
      · exact Or.inr (Or.inr (c.2 (fun hc => h ⟨ha,hb,hc⟩)))
      exact Or.inr (Or.inl (b.2 hb))
    exact Or.inl (a.2 ha)
  obtain ⟨a,_⟩ := a
  obtain ⟨b,_⟩ := b
  obtain ⟨c,_⟩ := c
  clear h
  rcases u with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_⟩
  rcases v with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_⟩
  simp only [Stable,Paired,Boundary.mk.injEq,Port.mk.injEq,Valid] at *
  dsimp at *
  omega
def LocalFix (n : Nat) (m s : B) (cond : Port → Port → Prop) (d : Bool) :=
  ∀ l, Fit n l → (if d then Keep n s l m else Keep n s m l) →
     cond m.a l.a ∧ (m.a=l.a → Same n m l)
theorem cheapF (hp : 2≤p) (f : Fit (2*p) m) :
    ∃ s, slots (2*p) s + outside s ≤ p ∧ LocalFix (2*p) m s Stable false := by
  by_cases e : Valid m.a o
  · refine ⟨chosen (2*p) false m,?_,?_⟩
    · have z := chosenSize hp f e false
      simp [outside,chosen,ZeroP] at z ⊢
      omega
    intro l g h
    have r := keepT (by omega) (by omega) f g false (chosenKeep h)
    exact ⟨⟨r.1,fun u => (u e).elim⟩,r.2⟩
  refine ⟨firstTwo m,?_,?_⟩
  · unfold slots
    rw [sumHead _ (by omega) (by intro z hz; simp [firstTwo,show ¬z<2 by omega])]
    have := gapEq f 0 (by omega)
    have := gapEq f 1 (by omega)
    have := valid (by omega) f
    simp [outside,firstTwo,ZeroP,constant,Valid] at *
    omega
  intro l g h
  have w := holdsTwo (by omega) f g e h
  exact ⟨⟨by simp [Paired,w.1],fun _ => w.1⟩,fun _ => w⟩

theorem joinStable {a t : Tri} {d : Bool}
    (hi : 0<i) (hj : 0<j) (hk : 0<k)
    (f : PM3 i j k a) (h : ¬Plain a) (A : LocalFix i a.u t.u Stable d)
    (B' : LocalFix j a.v t.v Stable d) (C : LocalFix k a.w t.w Stable d) :
    Fix i j k d a t := by
  intro l g K
  obtain ⟨u,hu⟩ := A _ g.1 (by cases d <;> exact K.1)
  obtain ⟨v,hv⟩ := B' _ g.2.1 (by cases d <;> exact K.2.1)
  obtain ⟨w,hw⟩ := C _ g.2.2.1 (by cases d <;> exact K.2.2.1)
  have z : bdry hi hj hk f = bdry hi hj hk g := locked h u v w
  exact ⟨hu (congrArg Boundary.a z),hv (congrArg Boundary.b z),hw (congrArg Boundary.c z)⟩

def Cheap (i j k z : Nat) (a : Tri) (d : Bool) :=
  ∃ t, Fix i j k d a t ∧ cost3 i j k t ≤ z
theorem turnCheap {a : Tri} {d : Bool} {z : Nat} (h : Cheap i j k z a d) :
    Cheap j k i z (rot a) d := by
  obtain ⟨t,f,c⟩ := h
  exact ⟨rot t,turnF f,by simp only [cost3,rot] at *; omega⟩
theorem fPlain {a : Tri} (hp : 2≤p) (hq : 2≤q) (hr : 2≤r)
    (f : PM3 (2*p) (2*q) (2*r) a) (h : Plain a) (b : a.u.a.p=1) :
    Cheap (2*p) (2*q) (2*r) (p+q+r) a false := by
  let t : Tri := ⟨chosen (2*p) true a.u,chosen (2*q) true a.v,chosen (2*r) false a.w⟩
  refine ⟨t,?_,?_⟩
  · intro l g w
    apply upper3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a l f g
    exact ⟨chosenKeep w.1,chosenKeep w.2.1,chosenKeep w.2.2.1,w.2.2.2⟩
  · have A := chosenSize hp f.1 h.1 true
    have B' := chosenSize hq f.2.1 h.2.1 true
    have C := chosenSize hr f.2.2.1 h.2.2 false
    have := f.2.2.2.1
    simp only [Plain,Valid,ED,ite_true,Bool.false_eq_true,ite_false,cost3,t] at h A B' C this ⊢
    have zero : ∀ (i : Nat) e m, outside (chosen i e m)=0 := by intros; rfl
    rw [zero,zero,zero]
    omega
theorem theta_F (p q r : Nat) (hp : 2≤p) (hq : 2≤q) (hr : 2≤r) :
    Maximum (2*p) (2*q) (2*r) false (p+q+r) := by
  refine ⟨?_,⟨_,pathPM (by omega) (by omega) (by omega),fun _ => fLow hp hq hr⟩⟩
  intro a f
  by_cases h : Plain a
  · have e := f.2.2.2.2.2.2.1
    by_cases x : a.u.a.p=1
    · exact fPlain hp hq hr f h x
    by_cases y : a.v.a.p=1
    · rw [show p+q+r=q+r+p by omega]
      exact turnCheap (turnCheap (fPlain hq hr hp (turn f) ⟨h.2.1,h.2.2,h.1⟩ y))
    rw [show p+q+r=r+p+q by omega]
    exact turnCheap (fPlain hr hp hq (turn (turn f)) ⟨h.2.2,h.1,h.2.1⟩ (show a.w.a.p=1 by omega))
  obtain ⟨s,hs,us⟩ := cheapF hp f.1
  obtain ⟨t,ht,ut⟩ := cheapF hq f.2.1
  obtain ⟨u,hu,uu⟩ := cheapF hr f.2.2.1
  exact ⟨⟨s,t,u⟩,joinStable (by omega) (by omega) (by omega) f h us ut uu,
    by dsimp only [cost3]; omega⟩
end Ladder
