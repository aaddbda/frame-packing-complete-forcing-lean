import Fries
namespace Ladder
open Theta Mode
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
variable {n i j k p q r : Nat} {m l s : B}

def FixD (i j : Nat) (d : Bool) (a t : Duo) :=
  ∀ b, PM2 i j b → (if d then Keep2 i j t b a else Keep2 i j t a b) →
    Same2 i j a b
def cheapD (i j : Nat) (d : Bool) (a : Duo) (z : Nat) :=
  ∃ t, FixD i j d a t ∧ cost2 i j t ≤ z
def tax (d : Bool) (p q : Nat) := if d then 2*(p+q)-1 else p+q
def maxD (p q : Nat) (d : Bool) :=
  (∀ a, PM2 (2*p-1) (2*q-1) a → cheapD (2*p-1) (2*q-1) d a (tax d p q)) ∧
  (∃ a, PM2 (2*p-1) (2*q-1) a ∧ ∀ t, FixD (2*p-1) (2*q-1) d a t →
    tax d p q ≤ cost2 (2*p-1) (2*q-1) t)

theorem evenAt (hp : 3≤p) (hq : 3≤q) (d : Bool) :
    let a : Duo := ⟨basic (2*p-1) 0 0,basic (2*q-1) 0 0⟩
    PM2 (2*p-1) (2*q-1) a ∧ ∀ t, FixD (2*p-1) (2*q-1) d a t →
      tax d p q ≤ cost2 (2*p-1) (2*q-1) t := by
  dsimp only
  let i := 2*p-1
  let j := 2*q-1
  let a := basic i 0 0
  let b := basic j 0 0
  have fa : Fit i a := baseFit (by unfold i; omega) (by decide) (by decide)
  have fb : Fit j b := baseFit (by unfold j; omega) (by decide) (by decide)
  refine ⟨⟨fa,fb,rfl,rfl,rfl,rfl⟩,?_⟩
  intro t h
  have x : ∀ z, z<i → Needed d t.u z := by
    intro z hz
    have g : PM2 i j ⟨flip z,b⟩ := ⟨flipFit hz,fb,rfl,rfl,rfl,rfl⟩
    apply Classical.byContradiction
    intro miss
    apply (diffFlip z hz).2
    exact (h _ g (by cases d <;> simp [Keep2,Keep,a,b,flip,basic,Ext2,Ext,K,ZeroP,Needed] at miss ⊢ <;> grind)).1
  have y : ∀ z, z<j → Needed d t.v z := by
    intro z hz
    have g : PM2 i j ⟨a,flip z⟩ := ⟨fa,flipFit hz,rfl,rfl,rfl,rfl⟩
    apply Classical.byContradiction
    intro miss
    apply (diffFlip z hz).2
    exact (h _ g (by cases d <;> simp [Keep2,Keep,a,b,flip,basic,Ext2,Ext,K,ZeroP,Needed] at miss ⊢ <;> grind)).2
  cases d
  · have w := atleast (n:=p) (fun z => t.u.v (2*z)+t.u.v (2*z+1))
      fun z hz => x _ (by unfold i; omega)
    have e := atleast (n:=q) (fun z => t.v.v (2*z)+t.v.v (2*z+1))
      fun z hz => y _ (by unfold j; omega)
    simp only [tax,cost2,slots,Bool.false_eq_true,ite_false,show 2*p-1+1=2*p by omega,
      show 2*q-1+1=2*q by omega,sumPair]
    omega
  have w := atleast (n:=i) (toll t.u) x
  have e := atleast (n:=j) (toll t.v) y
  have z : 0<outside t.u+t.u.a.d := by
    apply Classical.byContradiction
    intro no
    have g : PM2 i j ⟨basic i 1 1,basic j 1 1⟩ :=
      ⟨baseFit (by unfold i; omega) (by decide) (by decide),
       baseFit (by unfold j; omega) (by decide) (by decide),rfl,rfl,rfl,rfl⟩
    have r := (h _ g (by
      unfold outside at no
      simp [Keep2,Keep,Ext2,Ext,basic,K,a,b]
      grind)).1.1
    simp [a,basic] at r
  simp only [tax,ite_true,cost2,slots]
  unfold i toll at w
  unfold j toll at e
  omega

theorem evenLow (hp : 3≤p) (hq : 3≤q) (d : Bool) :
    ∃ a, PM2 (2*p-1) (2*q-1) a ∧ ∀ t, FixD (2*p-1) (2*q-1) d a t →
      tax d p q ≤ cost2 (2*p-1) (2*q-1) t :=
  ⟨_,evenAt hp hq d⟩

def cut (b : Bool) (z : Nat) := if b then 1-z else z
def part (d : Bool) (m : B) : B :=
  ⟨⟨cut d m.a.p,0,0,0⟩,fun _ => 0,fun i => cut d (m.y i),
    fun i => if i%2=1 then cut d (m.v i) else 0⟩
def useful (d : Bool) (m : B) : B := {part d m with a:=ZeroP}
theorem oddTotal (hp : 3≤p) (f : Fit (2*p-1) m) (a : Valid m.a o) :
    num (2*p-1) m.y + num (2*p) (fun i => if i%2=1 then m.v i else 0) +m.a.q=p := by
  have g : num (2*(p-1)) m.y + num (2*(p-1)) (fun i => if i%2=1 then m.v i else 0)=p-1 := by
    rw [sumPair,sumPair,← add]
    apply Eq.trans (b:=num (p-1) (fun _ => 1))
    · apply numEq; intro i hi
      have := gapEq f (2*i+1) (by omega)
      have := f.2.1 (2*i) (by omega)
      simp only [Valid] at a
      split <;> split <;> omega
    simp [constant]
  have h := f.2.2
  rw [show 2*p-1-1=2*(p-1) by omega] at h
  rw [show 2*p-1=2*(p-1)+1 by omega,show 2*p=2*(p-1)+1+1 by omega,
      step (2*(p-1)+1),step (2*(p-1)) m.y,step (2*(p-1))]
  rw [show 2*(p-1)+1=2*p-1 by omega]
  split <;> split <;> omega

theorem partCost (hp : 3≤p) (f : Fit (2*p-1) m) (a : Valid m.a o) (d : Bool) :
    slots (2*p-1) (part d m) =
       if d then 2*p-1+m.a.q else p-m.a.q := by
  have R : slots (2*p-1) (part false m)+m.a.q=p := by
    simpa [slots,part,cut,show 2*p-1+1=2*p by omega] using oddTotal hp f a
  cases d
  · simp; omega
  have H : num (2*p-1) m.y + num (2*p-1) (fun i => 1-m.y i)= num (2*p-1) (fun _ => 1) := by
    rw [← add]; apply numEq; intro i hi
    have := gapEq f i hi; omega
  have G : num (2*p) (fun i => if i%2=1 then m.v i else 0) +
      num (2*p) (fun i => if i%2=1 then 1-m.v i else 0)=
      num (2*p) (fun i => if i%2=1 then 1 else 0) := by
    rw [← add]; apply numEq; intro i hi
    have := (rungSpec (by omega) f i (by omega)).1
    split <;> omega
  have := oddCount p false
  simp [slots,part,cut,constant,show 2*p-1+1=2*p by omega] at this H R ⊢
  have V := oddTotal hp f a
  clear R
  omega
theorem partK {x y : Nat} {d : Bool} (b : x≤1)
    (h : if d then K (cut d x) y x else K (cut d x) x y) :
    if d then K 1 y x else K 1 x y := by
  cases d <;> simp [K,cut] at h ⊢ <;> grind
theorem partKeep (hn : 5≤n) (f : Fit n m) {d : Bool}
    (h : if d then Keep n (part d m) l m else Keep n (part d m) m l) :
    if d then Keep n cross l m else Keep n cross m l := by
  have H : ∀ i, i<n → if d then K 1 (l.y i) (m.y i) else K 1 (m.y i) (l.y i) := by
    intro i hi
    exact partK (gapEq f i hi).2.2 (by cases d <;> exact (h.1 i hi).2)
  have R : ∀ i, i≤n → i%2=1 → if d then K 1 (l.v i) (m.v i) else K 1 (m.v i) (l.v i) := by
    intro i hi e
    apply partK (rungSpec (by omega) f i hi).1
    cases d <;> have v := h.2 i hi <;> simp only [part,e,ite_true] at v <;> exact v
  cases d <;> simp [Keep,cross,K] at H R ⊢ <;> grind


theorem sameRev (h : Same n m l) : Same n l m :=
  ⟨h.1.symm,fun i hi => ⟨(h.2.1 i hi).1.symm,(h.2.1 i hi).2.symm⟩,
   fun i hi => (h.2.2 i hi).symm⟩
theorem joinKnown {a b c d : Port} (h : Join a b) (g : Join c d) : a=c ↔ b=d := by
  constructor
  · rintro rfl; apply portEq; simp only [Join] at *; omega
  · rintro rfl; apply portEq; simp only [Join] at *; omega
theorem ordinaryFix (hn : 5≤n) (f : Fit n m) (g : Fit n l) (d : Bool)
    (h : if d then Keep n (useful d m) l m else Keep n (useful d m) m l)
    (e : m.a=l.a) : Same n m l := by
  have t := partKeep (l:=l) hn f (d:=d) (by cases d <;> exact h)
  cases d
  · exact innerD hn f g t e
  · exact sameRev (innerD hn g f t e.symm)
def special (d : Bool) (m : B) := if d then block m else firstTwo m
theorem specialFix (hn : 5≤n) (f : Fit n m) (g : Fit n l) (a : ¬Valid m.a o) (d : Bool)
    (h : if d then Keep n (special d m) l m else Keep n (special d m) m l) : Same n m l := by
  cases d
  · exact holdsTwo (by omega) f g a h
  · exact blockRec (by omega) f a g h
theorem specialCost (hp : 3≤p) (f : Fit (2*p-1) m) (a : ¬Valid m.a o) (d : Bool) :
    slots (2*p-1) (special d m) ≤ (if d then 2*p-1 else p) := by
  cases d
  · simp only [special,ite_false,Bool.false_eq_true,slots]
    rw [sumHead _ (by omega) (by intro z hz; simp [firstTwo,show ¬z<2 by omega])]
    have := gapEq f 0 (by omega)
    have := gapEq f 1 (by omega)
    have := valid (by omega) f
    simp [firstTwo,constant,Valid] at *
    omega
  have := blockSize (by omega) f a
  simpa [special,outside,block,ZeroP] using Nat.le_of_eq this
theorem normalCost (hp : 3≤p) (f : Fit (2*p-1) m) (a : Valid m.a o) (d : Bool) :
    slots (2*p-1) (useful d m) ≤ (if d then 2*p else p) := by
  change slots (2*p-1) (part d m) ≤ _
  rw [partCost hp f a]
  have := f.2.2
  split <;> omega

theorem bothPart {a : Duo} (hp : 3≤p) (hq : 3≤q) (f : PM2 (2*p-1) (2*q-1) a)
    (d : Bool) : FixD (2*p-1) (2*q-1) d a ⟨part d a.u,part d a.v⟩ := by
  intro l g h
  have A := partKeep (l:=l.u) (by omega) f.1 (d:=d) (by cases d <;> exact h.1)
  have B' := partKeep (l:=l.v) (by omega) f.2.1 (d:=d) (by cases d <;> exact h.2.1)
  have e := partK (x:=a.u.a.p) (y:=l.u.a.p) (d:=d) (by have := f.1.1; omega)
     (by cases d <;> exact h.2.2.1.1)
  have H := upper2 (i:=2*p-1) (j:=2*q-1) (by omega) (by omega) (by omega) (by omega)
  cases d
  · exact H a l f g ⟨A,B',⟨e,by simp [K,cross],by simp [K,cross]⟩,by simp [K,cross]⟩
  obtain ⟨x,y⟩ := H l a g f ⟨A,B',⟨e,by simp [K,cross],by simp [K,cross]⟩,by simp [K,cross]⟩
  exact ⟨sameRev x,sameRev y⟩
end Ladder
