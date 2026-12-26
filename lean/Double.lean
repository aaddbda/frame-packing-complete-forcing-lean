import Even
namespace Ladder
open Theta Mode
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
variable {n i j k p q r : Nat} {m l s : B}

def Filled (m : B) := m.a.p=1 ∧ m.a.c=1 ∧ m.a.d=1 ∧ m.a.q=1
def pin (m : B) : B :=
  ⟨ZeroP,fun i => if i=0 then 1 else 0,
   fun i => if i=0 then 0 else 1-m.y i,
   fun i => if i=0 then 1 else (part true m).v i⟩
def light (n : Nat) (m : B) : B :=
  ⟨ZeroP,fun _ => 0,fun i => if i=0 ∨ i+1=n then 0 else 1-m.y i,(part true m).v⟩

theorem pinFix (hn : 5≤n) (en : n%2=1) (f : Fit n m) (a : Filled m)
    (g : Fit n l) (h : Keep n (pin m) l m) : Same n m l := by
  have e : m.a=l.a := by
    apply portEq
    have := f.1
    have := f.2.2
    have := g.1
    have := g.2.2
    have := valid (by omega) g
    have := (h.1 0 (by omega)).1
    have := (h.1 (n-1) (by omega)).2
    have := h.2 0 (by omega)
    have := h.2 n (by omega)
    simp [Filled,Valid,part,cut,pin,en,show n-1≠0 by omega,show n≠0 by omega] at *
    grind (splits := 25)
  apply ordinaryFix hn f g true _ e
  change Keep n (part true m) l m
  constructor
  · intro i hi
    have := h.1 i hi
    have := g.1
    simp only [← e] at this
    simp [pin,part,cut,Filled] at *
    grind
  intro i hi
  have := h.2 i hi
  by_cases z : i=0
  · simp [part,z]
  simpa [pin,z] using this

theorem lightFix (hn : 5≤n) (f : Fit n m) (a : Filled m)
    (g : Fit n l) (h : Keep n (light n m) l m) (e : m.a=l.a) : Same n m l := by
  apply ordinaryFix hn f g true _ e
  change Keep n (part true m) l m
  refine ⟨?_,h.2⟩
  intro i hi
  have H := h.1 i hi
  have u := g.1
  have v := g.2.2
  rw [← e] at u v
  simp [light,Filled,part,cut] at H a ⊢
  grind

theorem pinCost (_hn : 5≤n) (f : Fit n m) (a : Filled m) :
    slots n (pin m) = slots n (part true m)+1 := by
  have g : num n (toll (pin m))=num n (toll (part true m)) := by
    apply numEq; intro z hz
    have := f.1
    simp [toll,pin,Filled,part,cut] at a ⊢
    grind
  have v : num (n+1) (pin m).v=num (n+1) (part true m).v+1 := by
    rw [firstSum,firstSum (part true m).v]
    simp [pin,part]; omega
  unfold toll at g
  unfold slots
  rw [v,g]; omega

theorem lightCost (hn : 5≤n) (f : Fit n m) (a : Filled m) :
    slots n (light n m)+2 = slots n (part true m) := by
  have e : num n (toll (light n m))+num n (skip n m)=num n (toll (part true m)) := by
    rw [← add]
    apply numEq
    intro z hz
    have := f.1
    have := f.2.2
    simp [toll,light,part,cut,skip,Filled] at a ⊢
    grind
  rw [skipTotal (by omega)] at e
  unfold toll at e
  unfold slots
  rw [← e,show (light n m).v=(part true m).v by rfl]
  unfold Filled at a; omega
theorem allFour {a : Duo} (hp : 3≤p) (hq : 3≤q) (f : PM2 (2*p-1) (2*q-1) a)
    (x : Filled a.u) (y : Filled a.v) : cheapD (2*p-1) (2*q-1) true a (tax true p q) := by
  refine ⟨⟨pin a.u,light (2*q-1) a.v⟩,?_,?_⟩
  · intro l g h
    have e := pinFix (by omega) (by omega) f.1 x g.1 h.1
    exact ⟨e,lightFix (by omega) f.2.1 y g.2.1 h.2.1 ((joinKnown f.2.2 g.2.2).mp e.1)⟩
  have u := pinCost (by omega) f.1 x
  have v := lightCost (by omega) f.2.1 y
  rw [partCost hp f.1 (by simp [Filled,Valid] at x ⊢; omega)] at u
  rw [partCost hq f.2.1 (by simp [Filled,Valid] at y ⊢; omega)] at v
  change slots (2*p-1) (pin a.u)+slots (2*q-1) (light (2*q-1) a.v)+0+0 ≤ 2*(p+q)-1
  simp only [ite_true,Filled] at x y u v; omega

theorem double_specific (p q : Nat) (hp : 3≤p) (hq : 3≤q) (d : Bool) : maxD p q d := by
  refine ⟨?_,evenLow hp hq d⟩
  intro a f
  have jn := f.2.2
  by_cases x : Valid a.u.a o
  · by_cases y : Valid a.v.a o
    · by_cases e : d=true ∧ a.u.a.p=1
      · rw [e.1]
        apply allFour hp hq f <;> simp only [Valid,Join,Filled] at x y jn ⊢ <;> omega
      refine ⟨_,bothPart hp hq f d,?_⟩
      have A := partCost hp f.1 x d
      have B' := partCost hq f.2.1 y d
      change slots (2*p-1) (part d a.u) + slots (2*q-1) (part d a.v) + (cut d a.u.a.p+0+0) + 0 ≤ tax d p q
      cases d <;> simp [Valid,Join,cut,tax] at x y jn e A B' ⊢ <;> omega
    refine ⟨⟨useful d a.u,special d a.v⟩,?_,?_⟩
    · intro l g h
      have w := specialFix (by omega) f.2.1 g.2.1 y d (by cases d <;> exact h.2.1)
      exact ⟨ordinaryFix (by omega) f.1 g.1 d (by cases d <;> exact h.1)
        ((joinKnown f.2.2 g.2.2).mpr w.1),w⟩
    have := normalCost hp f.1 x d
    have := specialCost hq f.2.1 y d
    change slots (2*p-1) (useful d a.u) + slots (2*q-1) (special d a.v)+0+0 ≤ tax d p q
    cases d <;> simp [tax] at * <;> omega
  have y : Valid a.v.a o := by
    have := valid (by omega) f.1
    have := valid (by omega) f.2.1
    simp only [Join,Valid] at *
    grind
  refine ⟨⟨special d a.u,useful d a.v⟩,?_,?_⟩
  · intro l g h
    have w := specialFix (by omega) f.1 g.1 x d (by cases d <;> exact h.1)
    exact ⟨w,ordinaryFix (by omega) f.2.1 g.2.1 d (by cases d <;> exact h.2.1)
      ((joinKnown f.2.2 g.2.2).mp w.1)⟩
  have := normalCost hq f.2.1 y d
  have := specialCost hp f.1 x d
  have e : (special d a.u).a=ZeroP := by cases d <;> rfl
  simp only [cost2,outside,e]
  cases d <;> simp [tax,ZeroP] at * <;> omega
end Ladder
