import Theta
namespace Ladder
open Theta Mode
set_option linter.unusedSimpArgs false

/-- X uses the bottom rail at even gaps and the top at odd gaps, Y the other.
The four port entries (p,c,d,q) at an even last index are LT, LB, RT, RB.
At an odd last index the order is LT, LB, RB, RT. -/
structure B where
  a : Port
  x : Nat → Nat
  y : Nat → Nat
  v : Nat → Nat

def Fit (n : Nat) (m : B) : Prop :=
  (m.a.p + m.y 0 + m.v 0 = 1 ∧ m.a.c + m.x 0 + m.v 0 = 1) ∧
  (∀ i, i+1 < n →
     m.x i + m.y (i+1) + m.v (i+1) = 1 ∧
     m.y i + m.x (i+1) + m.v (i+1) = 1) ∧
  (m.x (n-1) + m.a.d + m.v n = 1 ∧ m.y (n-1) + m.a.q + m.v n = 1)

def Same (n : Nat) (m l : B) : Prop :=
  m.a = l.a ∧ (∀ i, i<n → m.x i = l.x i ∧ m.y i = l.y i) ∧
  (∀ i, i≤n → m.v i = l.v i)

variable {n : Nat} {m l : B}
theorem gapEq (v : Fit n m) (i : Nat) (h : i<n) :
    m.x i + m.a.c = m.y i + m.a.p ∧ m.x i ≤ 1 ∧ m.y i ≤ 1 := by
  induction i with
  | zero => have := v.1; omega
  | succ i ih =>
    have := ih (by omega)
    have := v.2.1 i h
    omega

theorem valid (hn : 0<n) (v : Fit n m) :
    Valid m.a o ∨ Valid m.a x ∨ Valid m.a y := by
  have := gapEq v (n-1) (by omega)
  have := v.1
  have := v.2.2
  simp [Valid]
  omega

theorem rungSpec (hn : 0<n) (v : Fit n m) (i : Nat) (h : i≤n) :
    m.v i ≤ 1 ∧
    (m.v i = 1 ↔ Valid m.a o ∧ (i=0 → m.a.p=0) ∧ (i=n → m.a.q=0) ∧
        (i<n → m.x i = 0) ∧ (0<i → m.x (i-1)=0)) := by
  have := valid hn v
  simp only [Valid] at *
  by_cases z : i=0
  · subst i
    have := v.1
    omega
  have := gapEq v (i-1) (by omega)
  by_cases z' : i=n
  · subst i
    have := v.2.2
    omega
  have e := v.2.1 (i-1) (by omega)
  rw [show i-1+1=i by omega] at e
  omega

theorem decode (hn : 0<n) (v : Fit n m) :
    ∃ s : Strip n, s.a = m.a ∧
    (∀ i, i<n → (s.h i ↔ m.x i = 1 ∧ m.y i = 1)) ∧
    (∀ i, i≤n → (rung s i ↔ m.v i = 1)) := by
  obtain ⟨t,ht⟩ : ∃ t, Valid m.a t := by
    rcases valid hn v with h|h|h
    · exact ⟨o,h⟩
    · exact ⟨x,h⟩
    · exact ⟨y,h⟩
  have to : t=o ↔ Valid m.a o := by cases t <;> simp [Valid] at * <;> omega
  let s : Strip n := {
    a := m.a, mode := t, valid := ht
    h := fun i => i<n ∧ m.x i=1 ∧ m.y i=1
    ordinary := by
      intro i hi
      have := gapEq v i hi.1
      have := valid hn v
      apply to.mpr
      simp only [Valid] at *
      omega
    bound := fun _ h => h.1
    spaced := by
      intro i hi hi'
      have := v.2.1 i hi'.1
      omega
    left := by intro h; have := v.1; omega
    right := by intro h; have := v.2.2; omega }
  refine ⟨s,rfl,fun _ hi => ⟨fun h => h.2, fun h => ⟨hi,h⟩⟩,?_⟩
  intro i hi
  rw [(rungSpec hn v i hi).2]
  have gg : i<n → (m.x i + m.a.c = m.y i + m.a.p ∧ m.x i ≤ 1 ∧ m.y i ≤ 1) :=
    gapEq v i
  have gp : 0<i → (m.x (i-1) + m.a.c = m.y (i-1) + m.a.p ∧ m.x (i-1) ≤ 1 ∧ m.y (i-1) ≤ 1) :=
    fun _ => gapEq v (i-1) (by omega)
  simp only [rung,free,s,to,Valid] at *
  omega

theorem railSpec {s : Strip n} (v : Fit n m) (ha : s.a=m.a)
    (hh : ∀ i, i<n → (s.h i ↔ m.x i=1 ∧ m.y i=1))
    (e : Bool) (i : Nat) (hi : i<n) :
    rail s e i ↔ (flag e n i ∧ m.x i=1) ∨ (¬flag e n i ∧ m.y i=1) := by
  have a := s.valid
  rw [ha] at a
  have := gapEq v i hi
  have hb := hh i hi
  cases h : s.mode <;> simp [rail,h,Valid] at a ⊢ <;> by_cases f : flag e n i <;> simp [f,hb] <;> omega

theorem transfer (hn : 4≤n) (en : n%2=0) (vm : Fit n m) (vl : Fit n l)
    (e : Bool)
    (r : ∀ i, i<n → (flag e n i → m.x i=1 → l.x i=1) ∧
                      (¬flag e n i → m.y i=1 → l.y i=1))
    (q : ∀ i, i≤n → i%2=(if e then 0 else 1) → m.v i=1 → l.v i=1) :
    (if e then Down m.a l.a else Paired m.a l.a) ∧ (m.a=l.a → Same n m l) := by
  obtain ⟨s,sa,sh,sv⟩ := decode (by omega : 0<n) vm
  obtain ⟨t,ta,th,tv⟩ := decode (by omega : 0<n) vl
  have recs : Records e s t := by
    constructor
    · intro i hi
      rw [railSpec vm sa sh e i hi,railSpec vl ta th e i hi]
      exact Or.imp (fun ⟨a,b⟩ => ⟨a,(r i hi).1 a b⟩) (fun ⟨a,b⟩ => ⟨a,(r i hi).2 a b⟩)
    · intro i hi he
      rw [sv i hi,tv i hi]
      exact q i hi he
  constructor
  · rw [← sa,← ta]
    cases e
    · exact odd_transfer hn recs
    · exact even_transfer hn en recs
  intro a
  have eq := same_strip recs (sa.trans (a.trans ta.symm))
  subst t
  refine ⟨a,?_,?_⟩
  · intro i hi
    have hm := gapEq vm i hi
    have hl := gapEq vl i hi
    rw [a] at hm
    have := (sh i hi).symm.trans (th i hi)
    omega
  · intro i hi
    have := (sv i hi).symm.trans (tv i hi)
    have := (rungSpec (by omega) vm i hi).1
    have := (rungSpec (by omega) vl i hi).1
    omega
end Ladder
