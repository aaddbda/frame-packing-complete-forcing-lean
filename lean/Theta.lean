import Std
/- A strip is represented after the two-row tiling reduction in the paper.
   Mode .o records paired gaps. In .x and .y the staggered rails are implicit.
   Endpoints are in the order P, C-out, C-in, Q. -/
namespace Theta
inductive Mode where | o | x | y deriving DecidableEq
open Mode

structure Port where
  p : Nat
  c : Nat
  d : Nat
  q : Nat

def Valid (a : Port) : Mode → Prop
  | .o => a.p = a.c ∧ a.d = a.q ∧ a.p ≤ 1 ∧ a.q ≤ 1
  | .x => a.p = 1 ∧ a.c = 0 ∧ a.d = 0 ∧ a.q = 1
  | .y => a.p = 0 ∧ a.c = 1 ∧ a.d = 1 ∧ a.q = 0

structure Strip (n : Nat) where
  a : Port
  mode : Mode
  valid : Valid a mode
  h : Nat → Prop
  ordinary : ∀ i, h i → mode = o
  bound : ∀ i, h i → i < n
  spaced : ∀ i, h i → ¬ h (i+1)
  left : h 0 → a.p = 0
  right : h (n-1) → a.q = 0

variable {n : Nat}
def free (s : Strip n) (i : Nat) : Prop :=
  (i = 0 → s.a.p = 0) ∧ (i = n → s.a.q = 0)
def rung (s : Strip n) (i : Nat) : Prop :=
  s.mode = o ∧ free s i ∧ ¬ s.h i ∧ (i = 0 ∨ ¬ s.h (i-1))

/-- The flag indicates which staggered mode has the marked rail. -/
def flag (evenStrip : Bool) (n i : Nat) : Prop :=
  if evenStrip then 0 < i ∧ i+1 < n else i < 2

def rail (s : Strip n) (e : Bool) (i : Nat) : Prop :=
  match s.mode with
  | .o => s.h i
  | .x => flag e n i
  | .y => ¬ flag e n i

def Records (e : Bool) (s t : Strip n) : Prop :=
  (∀ i, i < n → rail s e i → rail t e i) ∧
  (∀ i, i ≤ n → i % 2 = (if e then 0 else 1) → rung s i → rung t i)

def Down (a b : Port) : Prop :=
  b.p ≤ a.p ∧ b.c ≤ a.c ∧ b.d ≤ a.d ∧ b.q ≤ a.q

def Paired (a b : Port) : Prop :=
  a.p + b.c = b.p + a.c ∧ a.q + b.d = b.q + a.d

theorem even_transfer (hn : 4 ≤ n) (en : n%2 = 0)
    {s t : Strip n} (r : Records true s t) : Down s.a t.a := by
  obtain ⟨h,v⟩ := r
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have hz := h (n-1) (by omega)
  have v0 := v 0 (by omega) rfl
  have v2 := v 2 (by omega) rfl
  have vz := v n (by omega) en
  have vs := s.valid
  have vt := t.valid
  have sp := t.spaced 1
  have sl := s.left
  have sr := s.right
  have tl := t.left
  have tr := t.right
  have hb : ¬ s.h n := fun w => Nat.lt_irrefl n (s.bound n w)
  have fl : 0 < n-1 := by omega
  have fr : n-1+1=n := by omega
  have nn : n ≠ 0 := by omega
  have n0 : 0 ≠ n := by omega
  have n2 : 2 ≠ n := by omega
  have n3 : 3 < n := by omega
  have nn2 : 2 < n := by omega
  unfold Down
  cases hs : s.mode <;> cases ht : t.mode <;>
    simp [hs,ht,Valid,rail,flag,rung,free,fl,fr,nn,n0,n2,n3,nn2] at vs vt h0 h1 h2 hz v0 v2 vz <;>
    by_cases l : s.h 0 <;> by_cases f : s.h (n-1) <;> grind

theorem odd_transfer (hn : 4 ≤ n) {s t : Strip n}
    (r : Records false s t) : Paired s.a t.a := by
  obtain ⟨h,v⟩ := r
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have v1 := v 1 (by omega) rfl
  have v3 := v 3 (by omega) rfl
  have vs := s.valid
  have vt := t.valid
  have sp := t.spaced 0
  have sq := t.spaced 2
  have n1 : 1 ≠ n := by omega
  have n3 : 3 ≠ n := by omega
  unfold Paired
  cases hs : s.mode <;> cases ht : t.mode <;>
    simp [hs,ht,Valid,rail,flag,rung,free,n1,n3] at vs vt h0 h1 h2 h3 v1 v3 <;>
    grind

structure Boundary where
  a : Port
  b : Port
  c : Port
  xsum : a.p + b.p + c.p = 1
  ysum : a.q + b.q + c.q = 1
  ab : a.c = b.d
  bc : b.c = c.d
  ca : c.c = a.d
  balance : a.p + a.d = a.c + a.q ∧ b.p + b.d = b.c + b.q ∧ c.p + c.d = c.c + c.q

theorem boundary_unique {s t : Boundary} (a : Down s.a t.a)
    (b : Down s.b t.b) (c : Paired s.c t.c) : s = t := by
  rcases s with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_⟩
  rcases t with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_⟩
  simp only [Down,Paired,Boundary.mk.injEq,Port.mk.injEq] at *
  dsimp at *
  omega

theorem same_strip {e : Bool} {s t : Strip n}
    (r : Records e s t) (b : s.a = t.a) : s = t := by
  have vs := s.valid
  have vt := t.valid
  have eqm : s.mode = t.mode := by
    rw [b] at vs
    cases hs : s.mode <;> cases ht : t.mode <;>
      simp [hs,ht,Valid] at vs vt <;> grind
  have sub : ∀ i, s.h i → t.h i := by
    intro i hi
    have keep := r.1 i (s.bound i hi)
    simp only [rail,← eqm,s.ordinary i hi] at keep
    exact keep hi
  have eqh : s.h = t.h := by
    funext i
    apply propext
    refine ⟨sub i, fun hi => ?_⟩
    have mo := eqm.trans (t.ordinary i hi)
    have lt := t.bound i hi
    apply Classical.byContradiction
    intro missing
    have prev : i = 0 ∨ ¬ s.h (i-1) := by
      by_cases h0 : i = 0
      · exact Or.inl h0
      · right
        intro hm
        have q := t.spaced _ (sub _ hm)
        rw [show i-1+1=i by omega] at q
        exact q hi
    have suc : ¬ s.h (i+1) := fun h => t.spaced _ hi (sub _ h)
    have av : free s i := by
      rw [free,b]
      exact ⟨fun z => t.left (z ▸ hi), by omega⟩
    have aw : free s (i+1) := by
      rw [free,b]
      refine ⟨by omega,fun z => t.right ?_⟩
      rwa [show n-1=i by omega]
    by_cases par : i % 2 = (if e then 0 else 1)
    · exact (r.2 i (by omega) par ⟨mo,av,missing,prev⟩).2.2.1 hi
    · have next : (i+1)%2 = (if e then 0 else 1) := by cases e <;> simp at par ⊢ <;> omega
      have z := r.2 (i+1) lt next ⟨mo,aw,suc,Or.inr missing⟩
      rcases z.2.2.2 with h|h
      · omega
      · exact h hi
  cases s
  cases t
  simp_all

structure Configuration (i j k : Nat) where
  l : Strip i
  m : Strip j
  r : Strip k
  xsum : l.a.p + m.a.p + r.a.p = 1
  ysum : l.a.q + m.a.q + r.a.q = 1
  lm : l.a.c = m.a.d
  mr : m.a.c = r.a.d
  rl : r.a.c = l.a.d

theorem balanced (s : Strip n) : s.a.p + s.a.d = s.a.c + s.a.q := by
  have h := s.valid
  cases e : s.mode <;> simp [e,Valid] at h <;> omega

variable {i j k : Nat}
def Configuration.outside (s : Configuration i j k) : Boundary :=
  ⟨s.l.a,s.m.a,s.r.a,s.xsum,s.ysum,s.lm,s.mr,s.rl,
    balanced s.l,balanced s.m,balanced s.r⟩

/-- In the tiling model the prescribed marks determine the entire configuration. -/
theorem force_configuration (hi : 4 ≤ i) (hj : 4 ≤ j) (hk : 4 ≤ k)
    (ei : i%2 = 0) (ej : j%2 = 0)
    {s t : Configuration i j k}
    (l : Records true s.l t.l) (m : Records true s.m t.m)
    (r : Records false s.r t.r) : s = t := by
  have b : s.outside = t.outside :=
    boundary_unique (even_transfer hi ei l) (even_transfer hj ej m) (odd_transfer hk r)
  have u := same_strip l (congrArg Boundary.a b)
  have v := same_strip m (congrArg Boundary.b b)
  have w := same_strip r (congrArg Boundary.c b)
  cases s
  cases t
  simp_all

/-- If only whole ends can change, a gained path needs both ends. -/
theorem short_boundary {s t : Boundary}
    (a : Paired s.a t.a) (b : Paired s.b t.b) (c : Paired s.c t.c)
    (ab : ¬ (s.a.p < t.a.p ∧ s.b.q < t.b.q))
    (bc : ¬ (s.b.p < t.b.p ∧ s.c.q < t.c.q))
    (ca : ¬ (s.c.p < t.c.p ∧ s.a.q < t.a.q)) : s = t := by
  rcases s with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_⟩
  rcases t with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_⟩
  simp only [Paired,Boundary.mk.injEq,Port.mk.injEq] at *
  dsimp at *
  have helper (u v w z : Nat) (h : ¬ (u < v ∧ w < z))
      (eq : u+z = v+w) : v ≤ u := by omega
  have g := helper _ _ _ _ ab (by omega)
  have h := helper _ _ _ _ bc (by omega)
  have f := helper _ _ _ _ ca (by omega)
  clear ab bc ca
  omega

/-- Integer rounding after the two incidence bounds and explicit witnesses. -/
theorem sandwich (P pack cover : Nat) (w : 3*P+1 ≤ pack)
    (u : 2*pack ≤ 6*P+3) (l : 6*P+3 ≤ 2*cover) (v : cover ≤ 3*P+2) :
    pack = 3*P+1 ∧ cover = 3*P+2 := by omega

end Theta
