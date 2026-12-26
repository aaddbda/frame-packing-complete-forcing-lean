import Std
/- Multiplicity represents twice a fractional weight. Frames and edge
   selections can both be repeated. We prove the incidence inequality
   before using the graph-specific inputs described in the paper. -/
namespace Incidence

def Perfect {V E : Type} (inc : V → E → Prop) (m : E → Prop) : Prop :=
  ∀ v, ∃ e, m e ∧ inc v e ∧ ∀ f, m f → inc v f → f = e

def Complete {V E : Type} (inc : V → E → Prop) (s : List E) : Prop :=
  ∀ m n, Perfect inc m → Perfect inc n →
    (∀ e ∈ s, m e → n e) → m = n

theorem ordered {V E : Type} (inc : V → E → Prop) (s : List E) :
    Complete inc s ↔ ∀ m n, Perfect inc m → Perfect inc n → m ≠ n →
      ∃ e ∈ s, m e ∧ ¬ n e := by
  constructor
  · intro h m n hm hn ne
    apply Classical.byContradiction
    intro miss
    apply ne
    apply h m n hm hn
    intro e es me
    exact Classical.byContradiction fun hne => miss ⟨e,es,me,hne⟩
  · intro h m n hm hn incl
    apply Classical.byContradiction
    intro ne
    obtain ⟨e,he,me,nne⟩ := h m n hm hn ne
    exact nne (incl e he me)

variable {A B : Type}
def total (l : List A) (w : A → Nat) : Nat :=
  (l.map w).sum

theorem split (l : List A) (f g : A → Nat) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem exchange (x : List A) (y : List B) (f : A → B → Nat) :
    total x (fun a => total y (f a)) =
    total y (fun b => total x (fun a => f a b)) := by
  induction x with
  | nil =>
    induction y with
    | nil => rfl
    | cons b y ih =>
      simp only [total,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at *
      omega
  | cons a x ih =>
    have step := split y (f a) (fun b => total x (fun z => f z b))
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem lower (x : List A) (f : A → Nat) (k : Nat) (h : ∀ a ∈ x, k ≤ f a) :
    k * x.length ≤ total x f := by
  induction x with
  | nil => simp [total]
  | cons a x ih =>
    have ha := h a (by simp)
    have hx := ih (fun b hb => h b (by simp [hb]))
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
    omega

theorem upper (x : List A) (f : A → Nat) (k : Nat) (h : ∀ a ∈ x, f a ≤ k) :
    total x f ≤ k * x.length := by
  induction x with
  | nil => simp [total]
  | cons a x ih =>
    have ha := h a (by simp)
    have hx := ih (fun b hb => h b (by simp [hb]))
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
    omega

theorem capacity (x : List A) (y : List B) (f : A → B → Nat) {d k : Nat}
    (row : ∀ a ∈ x, d ≤ total y (f a))
    (col : ∀ b ∈ y, total x (fun a => f a b) ≤ k) :
    d * x.length ≤ k * y.length := by
  have h := lower x (fun a => total y (f a)) d row
  rw [exchange] at h
  exact Nat.le_trans h (upper y _ k col)

def cell (r : A → Bool) (e : A) : Nat := (r e).toNat

/-- The row list contains two copies of each rail frame, one of each
consecutive rung frame and three path frames. -/
theorem cover_bound (P : Nat) (rows : List (A → Bool)) (marks : List A)
    (size : rows.length = 6*P+3)
    (hit : ∀ r ∈ rows, 1 ≤ total marks (cell r))
    (load : ∀ e ∈ marks, total rows (fun r => cell r e) ≤ 2) :
    3*P+2 ≤ marks.length := by
  have h := capacity rows marks cell hit load
  omega

theorem packing_bound (P : Nat) (pack : List (A → Bool)) (inside : List A)
    (size : inside.length = 6*P+3)
    (two : ∀ r ∈ pack, 2 ≤ total inside (cell r))
    (disjoint : ∀ e ∈ inside, total pack (fun r => cell r e) ≤ 1) :
    pack.length ≤ 3*P+1 := by
  have h := capacity pack inside cell two disjoint
  omega

end Incidence
