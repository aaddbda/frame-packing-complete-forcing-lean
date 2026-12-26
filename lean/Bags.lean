import Loss
namespace Ladder
open Theta
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
/-- Finite multiset sum. A leaf is one ordered difference, internal nodes
concatenate the two multisets adding the pointwise multiplicities. -/
inductive Bag {A : Type} (z : A) (join : A → A → A) (row : A → Prop) : Nat → A → Prop
| empty : Bag z join row 0 z
| leaf {a} : row a → Bag z join row 1 a
| pair {n m a b} : Bag z join row n a → Bag z join row m b → Bag z join row (n+m) (join a b)

theorem Bag.weight {A : Type} {z : A} {j : A → A → A} {R : A → Prop}
    {n a} (b : Bag z j R n a) (f : A → Nat) (h : ∀ x y, f (j x y) = f x + f y)
    (k : Nat) (l : ∀ x, R x → k ≤ f x) : n*k ≤ f a := by
  induction b with
  | empty => simp
  | leaf t => simpa using l _ t
  | pair _ _ ha hb => rw [h,Nat.add_mul]; exact Nat.add_le_add ha hb

theorem Bag.lift {A D : Type} {z : A} {j : A → A → A} {R : A → Prop}
    {w : D} {op : D → D → D} {S : D → Prop}
    {n a} (b : Bag z j R n a) (f : A → D)
    (e : f z=w) (h : ∀ x y, f (j x y) = op (f x) (f y))
    (l : ∀ x, R x → S (f x)) : Bag w op S n (f a) := by
  induction b with
  | empty => rw [e]; exact .empty
  | leaf t => exact .leaf (l _ t)
  | pair _ _ ha hb => rw [h]; exact .pair ha hb

def zero3 : Tri := ⟨blank,blank,blank⟩
def join3 (a b : Tri) : Tri := ⟨plus a.u b.u,plus a.v b.v,plus a.w b.w⟩
def diff3 (a b : Tri) : Tri := ⟨minus a.u b.u,minus a.v b.v,minus a.w b.w⟩
def zero2 : Duo := ⟨blank,blank⟩
def join2 (a b : Duo) : Duo := ⟨plus a.u b.u,plus a.v b.v⟩
def diff2 (a b : Duo) : Duo := ⟨minus a.u b.u,minus a.v b.v⟩
def Row3 (i j k : Nat) (r : Tri) :=
  ∃ a b, PM3 i j k a ∧ PM3 i j k b ∧ ¬Same3 i j k a b ∧ r=diff3 a b
def Row2 (i j : Nat) (r : Duo) :=
  ∃ a b, PM2 i j a ∧ PM2 i j b ∧ ¬Same2 i j a b ∧ r=diff2 a b

def Cap (n c : Nat) (a : B) :=
  (∀ i, i<n → a.x i≤c ∧ a.y i≤c) ∧ (∀ i, i≤n → a.v i≤c) ∧
    a.a.p≤c ∧ a.a.c≤c ∧ a.a.d≤c ∧ a.a.q≤c
def Pack3 (i j k c t : Nat) :=
  ∃ r, Bag zero3 join3 (Row3 i j k) t r ∧ Cap i c r.u ∧ Cap j c r.v ∧ Cap k c r.w
def Pack2 (i j c t : Nat) :=
  ∃ r, Bag zero2 join2 (Row2 i j) t r ∧ Cap i c r.u ∧ Cap j c r.v

def value (n : Nat) (s b : B) :=
  num n (fun i => s.x i*b.x i + s.y i*b.y i) +
  num (n+1) (fun i => s.v i * b.v i)
def ve (s b : B) := s.a.p*b.a.p+s.a.c*b.a.c+s.a.q*b.a.q
def val3 (i j k : Nat) (s b : Tri) := value i s.u b.u + value j s.v b.v +
  value k s.w b.w + ve s.u b.u + ve s.v b.v + ve s.w b.w
def val2 (i j : Nat) (s b : Duo) := value i s.u b.u + value j s.v b.v +
  ve s.u b.u + s.u.a.d*b.u.a.d
def Covers3 (i j k d : Nat) (s : Tri) := ∀ b, Row3 i j k b → d ≤ val3 i j k s b
def Covers2 (i j d : Nat) (s : Duo) := ∀ b, Row2 i j b → d ≤ val2 i j s b
theorem mulsum (n c : Nat) (f : Nat → Nat) :
    num n (fun i => f i*c) = num n f*c := by
  induction n with
  | zero => simp [num]
  | succ n ih => rw [step,step n f,ih,Nat.add_mul]

theorem capBound {n c : Nat} (s : B) {b : B} (h : Cap n c b) :
    value n s b ≤ slots n s*c ∧ ve s b ≤ outside s*c ∧ s.a.d*b.a.d ≤ s.a.d*c := by
  unfold value slots ve outside
  refine ⟨?_,?_,Nat.mul_le_mul_left _ h.2.2.2.2.1⟩
  · rw [Nat.add_mul,← mulsum,← mulsum]
    apply Nat.add_le_add
    · apply mono
      intro i hi
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (h.1 i hi).1) (Nat.mul_le_mul_left _ (h.1 i hi).2)
    · exact mono (fun i hi => Nat.mul_le_mul_left _ (h.2.1 i (by omega)))
  · simp only [Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h.2.2.1)
      (Nat.mul_le_mul_left _ h.2.2.2.1)) (Nat.mul_le_mul_left _ h.2.2.2.2.2)

theorem valAdd (n : Nat) (s a b : B) :
    value n s (plus a b)=value n s a+value n s b := by
  have h : (fun i => s.x i * (a.x i+b.x i) + s.y i * (a.y i+b.y i)) =
      (fun i => (s.x i*a.x i+s.y i*a.y i)+(s.x i*b.x i+s.y i*b.y i)) := by
    funext i; simp only [Nat.mul_add]; omega
  simp only [value,plus,h,add,Nat.mul_add]
  omega

theorem weak3 {i j k c d t : Nat} {s : Tri} (pack : Pack3 i j k c t)
    (cover : Covers3 i j k d s) : t*d ≤ cost3 i j k s*c := by
  obtain ⟨b,r,u,v,w⟩ := pack
  have h := r.weight (val3 i j k s) (by
    intro a b
    simp only [val3,join3,valAdd]
    simp only [ve,plus,Nat.mul_add]
    omega) d cover
  have := capBound s.u u
  have := capBound s.v v
  have := capBound s.w w
  simp only [cost3,Nat.add_mul]
  unfold val3 at h
  omega

theorem weak2 {i j c d t : Nat} {s : Duo} (pack : Pack2 i j c t)
    (cover : Covers2 i j d s) : t*d ≤ cost2 i j s*c := by
  obtain ⟨b,r,u,v⟩ := pack
  have h := r.weight (val2 i j s) (by
    intro a b
    simp only [val2,join2,valAdd]
    simp only [ve,plus,Nat.mul_add]
    omega) d cover
  have := capBound s.u u
  have := capBound s.v v
  simp only [cost2,Nat.add_mul]
  unfold val2 at h
  omega

end Ladder
