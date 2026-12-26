import Ladder
namespace Ladder
open Theta Mode
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def num (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum
theorem step (n : Nat) (f : Nat → Nat) : num (n+1) f = num n f + f n := by
  simp [num,List.range_succ]
theorem mono {f g : Nat → Nat} {n : Nat} (h : ∀ i, i<n → f i ≤ g i) :
    num n f ≤ num n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [step,step]
    exact Nat.add_le_add (ih fun i a => h i (by omega)) (h n (by omega))
theorem add (n : Nat) (f g : Nat → Nat) :
    num n (fun i => f i+g i) = num n f + num n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step,step n f,step n g,ih]; omega
theorem constant (n k : Nat) : num n (fun _ => k) = n*k := by
  induction n with
  | zero => simp [num]
  | succ n ih => rw [step,ih,Nat.succ_mul]

def slots (n : Nat) (m : B) := num n (fun i => m.x i + m.y i) + num (n+1) m.v
def Keep (n : Nat) (s m l : B) :=
  (∀ i, i<n → (0<s.x i → m.x i=1 → l.x i=1) ∧ (0<s.y i → m.y i=1 → l.y i=1)) ∧
  (∀ i, i≤n → 0<s.v i → m.v i=1 → l.v i=1)
def K (s a b : Nat) := 0<s → a=1 → b=1
def ZeroP : Port := ⟨0,0,0,0⟩
def basic (n u v : Nat) : B :=
  ⟨⟨u,u,v,v⟩, fun _ => 0, fun _ => 0,
    fun i => if i=0 then 1-u else if i=n then 1-v else 1⟩
def flip (j : Nat) : B :=
  ⟨ZeroP, fun i => if i=j then 1 else 0, fun i => if i=j then 1 else 0,
    fun i => if i=j ∨ i=j+1 then 0 else 1⟩

theorem baseFit {n u v : Nat} (hn : 0<n) (hu : u≤1) (hv : v≤1) :
    Fit n (basic n u v) := by
  simp [Fit,basic,show n≠0 by omega]
  grind

theorem flipFit {n j : Nat} (h : j<n) : Fit n (flip j) := by
  simp [Fit,flip,ZeroP]
  grind

def Sq (n : Nat) (s : B) :=
  ∀ i, i<n → 0<s.x i+s.y i ∧ 0<s.v i+s.v (i+1)

theorem sqForce {n : Nat} {s : B}
    (h : ∀ i, i<n → (Keep n s (flip i) (basic n 0 0) → False) ∧
                         (Keep n s (basic n 0 0) (flip i) → False)) : Sq n s := by
  intro i hi
  obtain ⟨u,v⟩ := h i hi
  constructor
  · apply Classical.byContradiction
    intro miss
    apply u
    simp [Keep,flip,basic]
    grind
  · apply Classical.byContradiction
    intro miss
    apply v
    simp [Keep,flip,basic]
    grind

theorem railLower {n : Nat} {s : B} (h : Sq n s) :
    n ≤ num n (fun i => s.x i+s.y i) := by
  have t := mono (n:=n) (f:=fun _ => 1) (g:=fun i => s.x i+s.y i) fun i h' => (h i h').1
  simpa [constant] using t

theorem rungLower {s : B} (p : Nat)
    (h : ∀ i, i<2*p → 0<s.v i+s.v (i+1)) :
    p + s.v 0 ≤ num (2*p+1) s.v ∧ p + s.v (2*p) ≤ num (2*p+1) s.v := by
  induction p with
  | zero => simp [step,num]
  | succ p ih =>
    have h1 := h (2*p) (by omega)
    have h2 := h (2*p+1) (by omega)
    have := ih (fun i hi => h i (by omega))
    rw [show 2*(p+1)=2*p+1+1 by omega, step (2*p+1+1),step (2*p+1)]
    omega

theorem sqT (p : Nat) (s : B) (h : Sq (2*p) s) :
    6*p + s.v 0 + s.v (2*p) ≤ 2*slots (2*p) s := by
  have := railLower h
  have := rungLower (s:=s) p (fun i hi => (h i hi).2)
  unfold slots
  omega

theorem sqD (p : Nat) (s : B) (h : Sq (2*p+1) s) :
    3*p+2 ≤ slots (2*p+1) s := by
  have := railLower h
  have := rungLower (s:=s) p (fun i hi => (h i (by omega)).2)
  have := (h (2*p) (by omega)).2
  unfold slots
  rw [step (2*p+1)]
  omega

def mark (n : Nat) (e : Bool) : B :=
  ⟨ZeroP, fun i => if (if e then 0<i ∧ i+1<n else i<2) then 1 else 0,
          fun i => if (if e then 0<i ∧ i+1<n else i<2) then 0 else 1,
          fun i => if i%2 = (if e then 0 else 1) then 1 else 0⟩
def cross : B := ⟨⟨1,0,0,0⟩,fun _ => 0,fun _ => 1,fun i => if i%2=1 then 1 else 0⟩

theorem oddCount (p : Nat) (e : Bool) :
    num (2*p) (fun i => if i%2=(if e then 0 else 1) then 1 else 0) = p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [show 2*(p+1)=2*p+1+1 by omega,step (2*p+1),step (2*p),ih]
    cases e <;> simp [show 2*p%2=0 by omega,show (2*p+1)%2=1 by omega] <;> omega

theorem sizeT (p : Nat) (e : Bool) : slots (2*p) (mark (2*p) e) =
    3*p+(if e then 1 else 0) := by
  unfold slots mark
  dsimp
  rw [step (2*p),oddCount]
  have a : (fun i : Nat => (if (if e then 0<i ∧ i+1<2*p else i<2) then 1 else 0) +
          (if (if e then 0<i ∧ i+1<2*p else i<2) then 0 else 1)) = (fun _ => 1) := by
    funext i; grind
  rw [a,constant]
  cases e <;> simp [show 2*p%2=0 by omega] <;> omega

theorem sizeD (p : Nat) : slots (2*p+1) cross = 3*p+2 := by
  have h := oddCount (p+1) false
  simp only [Bool.false_eq_true,ite_false,show 2*(p+1)=2*p+1+1 by omega] at h
  unfold slots cross
  dsimp
  rw [constant,h]
  omega

theorem keepT {n : Nat} (hn : 4≤n) (en : n%2=0) {m l : B}
    (vm : Fit n m) (vl : Fit n l) (e : Bool) (k : Keep n (mark n e) m l) :
    (if e then Down m.a l.a else Paired m.a l.a) ∧ (m.a=l.a → Same n m l) := by
  apply transfer hn en vm vl e
  · intro i hi
    have a := k.1 i hi
    unfold flag
    simp [mark] at a
    grind
  · intro i hi r
    exact k.2 i hi (by simp [mark,r])
end Ladder
