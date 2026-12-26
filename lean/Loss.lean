import Two
namespace Ladder
open Theta Mode
set_option maxHeartbeats 180000
set_option linter.unusedSimpArgs false

def minus (a b : B) : B :=
 ⟨⟨a.a.p-b.a.p,a.a.c-b.a.c,a.a.d-b.a.d,a.a.q-b.a.q⟩,
   fun i => a.x i-b.x i,fun i => a.y i-b.y i,fun i => a.v i-b.v i⟩
def plus (a b : B) : B :=
 ⟨⟨a.a.p+b.a.p,a.a.c+b.a.c,a.a.d+b.a.d,a.a.q+b.a.q⟩,
   fun i => a.x i+b.x i,fun i => a.y i+b.y i,fun i => a.v i+b.v i⟩
def blank : B := ⟨ZeroP,fun _ => 0,fun _ => 0,fun _ => 0⟩
theorem Bext {a b : B} (p : a.a=b.a) (x : ∀ i, a.x i=b.x i)
    (y : ∀ i, a.y i=b.y i) (v : ∀ i, a.v i=b.v i) : a=b := by
  cases a; cases b; simp_all; exact ⟨funext x,funext y,funext v⟩
@[simp]
theorem plusBlank (a : B) : plus a blank = a := by rfl
@[simp]
theorem blankPlus (a : B) : plus blank a = a := by simp [plus,blank,ZeroP]
@[simp]
theorem minusSelf (a : B) : minus a a = blank := by simp [minus,blank,ZeroP]

theorem atMost (f : Nat → Nat) {n i : Nat} (hi : i<n) : f i ≤ num n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [step]
    by_cases t : i=n
    · subst i; omega
    · have := ih (by omega); omega
theorem twoAt (f : Nat → Nat) {n i j : Nat} (hi : i<n) (hj : j<n)
    (ne : i≠j) : f i+f j ≤ num n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [step]
    by_cases t : i=n
    · subst i; have := atMost f (n:=n) (i:=j) (by omega); omega
    by_cases u : j=n
    · subst j; have := atMost f (n:=n) (i:=i) (by omega); omega
    have := ih (by omega) (by omega)
    omega

def toll (a : B) (i : Nat) := a.x i+a.y i
def loss (n : Nat) (a b : B) := slots n (minus a b)
variable {n : Nat} {a b : B}

theorem paid (b : B) (n i : Nat) (hi : i<n) : toll b i ≤ slots n b := by
  have := atMost (toll b) hi
  change _ ≤ num n (toll b) + _
  omega

theorem lostMode (hn : 4≤n) (f : Fit n a) (g : Fit n b) (h : loss n a b < 2) :
    Paired a.a b.a := by
  have agree : ∀ i, i+1<n →
      toll (minus a b) i + toll (minus a b) (i+1) + (minus a b).v (i+1) = 0 →
      Paired a.a b.a := by
    intro i hi eq
    have m := gapEq f i (by omega)
    have l := gapEq g i (by omega)
    have u := f.2.1 i hi
    have v := g.2.1 i hi
    have := balFit (by omega) f
    have := balFit (by omega) g
    simp only [toll,minus] at eq
    unfold Paired
    omega
  have clean : ∀ i j, i<n → j<n → i≠j →
      toll (minus a b) i + toll (minus a b) j + (minus a b).v 1 + (minus a b).v 3 ≤ 1 := by
    intro i j hi hj ne
    have := twoAt (toll (minus a b)) hi hj ne
    have := twoAt (minus a b).v (by omega : 1<n+1) (by omega : 3<n+1) (by decide)
    change num n (toll (minus a b)) + num (n+1) (minus a b).v < 2 at h
    omega
  have h02 := clean 0 2 (by omega) (by omega) (by decide)
  have h03 := clean 0 3 (by omega) (by omega) (by decide)
  have h12 := clean 1 2 (by omega) (by omega) (by decide)
  have h13 := clean 1 3 (by omega) (by omega) (by decide)
  have q := agree 0 (by omega)
  have z := agree 2 (by omega)
  simp only [Nat.zero_add,show 2+1=3 by rfl] at q z
  by_cases e : toll (minus a b) 0 + toll (minus a b) 1 + (minus a b).v 1 = 0
  · exact q e
  · exact z (by omega)

theorem gainLeft (hn : 0<n) (f : Fit n a) (g : Fit n b) (p : a.a.p<b.a.p) :
    0<loss n a b := by
  have := f.1
  have := g.1
  have := atMost (toll (minus a b)) (by omega : 0<n)
  have := atMost (minus a b).v (by omega : 0<n+1)
  change 0<num n (toll (minus a b)) + num (n+1) (minus a b).v
  simp only [minus,toll] at *
  omega

theorem gainRight (hn : 0<n) (f : Fit n a) (g : Fit n b) (p : a.a.q<b.a.q) :
    0<loss n a b := by
  have := f.2.2
  have := g.2.2
  have := atMost (toll (minus a b)) (by omega : n-1<n)
  have := atMost (minus a b).v (by omega : n<n+1)
  change 0<num n (toll (minus a b)) + num (n+1) (minus a b).v
  simp only [minus,toll] at *
  omega

theorem sameLow (hn : 4≤n) (f : Fit n a) (g : Fit n b)
    (h : loss n a b < 2) (eq : a.a=b.a) : Same n a b := by
  have sub : ∀ i, i<n → a.x i ≤ b.x i ∧ a.y i ≤ b.y i := by
    intro i hi
    have u := gapEq f i hi
    rw [eq] at u
    have w := gapEq g i hi
    have z := paid (minus a b) n i hi
    change toll (minus a b) i ≤ loss n a b at z
    simp only [toll,minus] at z
    omega
  have atR : ∀ i, i<n → a.x i<b.x i → a.v i>b.v i ∧ a.v (i+1)>b.v (i+1) := by
    intro i hi d
    have u := gapEq f i hi
    rw [eq] at u
    have w := gapEq g i hi
    constructor
    · by_cases e : i=0
      · subst i; have ha := f.1; rw [eq] at ha; have := g.1; omega
      have ha := f.2.1 (i-1) (by omega)
      have hb := g.2.1 (i-1) (by omega)
      have := sub (i-1) (by omega)
      rw [show i-1+1=i by omega] at ha hb
      omega
    · by_cases e : i+1=n
      · have ha := f.2.2
        have hb := g.2.2
        rw [eq,←e,Nat.add_sub_cancel] at ha
        rw [←e,Nat.add_sub_cancel] at hb
        omega
      have := f.2.1 i (by omega)
      have := g.2.1 i (by omega)
      have := sub (i+1) (by omega)
      omega
  have gaps : ∀ i, i<n → a.x i=b.x i ∧ a.y i=b.y i := by
    intro i hi
    have w := twoAt (minus a b).v (by omega : i<n+1) (by omega : i+1<n+1) (by omega)
    have u := gapEq f i hi
    rw [eq] at u
    have := gapEq g i hi
    have := atR i hi
    have := sub i hi
    unfold loss slots at h
    simp only [minus] at w h
    omega
  refine ⟨eq,gaps,?_⟩
  intro z hz
  cases z with
  | zero =>
    have hm := f.1
    have hl := g.1
    rw [eq] at hm
    have := gaps 0 (by omega)
    omega
  | succ z =>
    by_cases e : z+1=n
    · have hm := f.2.2
      have hl := g.2.2
      rw [eq,←e,Nat.add_sub_cancel] at hm
      rw [←e,Nat.add_sub_cancel] at hl
      have := gaps z (by omega)
      omega
    · have := f.2.1 z (by omega)
      have := g.2.1 z (by omega)
      have := gaps z (by omega)
      have := gaps (z+1) (by omega)
      omega

theorem twoInside {i j k : Nat} (hi : 4≤i) (hj : 4≤j) (hk : 4≤k)
    {m l : Tri} (f : PM3 i j k m) (g : PM3 i j k l) (d : ¬Same3 i j k m l) :
    2 ≤ loss i m.u l.u + loss j m.v l.v + loss k m.w l.w := by
  by_cases e : loss i m.u l.u + loss j m.v l.v + loss k m.w l.w < 2
  · have t : bdry (by omega) (by omega) (by omega) f =
        bdry (by omega) (by omega) (by omega) g := by
      apply short_boundary (lostMode hi f.1 g.1 (by omega))
        (lostMode hj f.2.1 g.2.1 (by omega)) (lostMode hk f.2.2.1 g.2.2.1 (by omega))
      · rintro ⟨u,v⟩
        have := gainLeft (by omega) f.1 g.1 u
        have := gainRight (by omega) f.2.1 g.2.1 v
        omega
      · rintro ⟨u,v⟩
        have := gainLeft (by omega) f.2.1 g.2.1 u
        have := gainRight (by omega) f.2.2.1 g.2.2.1 v
        omega
      · rintro ⟨u,v⟩
        have := gainLeft (by omega) f.2.2.1 g.2.2.1 u
        have := gainRight (by omega) f.1 g.1 v
        omega
    exact False.elim (d ⟨sameLow hi f.1 g.1 (by omega) (congrArg Boundary.a t),
      sameLow hj f.2.1 g.2.1 (by omega) (congrArg Boundary.b t),
      sameLow hk f.2.2.1 g.2.2.1 (by omega) (congrArg Boundary.c t)⟩)
  · omega
end Ladder
