import Anti
namespace Ladder
open Theta Mode
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
variable {n i j k p q r : Nat} {m l s : B}

/- z indexes the squares. t and b index the two faces that run the
length of this strip. All predicates refer to actual matching edges. -/
structure Sel where
  z : Nat → Nat
  t : Nat
  b : Nat
def score (n : Nat) (s : Sel) := num n s.z+s.t+s.b
def Legal (n : Nat) (m : B) (s : Sel) :=
  s.t≤1 ∧ s.b≤1 ∧ (∀ i, i<n → s.z i≤1 ∧ (0<s.z i →
      (m.x i=1 ∧ m.y i=1) ∨ (m.v i=1 ∧ m.v (i+1)=1))) ∧
  (0<s.t+s.b → ∀ i, i≤n → m.v i=0)
def Apart (n : Nat) (s : Sel) :=
  (∀ i, i+1<n → s.z i+s.z (i+1)≤1) ∧ (0<s.t+s.b → ∀ i, i<n → s.z i=0)
def Touch (n j : Nat) (m prev next : B) (s : Sel) :=
  Legal n m s ∧
  (0<s.t → m.a.p+prev.a.p=1 ∧ prev.a.p+prev.v 0=1 ∧ prev.a.c+prev.v 0=1) ∧
  (0<s.b → m.a.q+next.a.q=1 ∧ next.a.q+next.v j=1 ∧ next.a.d+next.v j=1)
def Sep (j : Nat) (s t : Sel) :=
  s.t+t.t≤1 ∧ s.b+t.b≤1 ∧ s.b+t.t≤1 ∧ s.z 0+t.t≤1 ∧ s.b+t.z (j-1)≤1
def Mark3 (i j k : Nat) (a : Tri) (s t u : Sel) (cl : Bool) :=
  PM3 i j k a ∧ Touch i j a.u a.w a.v s ∧ Touch j k a.v a.u a.w t ∧
  Touch k i a.w a.v a.u u ∧ (cl=true → Apart i s ∧ Apart j t ∧ Apart k u ∧
   Sep j s t ∧ Sep k t u ∧ Sep i u s)
def TouchD (n j : Nat) (m other : B) (s : Sel) :=
  Legal n m s ∧
  (0<s.t → m.a.p+other.v 0=1 ∧ m.a.q+other.v 0=1) ∧
  (0<s.b → m.a.c+other.v j=1 ∧ m.a.d+other.v j=1)
def SepD (j : Nat) (s t : Sel) :=
  (0<s.t → t.t+t.b+t.z 0=0) ∧ (0<s.b → t.t+t.b+t.z (j-1)=0)
def Mark2 (i j : Nat) (a : Duo) (s t : Sel) (cl : Bool) :=
  PM2 i j a ∧ TouchD i j a.u a.v s ∧ TouchD j i a.v a.u t ∧
    (cl=true → Apart i s ∧ Apart j t ∧ SepD j s t ∧ SepD i t s)
def Ach (i j k : Nat) (cl : Bool) (v : Nat) :=
  ∃ a s t u, Mark3 i j k a s t u cl ∧ score i s + score j t + score k u=v
def AchD (i j : Nat) (cl : Bool) (v : Nat) :=
  ∃ a s t, Mark2 i j a s t cl ∧ score i s + score j t=v
def Peak (f : Nat → Prop) (v : Nat) := f v ∧ ∀ z, f z → z≤v

variable {t : Sel}
theorem atmost (f : Nat → Nat) (h : ∀ i, i<n → f i≤1) : num n f≤n := by
  simpa [constant] using mono (n:=n) (f:=f) (g:=fun _ => 1) h
theorem spaced (h : 2*p-1≤n) (u : n≤2*p) (f : Nat → Nat)
    (b : ∀ i, i<n → f i≤1) (c : ∀ i, i+1<n → f i+f (i+1)≤1) : num n f≤p := by
  by_cases e : n=2*p
  · subst n; rw [sumPair]; apply atmost; intro i hi; exact c _ (by omega)
  rw [show n=2*(p-1)+1 by omega,step,sumPair]
  have := atmost (n:=p-1) (fun i => f (2*i)+f (2*i+1)) fun i hi => c _ (by omega)
  have := b (2*(p-1)) (by omega)
  omega
theorem clBound (hp : 2≤p) (h : 2*p-1≤n) (u : n≤2*p) (b : Legal n m t)
    (a : Apart n t) : score n t≤p := by
  unfold score
  by_cases e : 0<t.t+t.b
  · have w := numEq (n:=n) (f:=t.z) (g:=fun _ => 0) (a.2 e)
    rw [w,constant]
    have := b.1; have := b.2.1; omega
  have := spaced h u t.z (fun i hi => (b.2.2.1 i hi).1) a.1
  omega
theorem frBound (h : 2*p-1≤n) (u : n≤2*p) (f : Fit n m) (b : Legal n m t) :
    score n t≤n ∨ (0<t.t+t.b ∧ score n t≤p+2) := by
  unfold score
  by_cases e : 0<t.t+t.b
  · have w : ∀ i, i<n → 0<t.z i → m.x i=1 ∧ m.y i=1 := by
      intro i hi a
      have := (b.2.2.1 i hi).2 a
      have := b.2.2.2 e i (by omega)
      omega
    have v := spaced h u t.z (fun i hi => (b.2.2.1 i hi).1) (by
      intro i hi
      have := f.2.1 i hi
      have := w i (by omega)
      have := w (i+1) hi
      have := (b.2.2.1 i (by omega)).1
      have := (b.2.2.1 (i+1) hi).1
      omega)
    have := b.1; have := b.2.1
    exact Or.inr ⟨e,by omega⟩
  have := atmost (n:=n) t.z (fun i hi => (b.2.2.1 i hi).1)
  omega
theorem frStrip (hp : 2≤p) (f : Fit (2*p) m) (b : Legal (2*p) m t) :
    score (2*p) t≤2*p ∧
    (¬Valid m.a o → score (2*p) t≤2) ∧
    (0<m.a.p+m.a.q → 2<p → score (2*p) t<2*p) := by
  have A := frBound (p:=p) (by omega) (by omega) f b
  refine ⟨by omega,?_,?_⟩
  · intro e
    have v : num (2*p) t.z = num (2*p) (fun _ => 0) := by
      apply numEq
      intro i hi
      have := gapEq f i hi
      have := (rungSpec (by omega) f i (by omega)).2
      have := valid (by omega) f
      have := (b.2.2.1 i hi).2
      simp only [Valid] at *
      grind
    rw [constant] at v
    have := b.1; have := b.2.1
    unfold score; omega
  intro e q
  by_cases H : 0<t.t+t.b
  · have v : num (2*p) t.z≤p := by
      apply spaced (by omega) (by omega) _ (fun i hi => (b.2.2.1 i hi).1)
      intro i hi
      have := b.2.2.2 H i (by omega)
      have := b.2.2.2 H (i+1) (by omega)
      have := b.2.2.1 i (by omega)
      have := b.2.2.1 (i+1) hi
      have := f.2.1 i hi
      omega
    have := b.1; have := b.2.1
    unfold score; omega
  have L := firstSum t.z (2*p-1)
  have R := step (2*p-1) t.z
  rw [show 2*p-1+1=2*p by omega] at L R
  have := atmost (n:=2*p-1) t.z fun i hi => (b.2.2.1 i (by omega)).1
  have := atmost (n:=2*p-1) (fun i => t.z (i+1)) fun i hi => (b.2.2.1 (i+1) (by omega)).1
  have := (b.2.2.1 0 (by omega)).2
  have := (b.2.2.1 (2*p-1) (by omega)).2
  have := f.1
  have := f.2.2
  unfold score
  rw [show 2*p-1+1=2*p by omega] at *
  omega


def every (e : Bool) : Sel := ⟨fun i => if i%2=(if e then 0 else 1) then 1 else 0,0,0⟩
def full : Sel := ⟨fun _ => 1,0,0⟩
theorem everyScore (p : Nat) (e : Bool) : score (2*p) (every e)=p := by
  exact oddCount p e
theorem evD (hp : 3≤p) : score (2*p-1) (every true)=p := by
  have v := step (2*p-1) (every true).z
  rw [show 2*p-1+1=2*p by omega] at v
  have a := everyScore p true
  have e : (every true).z (2*p-1)=0 := by simp [every,show (2*p-1)%2≠0 by omega]
  rw [e] at v
  unfold score at *
  rw [v] at a
  exact a
theorem everyApart (n : Nat) (e : Bool) : Apart n (every e) := by
  cases e <;> simp [Apart,every] <;> grind
theorem evLegal {u v : Nat} {e : Bool} (h : u=0 ∨ e=false) (b : v=0 ∨ (e=true ∧ n%2=0)) :
    Legal n (basic n u v) (every e) := by
  cases e <;> simp [Legal,basic,every] at * <;> grind
theorem fullLegal (n : Nat) : Legal n (basic n 0 0) full := by
  simp [Legal,basic,full]
theorem fullSize (n : Nat) : score n full=n := by simp [score,full,constant]

theorem double_faces (p q : Nat) (hp : 3≤p) (hq : 3≤q) :
    Peak (AchD (2*p-1) (2*q-1) true) (p+q) ∧
    Peak (AchD (2*p-1) (2*q-1) false) (2*(p+q)-2) := by
  let a : Duo := ⟨basic (2*p-1) 0 0,basic (2*q-1) 0 0⟩
  have f : PM2 (2*p-1) (2*q-1) a := ⟨baseFit (by omega) (by decide) (by decide),
                     baseFit (by omega) (by decide) (by decide),rfl,rfl,rfl,rfl⟩
  refine ⟨⟨⟨a,every true,every true,⟨f,⟨evLegal (.inl rfl) (.inl rfl),by simp [every],by simp [every]⟩,
        ⟨evLegal (.inl rfl) (.inl rfl),by simp [every],by simp [every]⟩,
        fun _ => ⟨everyApart _ _,everyApart _ _,by simp [SepD,every],by simp [SepD,every]⟩⟩,
        by rw [evD hp,evD hq]⟩,?_⟩,
       ⟨⟨a,full,full,⟨f,⟨fullLegal _,by simp [full],by simp [full]⟩,
        ⟨fullLegal _,by simp [full],by simp [full]⟩,by simp⟩,by rw [fullSize,fullSize]; omega⟩,?_⟩⟩
  · rintro z ⟨m,s,t,⟨_,g,h,d⟩,rfl⟩
    exact Nat.add_le_add (clBound (by omega) (by omega) (by omega) g.1 (d rfl).1)
      (clBound (by omega) (by omega) (by omega) h.1 (d rfl).2.1)
  rintro z ⟨m,s,t,⟨l,g,h,_⟩,rfl⟩
  have := frBound (p:=p) (by omega) (by omega) l.1 g.1
  have := frBound (p:=q) (by omega) (by omega) l.2.1 h.1
  omega

theorem theta_Cl (p q r : Nat) (hp : 2≤p) (hq : 2≤q) (hr : 2≤r) :
    Peak (Ach (2*p) (2*q) (2*r) true) (p+q+r) := by
  refine ⟨⟨path (2*p) (2*q) (2*r),every false,every true,every true,
    ⟨pathPM (by omega) (by omega) (by omega),
    ⟨evLegal (.inr rfl) (.inl rfl),by simp [every],by simp [every]⟩,
    ⟨evLegal (.inl rfl) (.inr ⟨rfl,by omega⟩),by simp [every],by simp [every]⟩,
    ⟨evLegal (.inl rfl) (.inl rfl),by simp [every],by simp [every]⟩,
    fun _ => ⟨everyApart _ _,everyApart _ _,everyApart _ _,?_,?_,?_⟩⟩,
    by rw [everyScore,everyScore,everyScore]⟩,?_⟩
  all_goals try simp [Sep,every]; grind
  rintro z ⟨m,s,t,u,⟨_,a,b,c,d⟩,rfl⟩
  have := clBound hp (by omega) (by omega) a.1 (d rfl).1
  have := clBound hq (by omega) (by omega) b.1 (d rfl).2.1
  have := clBound hr (by omega) (by omega) c.1 (d rfl).2.2.1
  omega

def small (p : Nat) := if p=2 then 1 else 0
def fries (p q r : Nat) := 2*(p+q+r)-2+min 2 (small p+small q+small r)
theorem upperFr (hp : 2≤p) (hq : 2≤q) (hr : 2≤r) {v : Nat}
    (h : Ach (2*p) (2*q) (2*r) false v) : v≤fries p q r := by
  obtain ⟨a,s,t,u,⟨f,x,y,z,_⟩,rfl⟩ := h
  obtain ⟨a1,a2,a3⟩ := frStrip hp f.1 x.1
  obtain ⟨b1,b2,b3⟩ := frStrip hq f.2.1 y.1
  obtain ⟨c1,c2,c3⟩ := frStrip hr f.2.2.1 z.1
  unfold fries
  by_cases plain : Plain a
  · obtain ⟨_,_,_,x,y,z,u,v⟩ := f
    simp only [Plain,Valid,ED] at plain x y z
    clear a2 b2 c2
    unfold small
    split <;> split <;> split <;> omega
  simp only [Plain] at plain
  have d : score (2*p) s≤2 ∨ score (2*q) t≤2 ∨ score (2*r) u≤2 := by
    by_cases h : Valid a.u.a o
    · by_cases g : Valid a.v.a o
      · exact .inr (.inr (c2 fun h' => plain ⟨h,g,h'⟩))
      exact .inr (.inl (b2 g))
    exact .inl (a2 h)
  omega
end Ladder
