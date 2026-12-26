import Incidence
namespace Alternating
open Incidence
variable {V E : Type} {inc : V → E → Prop} {a b : E → Prop}

/- Connectivity of the symmetric difference expressed by cuts in
the edge adjacency graph. At a changed vertex the two incident matching
edges are distinct. Their union consequently has local degree two. -/
def Changed (a b : E → Prop) (e : E) := ¬(a e ↔ b e)
def Closed (inc : V → E → Prop) (a b C : E → Prop) :=
  ∀ v e f, inc v e → inc v f → Changed a b e → Changed a b f → C e → C f
def Connected (inc : V → E → Prop) (a b : E → Prop) :=
  a ≠ b ∧ ∀ C, Closed inc a b C → ∀ e f, Changed a b e → Changed a b f → C e → C f
def swapOn (a b C : E → Prop) (e : E) := (C e ∧ b e) ∨ (¬C e ∧ a e)

theorem degreeTwo (A : Perfect inc a) (B : Perfect inc b) (v : V)
    (t : ∃ e, inc v e ∧ Changed a b e) :
    ∃ e f, e≠f ∧ a e ∧ ¬ b e ∧ b f ∧ ¬ a f ∧
       ∀ z, inc v z ∧ Changed a b z ↔ z=e ∨ z=f := by
  obtain ⟨e,x,y,h⟩ := A v
  obtain ⟨f,p,q,g⟩ := B v
  obtain ⟨w,u,r⟩ := t
  have ne : e≠f := by
    rintro rfl
    apply r
    exact ⟨fun l => (h w l u).symm ▸ p,fun l => (g w l u).symm ▸ x⟩
  have i : ¬b e := fun z => ne (g e z y)
  have j : ¬a f := fun z => ne (h f z q).symm
  refine ⟨e,f,ne,x,i,p,j,?_⟩
  intro z
  constructor
  · rintro ⟨c,d⟩
    by_cases k : a z
    · exact Or.inl (h z k c)
    by_cases l : b z
    · exact Or.inr (g z l c)
    exact (d (by simp [k,l])).elim
  rintro (rfl|rfl)
  · exact ⟨y,fun d => i (d.mp x)⟩
  exact ⟨q,fun d => j (d.mpr p)⟩

theorem switched (A : Perfect inc a) (B : Perfect inc b) {C : E → Prop}
    (h : Closed inc a b C) : Perfect inc (swapOn a b C) := by
  intro v
  by_cases t : ∃ e, inc v e ∧ Changed a b e ∧ C e
  · obtain ⟨e,i,u,k⟩ := t
    have H : ∀ z, inc v z → (swapOn a b C z ↔ b z) := by
      intro z j
      by_cases d : Changed a b z
      · simp [swapOn,h v e z i j u d k]
      have x : a z ↔ b z := Classical.byContradiction d
      unfold swapOn; grind
    obtain ⟨z,p,q,g⟩ := B v
    exact ⟨z,(H z q).mpr p,q,fun w m l => g w ((H w l).mp m) l⟩
  have H : ∀ z, inc v z → (swapOn a b C z ↔ a z) := by
    intro z j
    by_cases k : C z
    · have x : a z ↔ b z := Classical.byContradiction fun d => t ⟨z,j,d,k⟩
      simp [swapOn,k,x]
    simp [swapOn,k]
  obtain ⟨z,p,q,g⟩ := A v
  exact ⟨z,(H z q).mpr p,q,fun w m l => g w ((H w l).mp m) l⟩

theorem component {b : E → Prop} (A : Perfect inc a) (B : Perfect inc b) (ne : a≠b)
    (L : List E) (f : ∀ e, Changed a b e → e∈L) :
    ∃ c, Perfect inc c ∧ Connected inc a c ∧
      (∀ e, Changed a c e → Changed a b e) ∧
      (∀ e, a e → ¬c e → ¬b e) := by
  classical
  by_cases t : Connected inc a b
  · exact ⟨b,B,t,fun _ d => d,fun _ _ d => d⟩
  have u : ∃ C, Closed inc a b C ∧ ∃ e g, Changed a b e ∧ Changed a b g ∧ C e ∧ ¬C g := by
    apply Classical.byContradiction
    intro miss
    exact t ⟨ne,fun C h e g x y z => Classical.byContradiction fun w =>
      miss ⟨C,h,e,g,x,y,z,w⟩⟩
  obtain ⟨C,h,e,g,x,y,z,w⟩ := u
  have d : a≠swapOn a b C := by
    intro eq
    have r := congrFun eq e
    exact x (by simpa [swapOn,z] using Iff.of_eq r)
  have r : ∀ v, Changed a (swapOn a b C) v → C v ∧ Changed a b v := by
    intro v q
    by_cases p : C v
    · exact ⟨p,by simpa [Changed,swapOn,p] using q⟩
    exact False.elim (q (by simp [swapOn,p]))
  let J := L.filter fun v => decide (C v)
  have lt : J.length<L.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨g,f _ y,by simp [w]⟩
  obtain ⟨c,k,l,s,t'⟩ := component A (switched A B h) d J (by
    intro v q
    obtain ⟨p,i⟩ := r v q
    exact List.mem_filter.mpr ⟨f _ i,by simp [p]⟩)
  refine ⟨c,k,l,fun v q => (r _ (s _ q)).2,?_⟩
  intro v hv nv bv
  apply t' _ hv nv
  by_cases p : C v <;> simp [swapOn,p,hv,bv]
termination_by L.length
decreasing_by exact lt

def Frame (inc : V → E → Prop) (R : E → Prop) :=
  ∃ a b, Perfect inc a ∧ Perfect inc b ∧ Connected inc a b ∧
    ∀ e, R e ↔ a e ∧ ¬b e
theorem frameCriterion (inc : V → E → Prop) (L S : List E) (fin : ∀ e, e∈L) :
    Complete inc S ↔ ∀ R, Frame inc R → ∃ e∈S, R e := by
  rw [ordered]
  constructor
  · rintro h R ⟨a,b,A,B,t,q⟩
    obtain ⟨e,g,r⟩ := h _ _ A B t.1
    exact ⟨e,g,(q e).mpr r⟩
  intro h a b A B ne
  obtain ⟨c,u,v,_,s⟩ := component A B ne L (fun e _ => fin e)
  obtain ⟨e,i,j,k⟩ := h (fun e => a e ∧ ¬c e) ⟨a,c,A,u,v,fun _ => Iff.rfl⟩
  exact ⟨e,i,j,s _ j k⟩
end Alternating
