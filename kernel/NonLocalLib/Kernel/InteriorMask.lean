module
public import NonLocalLib.Kernel.InteriorTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior approximations of arbitrary Borel indicators by bounded pointwise limits
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D A B : Set E} {u v : E → ℝ}

def window (D A : Set E) : E → ℝ := (D ∩ A).indicator (fun _ => (1:ℝ))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem window_eq (D A : Set E) {x : E} (hx : x ∈ D) :
    window D A x = A.indicator (fun _ => (1:ℝ)) x := by
  by_cases h : x ∈ A <;> simp [window,hx,h]

theorem Interior.mono (h : Interior D u) (hh : D ⊆ A) : Interior A u := by
  induction h with
  | test u hd hc hs hb => exact .test u hd hc (hs.trans hh) hb
  | limit u v _ ht ih => exact .limit u v ih ht

variable [FiniteDimensional ℝ E]

theorem mask_open (ho : IsOpen D) (ha : IsOpen A) : Interior D (window D A) := by
  classical
  let V := D ∩ A
  have hv : IsOpen V := ho.inter ha
  let : LocallyCompactSpace V := hv.locallyCompactSpace
  let K := fun n => Subtype.val '' compactCovering V n
  have hk (n) : IsCompact (K n) := (isCompact_compactCovering V n).image continuous_subtypeVal
  have hs (n) : K n ⊆ V := image_subset_iff.mpr (fun x _ => x.property)
  have hl (n) : ∃ u : E → ℝ, Interior V u ∧ ∀ x ∈ K n, u x = 1 := by
    obtain ⟨W,hw,ha,hb,hc⟩ := exists_open_between_and_isCompact_closure (hk n) hv (hs n)
    obtain ⟨u,hd,hu,hs',he⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n:=1) hw (hk n).isClosed ha
    have ht : tsupport u = closure W := by rw [tsupport,hs']
    exact ⟨u,.test _ hd (ht.symm ▸ hc : IsCompact (tsupport u)) (ht.subset.trans hb)
      (fun x => hu (mem_range_self x)),fun x => (he x).mp⟩
  choose f hf he using hl
  apply Interior.limit _ f
  · intro n
    have hh : V ⊆ D := inter_subset_left
    exact (hf n).mono hh
  intro x
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ V
  · obtain ⟨i,hi⟩ := exists_mem_compactCovering (⟨x,hx⟩ : V)
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (indicator_of_mem hx (fun _ => (1:ℝ))).trans
      (he n x ⟨_,compactCovering_subset V hn hi,rfl⟩).symm
  exact Eventually.of_forall fun n =>
    (indicator_of_notMem hx (fun _ => (1:ℝ))).trans ((hf n).off hx).symm

theorem mask_compl (ho : IsOpen D) (h : Interior D (window D A)) :
    Interior D (window D Aᶜ) := by
  have he : window D Aᶜ = fun x => window D univ x * (1 - window D A x) := by
    funext x
    by_cases hx : x ∈ D <;> by_cases ha : x ∈ A <;> simp [window,hx,ha]
  rw [he]
  exact (mask_open ho isOpen_univ).cut h

theorem mask_union (ho : IsOpen D) (ha : Interior D (window D A)) (hb : Interior D (window D B)) :
    Interior D (window D (A ∪ B)) := by
  have he : window D (A ∪ B) = fun x => window D univ x *
      (1 - window D Aᶜ x * (1 - window D B x)) := by
    funext x
    by_cases hx : x ∈ D <;> by_cases h : x ∈ A <;> by_cases g : x ∈ B <;> simp [window,hx,h,g]
  rw [he]
  exact (mask_open ho isOpen_univ).cut ((mask_compl ho ha).cut hb)

#print axioms Interior.mono
#print axioms window_eq
#print axioms mask_open
#print axioms mask_compl
#print axioms mask_union

end NonLocalLib.Kernel.Slicing
