module

public import NonLocalLib.Application.F5ScaleRepresentative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A representative that realizes both pure regions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


def Clean (E : Set X) := E ⊆ Blowup.phase E ∧ Eᶜ ⊆ Blowup.phase Eᶜ

theorem Clean.other (h : Clean E) : Clean Eᶜ := by
  rw [Clean,compl_compl]
  exact ⟨h.2,h.1⟩

theorem on_support (he : MeasurableSet E) : ∀ᵐ z ∂vol, z ∈ E → z ∈ Blowup.phase E :=
  (ae_restrict_iff' he).mp Measure.support_mem_ae

theorem choose_clean (he : MeasurableSet E) :
    ∃ F : Set X, MeasurableSet F ∧ (∀ᵐ z ∂vol, z ∈ E ↔ z ∈ F) ∧ Clean F := by
  let G := (E ∩ Blowup.phase E) ∪ (Blowup.phase Eᶜ)ᶜ
  have hg : MeasurableSet G :=
    (he.inter Measure.isClosed_support.measurableSet).union
      Measure.isClosed_support.measurableSet.compl
  have eq : ∀ᵐ z ∂vol, z ∈ E ↔ z ∈ G := by
    filter_upwards [on_support he,on_support he.compl] with z h₁ h₂
    exact ⟨fun h => Or.inl ⟨h,h₁ h⟩, fun h =>
      h.elim (fun h => h.1) (fun h => Classical.byContradiction fun h' => h (h₂ h'))⟩
  have hs : Blowup.phase E = Blowup.phase G := by
    unfold Blowup.phase
    rw [Measure.restrict_congr_set (show E =ᵐ[vol] G from eq)]
  have ht : Blowup.phase Eᶜ = Blowup.phase Gᶜ := by
    unfold Blowup.phase
    rw [Measure.restrict_congr_set (show Eᶜ =ᵐ[vol] Gᶜ from
      eq.mono fun _ h => not_congr h)]
  refine ⟨G,hg,eq,?_⟩
  rw [Clean,← hs,← ht]
  constructor
  · rintro z (⟨_,h⟩|h)
    · exact h
    exact (show z ∈ Blowup.phase E ∪ Blowup.phase Eᶜ by rw [phases_cover he]; trivial).resolve_right h
  exact fun _ hz => Classical.byContradiction fun hn => hz (Or.inr hn)

theorem on_edge (hq : q ∈ edge E) : q ∈ Blowup.phase E ∩ Blowup.phase Eᶜ := by
  have h (A : Set X) (ha : ∀ t > 0, 0 < vol (A ∩ ball q t)) : q ∈ Blowup.phase A := by
    apply (Measure.mem_support_iff_forall q).mpr
    intro S hs
    obtain ⟨t,ht,h⟩ := Metric.mem_nhds_iff.mp hs
    apply lt_of_lt_of_le _ (measure_mono h)
    rw [Measure.restrict_apply measurableSet_ball,inter_comm]
    exact ha t ht
  exact ⟨h _ (fun _ ht => (hq _ ht).1),h _ (fun _ ht => (hq _ ht).2)⟩

theorem edge_common (h : ∀ᵐ z ∂vol, z ∈ E ↔ z ∈ F) : edge E = edge F :=
  Subset.antisymm (fun _ => boundary_eq h) (fun _ => boundary_eq (h.mono fun _ hv => hv.symm))

end NonLocalLib.Application.F5.FlatScale
