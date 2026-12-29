module
public import NonLocalLib.Kernel.ScalarLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero extensions and changes of the test function on null sets
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
  {μ : Measure (Body d)}
variable {φ : Body d → V}

omit [MeasurableSpace V] in
theorem test_zero (v : SliceField U V) (hU : IsOpen U) (hs : tsupport φ ⊆ U)
    (hv : ⇑v =ᵐ[volume.restrict U] φ) :
    zeroOutside v =ᵐ[volume] φ := by
  have h : ∀ᵐ x ∂volume, x ∈ U → v x = φ x :=
    (ae_restrict_iff' hU.measurableSet).mp hv
  filter_upwards [h] with x hx
  by_cases h' : x ∈ U
  · rw [zeroOutside,indicator_of_mem h',hx h']
  rw [zeroOutside,indicator_of_notMem h']
  exact (image_eq_zero_of_notMem_tsupport (fun ht => h' (hs ht))).symm

theorem chord_congr (P : Projection (Body d) V) [SFinite μ] (h : w =ᵐ[volume] φ) (U : Set (Body d)) (ε : ℝ) :
    chord P ε w =ᵐ[μ.prod (volume.restrict U)] chord P ε φ := by
  have he : ∀ᵐ y ∂μ.prod volume, w y.2 = φ y.2 :=
    Measure.quasiMeasurePreserving_snd.ae h
  apply ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self)
  filter_upwards [he,(step_preserves μ ε).quasiMeasurePreserving.ae he] with y hy hz
  change w (y.2+ε • y.1) = φ (y.2+ε • y.1) at hz
  rw [chord,chord,hz,hy]

theorem start_local [SFinite μ] {D : Set (Body d)}
    (hs : U ⊆ D) {F : Pair d → ℝ}
    (hz : ∀ᵐ y ∂μ.prod volume, y.2 ∉ U → F y = 0) :
    (∫ y, F y ∂μ.prod (volume.restrict D)) =
      ∫ y, F y ∂μ.prod (volume.restrict U) := by
  have hr (A : Set (Body d)) :
      μ.prod (volume.restrict A) = (μ.prod volume).restrict (univ ×ˢ A) := by
    simpa using (Measure.prod_restrict (μ := μ) (ν := volume) univ A)
  rw [hr,hr]
  have h (A : Set (Body d)) (hA : U ⊆ A) :
      ∀ᵐ y ∂μ.prod volume, y ∉ univ ×ˢ A → F y = 0 := by
    filter_upwards [hz] with y hy
    exact fun hn => hy fun hx => hn ⟨trivial,hA hx⟩
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (h D hs),
    setIntegral_eq_integral_of_ae_compl_eq_zero (h U Subset.rfl)]

#print axioms test_zero
#print axioms chord_congr
#print axioms start_local

end NonLocalLib.Kernel.BondPassage
