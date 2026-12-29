module
public import NonLocalLib.Application.P19Residual
public import NonLocalLib.Kernel.CarrierNull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · A single Borel null set carrying all singular variation from the specified directions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}

open NonLocalLib.Kernel.SliceLimit (jumps)

def ActualSections (U : Set (Body d)) (w : Body d → Body d) (e : Body d) (J : Set (Body d)) :=
  ∀ᵐ z : Screen e ∂volume, chord J e z =
    jumps (chord U e z) ((fun x => ⟪w x,e⟫) ∘ point e z)

theorem BasisData.carriers (hs : BasisData U w B) (ho : IsOpen U) (hi : IntegrableOn w U) :
    ∃ T : Fin d → Fin d → Set (Body d), ∀ i j,
      MeasurableSet (T i j) ∧ T i j ⊆ U ∧ volume (T i j) = 0 ∧
      (B i+B j ≠ 0 → ActualSections U w (unitRay (B i+B j)) (T i j)) := by
  have ht (i j) : ∃ J : Set (Body d), MeasurableSet J ∧ J ⊆ U ∧ volume J = 0 ∧
      (B i+B j ≠ 0 → ActualSections U w (unitRay (B i+B j)) J) := by
    by_cases hn : B i+B j = 0
    · exact ⟨∅,MeasurableSet.empty,empty_subset _,measure_empty,fun h => (h hn).elim⟩
    obtain ⟨F⟩ := (hs i j hn).fields hn
    obtain ⟨J,hm,hj,hv,he⟩ := F.carrier ho (normalized_norm hn) (Integrable.inner_const hi _)
    exact ⟨J,hm,hj,hv,fun _ => he⟩
  choose T hT using ht
  exact ⟨T,hT⟩

-- claim: P19-t6-8@1
/-- From the basis-sum SBV hypotheses alone, construct one Borel
volume-null set carrying all singular deformation. Each constituent has
exactly the essential jump sections in its own direction. This does not
assert that their union is rectifiable or has ambient half-ball traces. -/
theorem sectional_carrier (ho : IsOpen U) (hi : IntegrableOn w U) (hs : BasisData U w B) :
    ∃ J, MeasurableSet J ∧ J ⊆ U ∧ volume J = 0 ∧ Carries U w B J ∧
      Concentrated (bd_of_basis ho hi B hs) J ∧
      ∃ T : Fin d → Fin d → Set (Body d), J = ⋃ i, ⋃ j, T i j ∧
        ∀ i j, B i+B j ≠ 0 → ActualSections U w (unitRay (B i+B j)) (T i j) := by
  obtain ⟨T,hT⟩ := hs.carriers ho hi
  let J := ⋃ i, ⋃ j, T i j
  have hh : Carries U w B J := by
    intro i j hn
    filter_upwards [(hT i j).2.2.2 hn] with z hz
    rw [← hz]
    exact preimage_mono (show T i j ⊆ J from fun x hx => mem_iUnion.mpr
      ⟨i,mem_iUnion.mpr ⟨j,hx⟩⟩)
  exact ⟨J,MeasurableSet.iUnion (fun i => MeasurableSet.iUnion fun j => (hT i j).1),
    iUnion_subset fun i => iUnion_subset fun j => (hT i j).2.1,
    measure_iUnion_null (fun i => measure_iUnion_null fun j => (hT i j).2.2.1),
    hh,basis_concentration ho hi hs hh,T,rfl,fun i j => (hT i j).2.2.2⟩

#print axioms BasisData.carriers
#print axioms sectional_carrier

end NonLocalLib.Application.P19.BoundedDeformation
