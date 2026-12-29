module
public import NonLocalLib.Kernel.ElasticMoment
public import NonLocalLib.Kernel.VolumeSquares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interchanging a nonnegative angular integral with a measurable material field
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}

variable {X : Type*} [MeasurableSpace X] {D : Set (Body d)} {μ : Measure (Body d)}

theorem bulk_swap [SFinite μ] {F : Body d → X} (hF : AEMeasurable F (volume.restrict D))
    (q : Body d) {G : Body d × X → ℝ} (hG : Measurable G) :
    (∫⁻ ξ, bulkMass D (fun x => G (direction q ξ,F x)) ∂μ) =
      ∫⁻ x in D, ∫⁻ ξ, ENNReal.ofReal (G (direction q ξ,F x)^2) ∂μ ∂volume := by
  have hh : AEMeasurable (fun p : Body d × Body d =>
      ENNReal.ofReal (G (direction q p.1,F p.2)^2)) (μ.prod (volume.restrict D)) :=
    (hG.comp_aemeasurable (((direction_meas q).comp measurable_fst).aemeasurable.prodMk
      (hF.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))).pow_const 2
      |>.ennreal_ofReal
  exact lintegral_lintegral_swap hh

def strainMass {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (Body d))
    (D : Set (Body d)) (L : Body d → Body d →L[ℝ] Body d) :=
  ∫⁻ x in D, ENNReal.ofReal (elasticShape B (L x))

theorem bulk_strain [NeZero d] {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (Body d))
    {L : Body d → Body d →L[ℝ] Body d} (hi : IntegrableOn L D) (hj : Measurable W)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, 0 ≤ W r) (hW : ∀ r ∈ Ico (0:ℝ) 1, W r ≤ K)
    (hr : 0 < radialMass d W) (hC : 0 ≤ C) (hq : ‖q‖ = 1) :
    (∫⁻ ξ, bulkMass D (fun x => ⟪L x (direction q ξ),direction q ξ⟫) ∂bondMeasure d C W) =
      ENNReal.ofReal (C * (omega d * radialMass d W) / (d+2:ℝ)) * strainMass B D L := by
  let := weight_finite d hC ((hp 0 ⟨le_rfl,zero_lt_one⟩).trans (hW _ ⟨le_rfl,zero_lt_one⟩)) hW
  borelize (Body d →L[ℝ] Body d)
  have hg : Continuous (fun p : Body d × (Body d →L[ℝ] Body d) => ⟪p.2 p.1,p.1⟫) := by fun_prop
  refine (bulk_swap (F:=L) (D:=D) hi.aemeasurable q hg.measurable).trans ?_
  rw [strainMass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => angular_strain B (L x) hj hp hW hr hC hq

#print axioms bulk_swap
#print axioms bulk_strain

end NonLocalLib.Kernel.Slicing
