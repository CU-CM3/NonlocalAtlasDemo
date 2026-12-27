module

public import NonLocalLib.Application.F1EndpointConstant
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Euclidean unit cube with its ordinary Lebesgue measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
open Module WithLp Region

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def cube (d : ℕ) : Set (Space d) :=
  WithLp.ofLp ⁻¹' Icc (0:Fin d → ℝ) 1

theorem cube_volume (d : ℕ) : (volume : Measure (Space d)) (cube d) = 1 := by
  rw [cube,(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet,Real.volume_Icc_pi]
  simp

theorem cube_convex (d : ℕ) : Convex ℝ (cube d) := by
  intro x hx y hy a b ha hb hab
  change (a • x+b • y).ofLp ∈ Icc (0:Fin d → ℝ) 1
  rw [ofLp_add,ofLp_smul,ofLp_smul]
  exact convex_Icc (0:Fin d → ℝ) 1 hx hy ha hb hab

theorem cube_diameter {x y : Space d} (hx : x ∈ cube d) (hy : y ∈ cube d) :
    ‖x-y‖ ≤ (d:ℝ)+1 := by
  have a (i : Fin d) : ‖(x-y).ofLp i‖ ^ 2 ≤ (1:ℝ) := by
    rw [ofLp_sub,Pi.sub_apply,Real.norm_eq_abs,sq_abs]
    have p : 0 ≤ x.ofLp i := hx.1 i
    have q : x.ofLp i ≤ 1 := hx.2 i
    have u : 0 ≤ y.ofLp i := hy.1 i
    have v : y.ofLp i ≤ 1 := hy.2 i
    nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => a i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

def unit (d : ℕ) : Region (Space d) where
  ν := volume
  haar := inferInstance
  Q := cube d
  convex := cube_convex d
  meas := measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin d)).measurable
  unit := cube_volume d
  diameter := (d:ℝ)+1
  one := le_add_of_nonneg_left (Nat.cast_nonneg _)
  width := fun _ hx _ hy => cube_diameter hx hy

end NonLocalLib.Application.F1.Endpoint
