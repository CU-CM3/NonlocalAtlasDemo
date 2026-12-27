module

public import NonLocalLib.Application.C9DirichletReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Assembling the gradient field from its L² components
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n


def axis (j : Fin n) : ℝ →L[ℝ] X :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j 1)

def put (j : Fin n) : Field n →L[ℝ] VectorField n := (axis j).compLpL 2 volume

def get (j : Fin n) : VectorField n →L[ℝ] Field n :=
  (EuclideanSpace.proj j (𝕜 := ℝ)).compLpL 2 volume

theorem get_ae (j : Fin n) (V : VectorField n) :
    ∀ᵐ x ∂volume, get j V x = V x j :=
  (EuclideanSpace.proj j (𝕜 := ℝ)).coeFn_compLpL V

theorem get_put (i j : Fin n) (u : Field n) :
    get i (put j u) = if i = j then u else 0 := by
  apply Lp.ext
  have h : ∀ᵐ x ∂volume, put j u x = axis j (u x) :=
    (axis j).coeFn_compLpL u
  filter_upwards [get_ae i (put j u),h] with x hx he
  rw [hx,he]
  by_cases hij : i = j
  · subst i
    simp [axis]
  simp [axis,EuclideanSpace.single,hij]

def bundle (T : Fin n → Field n →L[ℝ] Field n) : Field n →L[ℝ] VectorField n :=
  ∑ j, put j ∘L T j

theorem bundle_get (T : Fin n → Field n →L[ℝ] Field n) (i : Fin n) (u : Field n) :
    get i (bundle T u) = T i u := by
  have he : bundle T u = ∑ j, put j (T j u) := by simp [bundle]
  rw [he,map_sum]
  simp [get_put]

theorem vector_norm (V : VectorField n) : ‖V‖^2 = ∑ j, ‖get j V‖^2 := by
  have hi (j : Fin n) : Integrable (fun x => ‖get j V x‖^2) :=
    (Lp.memLp (get j V)).integrable_norm_pow (by norm_num)
  simp_rw [sq_real]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun j => get_ae j V)] with x hx
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ => by rw [hx j]

end NonLocalLib.Application.C9.Dirichlet
