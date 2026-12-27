module

public import NonLocalLib.Application.C7InteriorUniform
public import NonLocalLib.Application.C9DirichletIncrement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Vector Fourier energy density and translation increments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C9 C9.Dirichlet E6Continue.Spectral

variable {n : ℕ} {s b : ℝ}
local notation "X" => C9.Space n


def density (U : VectorField n) (ξ : X) : ℝ :=
  ∑ j, ‖trans n (get j U) ξ‖^2

theorem density_nn (U : VectorField n) (ξ : X) : 0 ≤ density U ξ :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem density_meas (U : VectorField n) : Measurable (density U) :=
  Finset.measurable_fun_sum _ (fun j _ =>
    ((Lp.stronglyMeasurable (trans n (get j U))).measurable.norm.pow_const _))

theorem density_int (U : VectorField n) : Integrable (density U) ∧
    (∫ ξ, density U ξ) = ‖U‖^2 := by
  have hi (j : Fin n) : Integrable (fun ξ => ‖trans n (get j U) ξ‖^2) :=
    integrable_sq _
  unfold density
  refine ⟨integrable_finsetSum _ (fun j _ => hi j),?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j), vector_norm]
  exact Finset.sum_congr rfl fun j _ => ((sq_real _).symm.trans (trans_sq (get j U)))

theorem component_tr (j : Fin n) (h : X) (U : VectorField n) :
    embed n (get j (tr h U)) = shift h (embed n (get j U)) := by
  apply Lp.ext
  have H := (measurePreserving_add_right volume h).quasiMeasurePreserving
  filter_upwards [embed_ae (get j (tr h U)),get_ae j (tr h U),tr_ae h U,
    shift_ae h (embed n (get j U)), H.ae (embed_ae (get j U)),H.ae (get_ae j U)]
      with x ha hb hc hd he hf
  rw [ha,hb,hc,hd,he,hf]

theorem component_diff (j : Fin n) (h : X) (U : VectorField n) :
    ∀ᵐ ξ : X, trans n (get j (diff h U)) ξ =
      (twist h ξ-1)*trans n (get j U) ξ := by
  let W := embed n (get j U)
  have he : trans n (get j (diff h U)) = wave n (shift h W) - wave n W := by
    simp only [C9.Dirichlet.trans,ContinuousLinearMap.comp_apply,diff_apply,map_sub,component_tr,W]
  filter_upwards [shift_wave h W,Lp.coeFn_sub (wave n (shift h W)) (wave n W)] with ξ hs ht
  rw [he,ht,Pi.sub_apply,hs,sub_one_mul]
  rfl

theorem density_diff (h : X) (U : VectorField n) :
    ∀ᵐ ξ : X, density (diff h U) ξ = phase h ξ * density U ξ := by
  filter_upwards [ae_all_iff.mpr (fun j => component_diff j h U)] with ξ he
  rw [density,density,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [he j,norm_mul,mul_pow]
  rfl

end NonLocalLib.Application.C7.Interior
