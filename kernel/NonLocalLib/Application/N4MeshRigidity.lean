module

public import NonLocalLib.Application.N4MeshTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rigidity of integrable first differences at and above order one
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6MildTests E6Conservation E12Energy E5Tests Module
open F1.Endpoint F1.Endpoint.Region

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s p t a L A B h C R ε : ℝ}
    {u v f g : E → ℝ} {Ω K : Set E} {x y z : E}


theorem scale_factor (d : ℕ) (hs : 1/2 ≤ s) :
    (2:ℝ)^(-((d:ℝ)+2*s)) * (2*(2:ℝ)^d) ≤ 1 := by
  have h : (2:ℝ)*(2:ℝ)^d = (2:ℝ)^(1+(d:ℝ)) := by
    rw [Real.rpow_add (by norm_num),Real.rpow_one,Real.rpow_natCast]
  rw [h,← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

theorem rigidity (hc : Convex ℝ K) (hs : 1/2 ≤ s)
    (hi : ∀ t : ℝ, 0 ≤ t → Integrable (tilt K v (exponent E (2*s)) t) (μ.prod μ)) :
    ∀ᵐ q ∂μ.prod μ, q.1 ∈ K → q.2 ∈ K → v q.1 = v q.2 := by
  let G := tilt K v (exponent E (2*s)) 1
  let H := tilt K v (exponent E (2*s)) (1/2)
  have hg : Integrable G (μ.prod μ) := hi 1 zero_le_one
  have hh : Integrable H (μ.prod μ) := hi _ (by norm_num)
  have hp : ∀ q, 0 ≤ G q := tilt_nn _ _ _ zero_le_one
  have hb := halve hg hh hp (by positivity : 0 ≤ (2:ℝ)^(-exponent E (2*s)))
    (tilt_split hc v _)
  have hle : (∫ q, H q ∂μ.prod μ) ≤ ∫ q, G q ∂μ.prod μ :=
    hb.trans (mul_le_of_le_one_left (integral_nonneg hp) (scale_factor _ hs))
  have h : ∀ q, G q ≤ H q := tilt_le _ _ _
  have hn : ∀ q, 0 ≤ H q-G q := fun q => sub_nonneg.mpr (h q)
  have he : (fun q => H q-G q) =ᵐ[μ.prod μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hn) (hh.sub hg)).mp
    refine le_antisymm ?_ (integral_nonneg hn)
    rwa [integral_sub hh hg,sub_nonpos]
  filter_upwards [he] with q hq
  intro hx hy
  by_contra hv
  exact (sub_pos.mpr (tilt_strict hx hy (exponent E (2*s)) hv)).ne' hq

end NonLocalLib.Application.N4.Conforming
