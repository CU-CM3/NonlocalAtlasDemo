module

public import NonLocalLib.Application.F5LimitFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Displacements at fixed rescaled height in a moving slab
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}

def probe (L : H →ₗᵢ[ℝ] X) (e w : X) (a : ℝ) (y : H) (t : ℝ) :=
  L y + ((a*t - ⟪w,L y⟫)/⟪w,e⟫) • e

theorem probe_cont (e w : X) (a : ℝ) :
    Continuous (fun z : H × ℝ => probe L e w a z.1 z.2) := by
  unfold probe
  simp only [div_eq_mul_inv]
  fun_prop

theorem probe_inner (hp : 0 < ⟪w,e⟫) (a : ℝ) (y : H) (t : ℝ) :
    ⟪w,probe L e w a y t⟫ = a*t := by
  rw [probe,inner_add_right,real_inner_smul_right,div_mul_cancel₀ _ hp.ne']
  ring

theorem Frame.shorter (h : Frame e L) (w : X) (a : ℝ) (y : H) (t : ℝ) :
    ‖y‖ ≤ ‖probe L e w a y t‖ := by
  unfold probe
  generalize (a*t - ⟪w,L y⟫)/⟪w,e⟫ = b
  nlinarith [h.norm_sq y b,norm_nonneg (L y + b • e),sq_nonneg b]

theorem Frame.axial {v : ℕ → X} (h : Frame e L) (hv : Tendsto v atTop (𝓝 e)) :
    Tendsto (fun j => ⟪v j,e⟫) atTop (𝓝 1) := by
  simpa only [real_inner_self_eq_norm_sq,h.unit,one_pow] using
    (hv.inner (tendsto_const_nhds (x:=e)) (𝕜:=ℝ))

theorem Frame.probe_limit {v : ℕ → X} {b : ℕ → ℝ} (h : Frame e L)
    (hv : Tendsto v atTop (𝓝 e)) (hb : Tendsto b atTop (𝓝 0))
    (y : H) (t : ℝ) : Tendsto (fun j => probe L e (v j) (b j) y t) atTop (𝓝 (L y)) := by
  have hh : Tendsto (fun j => ⟪v j,L y⟫) atTop (𝓝 0) := by
    rw [← h.perp y]
    exact hv.inner tendsto_const_nhds
  have u := ((hb.mul_const t).sub hh).div (h.axial hv) one_ne_zero
  simpa only [probe,Pi.div_apply,zero_mul,sub_zero,zero_div,zero_smul,add_zero] using
    (tendsto_const_nhds (x:=L y)).add (u.smul (tendsto_const_nhds (x:=e)))

end NonLocalLib.Application.F5.Passage
