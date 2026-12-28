module

public import NonLocalLib.Application.I6FifthInterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dominated L² approximation by fields that eventually agree in the interior
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem eventually_read {f : Plane d → G} (hf : Continuous f)
    {g : ℕ → Plane d → G} (hg : ∀ n, Continuous (g n))
    (he : ∀ x ∈ interior (body T), ∀ᶠ n in atTop, g n x = f x)
    {b : Plane d → ℝ} (hb : Continuous b) (bound : ∀ n, ∀ x ∈ body T, ‖g n x‖ ≤ b x) :
    Tendsto (fun n => readField T (hg n)) atTop (𝓝 (readField T hf)) := by
  let k (n : ℕ) (x : Plane d) := ‖g n x - f x‖^2
  have hm (n : ℕ) : AEStronglyMeasurable (k n) (baseVol T) :=
    (((hg n).sub hf).norm.pow 2).aestronglyMeasurable
  have h₀ : Integrable (fun x => (b x + ‖f x‖)^2) (baseVol T) :=
    ((hb.add hf.norm).pow 2).continuousOn.integrableOn_compact (compact_body T)
  have hi : ∀ᵐ x ∂baseVol T, x ∈ interior (body T) := by
    rw [baseVol_open]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have h₁ (n : ℕ) : ∀ᵐ x ∂baseVol T, ‖k n x‖ ≤ (b x + ‖f x‖)^2 := by
    filter_upwards [hi] with x hx
    unfold k
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (bound n x (interior_subset hx)) le_rfl)) 2
  have h₂ : ∀ᵐ x ∂baseVol T, Tendsto (fun n => k n x) atTop (𝓝 0) := by
    filter_upwards [hi] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [he x hx] with n hn
    simp [k,hn]
  have hz := tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ)) _ hm h₀ h₁ h₂
  rw [integral_zero] at hz
  have hr (n : ℕ) : ‖readField T (hg n)-readField T hf‖^2 = ∫ x, k n x ∂baseVol T := by
    rw [norm_sq_int]
    apply integral_congr_ae
    filter_upwards [read_ae T (hg n),read_ae T hf,Lp.coeFn_sub (readField T (hg n))
      (readField T hf)] with x hn h hs
    rw [hs,Pi.sub_apply,hn,h]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← hr] at hz
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using hz.sqrt

#print axioms eventually_read

end NonLocalLib.Application.I6.Graded.Fifth
