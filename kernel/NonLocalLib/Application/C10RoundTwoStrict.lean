module

public import NonLocalLib.Application.C10
public import NonLocalLib.Kernel.LocalFatou
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.LocalFatou NonLocalLib.Kernel.Translation
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.C10

variable {n : ℕ} {s : ℝ}

-- claim: C10-t3-9@1
/-- Theorem 3.9, (3.11), p. 18, the Fatou passage from strict
approximation. Given the smooth estimate on the approximants and
convergence of their variations, prove the endpoint Lᵖ bound, with
p = n/(n-s). No a.e. convergence assumption is needed. The smooth
estimate, existence of approximants and interpolation remain separate. -/
theorem endpointOfStrict (hn : 2 ≤ n) (hs : s < 1)
    (f : Space n → ℝ) (hf : Integrable f) (u : ℕ → Space n → ℝ)
    (hu : ∀ i, Measurable (u i)) (h : L1On volume u f)
    (hv : Tendsto (fun i => sSup (tests s (u i))) atTop (𝓝 (sSup (tests s f))))
    (C : ℝ)
    (hb : ∀ i, eLpNorm (u i) (ENNReal.ofReal (n / ((n:ℝ) - s))) volume ≤
      ENNReal.ofReal (C * sSup (tests s (u i)))) :
    eLpNorm f (ENNReal.ofReal (n / ((n:ℝ) - s))) volume ≤
      ENNReal.ofReal (C * sSup (tests s f)) := by
  let p := (n:ℝ) / (n - s)
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have hp0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have he (g : Space n → ℝ) (hg : AEStronglyMeasurable g volume) :
      (eLpNorm g (ENNReal.ofReal p) volume) ^ p = ∫⁻ x, ‖g x‖ₑ ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg,
      ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne']
  have hpow : (eLpNorm f (ENNReal.ofReal p) volume) ^ p ≤
      ENNReal.ofReal (C * sSup (tests s f)) ^ p := by
    rw [he _ hf.aestronglyMeasurable]
    apply le_trans (b:= liminf (fun i => ∫⁻ x, ‖u i x‖ₑ ^ p) atTop)
    · apply lower (F:=fun i x => ‖u i x‖ₑ ^ p)
        (fun i => (hu i).eNorm.pow_const p)
      intro φ hφ
      obtain ⟨ψ,hψ,ha⟩ := h.extract hφ
      exact ⟨ψ,hψ,ha.mono fun x hx =>
        (ENNReal.continuous_rpow_const.tendsto _).comp hx.eNorm⟩
    · have ht : Tendsto (fun i => ENNReal.ofReal (C * sSup (tests s (u i))) ^ p)
          atTop (𝓝 (ENNReal.ofReal (C * sSup (tests s f)) ^ p)) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp
          (ENNReal.tendsto_ofReal (hv.const_mul C))
      apply le_trans _ ht.liminf_eq.le
      refine liminf_le_liminf ?_
      filter_upwards with i
      rw [← he (u i) (hu i).aestronglyMeasurable]
      exact ENNReal.rpow_le_rpow (hb i) hp.le
  simpa only [ENNReal.rpow_rpow_inv hp.ne'] using
    ENNReal.rpow_le_rpow hpow (inv_nonneg.mpr hp.le)

#print axioms endpointOfStrict

open scoped ContDiff

-- claim: C10-t3-22@1
/-- Theorem 3.22, p. 25. Averaging translates (in particular against
a mollifier measure) preserves the weak fractional gradient identity.
This uses the actual nonlocal divergence, compact smooth tests and
explicit Fubini hypotheses. Deriving those hypotheses from Lᵖ bounds,
smoothness and convergence of the averages are separate steps. -/
theorem weakAverage (s : ℝ) (f : Space n → ℝ) (g : Space n → Space n)
    (hweak : ∀ φ : Space n → Space n, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f x * div s φ x) = -(∫ x, ⟪φ x, g x⟫))
    (ν : Measure (Space n)) [SFinite ν]
    (φ : Space n → Space n) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : Integrable (Function.uncurry (fun x z => f (x-z) * div s φ x))
      (volume.prod ν))
    (hg : Integrable (Function.uncurry (fun x z => ⟪φ x, g (x-z)⟫)) (volume.prod ν))
    (hi : ∀ᵐ x, Integrable (fun z => g (x-z)) ν) :
    (∫ x, (∫ z, f (x-z) ∂ν) * div s φ x) =
      -(∫ x, ⟪φ x, ∫ z, g (x-z) ∂ν⟫) := by
  have right : (∫ x, ⟪φ x, ∫ z, g (x-z) ∂ν⟫) =
      ∫ x, ∫ z, ⟪φ x, g (x-z)⟫ ∂ν := by
    apply integral_congr_ae
    filter_upwards [hi] with x hx
    exact (integral_inner hx (φ x)).symm
  simp_rw [← integral_mul_const]
  rw [right,integral_integral_swap hf,integral_integral_swap hg,← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  have ht : div s (fun y => φ (y + z)) = fun x => div s φ (x + z) := by
    funext x
    simp [div,divergence,trace,add_right_comm x z]
  have hw := hweak (fun y => φ (y+z))
    (hφ.comp (contDiff_id.add contDiff_const)) (hc.comp_homeomorph (Homeomorph.addRight z))
  rw [ht] at hw
  rw [← integral_add_right_eq_self (fun x => f (x-z) * div s φ x) z,
    ← integral_add_right_eq_self (fun x => ⟪φ x, g (x-z)⟫) z]
  simpa only [add_sub_cancel_right] using hw

#print axioms weakAverage

end NonLocalLib.Application.C10
