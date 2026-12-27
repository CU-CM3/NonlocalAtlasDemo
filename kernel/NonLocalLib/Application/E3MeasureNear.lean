module

public import NonLocalLib.Application.E3MeasureCauchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · From geometric radii to every radius and each logarithmic interval
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

variable {θ α T₀ M₀ : ℝ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit E1.Osc

open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {g : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


variable {e bgt mns : ℝ → ℝ} {g₀ : ℕ → ℝ}
def ComparableAt (l R K : ℝ) (e : ℝ → ℝ) :=
  ∀ r t, 0 < r → r ≤ R → l*r ≤ t → t ≤ r → e t ≤ K*e r

def integrand (e : ℝ → ℝ) (r : ℝ) := e r/r

theorem Iteration.vanish (h : Iteration l R e bgt) (hn : ComparableAt l R K e) :
    Tendsto e (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := h.values.const_mul K
  rw [mul_zero] at hh
  obtain ⟨n,hn'⟩ := eventually_atTop.mp (hh.eventually_lt_const hε)
  filter_upwards [near_zero (h.pos n)] with t ht
  obtain ⟨i,hi,_,hb,_⟩ := scale_selection h.ratio h.small zero_lt_one (h.pos n) ht.1 ht.2
  rw [show l^i*rad l R n = rad l R (i+n) by unfold rad;rw [pow_add,mul_assoc]] at hi hb
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (h.nonneg _ ht.1)]
  exact (hn _ t (h.pos _) (h.le _) ((le_inv_mul_iff₀ h.ratio).mp hb) hi).trans_lt
    (hn' _ (Nat.le_add_left n i))

theorem Iteration.one (h : Iteration l R e bgt) (hK : 0 < K)
    (hn : ComparableAt l R K e) (hm : Measurable e) (hr : 0 < r) (hr' : r ≤ R) :
    IntegrableOn (integrand e) (Ioc (l*r) r) volume ∧
      (∫ t in Ioc (l*r) r, ‖integrand e t‖) ≤ K/l * e r := by
  have hlr := mul_pos h.ratio hr
  have ht := mul_le_of_le_one_left hr.le h.small.le
  have hh : ∀ t ∈ Ioc (l*r) r, ‖integrand e t‖ ≤ K*e r/(l*r) := by
    intro t h₀
    have ht₀ := hlr.trans h₀.1
    rw [Real.norm_eq_abs,integrand,abs_of_nonneg (div_nonneg (h.nonneg _ ht₀) ht₀.le)]
    exact (div_le_div_of_nonneg_right (hn r t hr hr' h₀.1.le h₀.2) ht₀.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hK.le (h.nonneg _ hr)) hlr h₀.1.le)
  have hc : Integrable (fun _ => K*e r/(l*r)) (volume.restrict (Ioc (l*r) r)) :=
    integrable_const _
  have hi := hc.mono' (show Measurable (integrand e) from hm.div measurable_id).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono hh)
  refine ⟨hi,(setIntegral_mono_on hi.norm hc measurableSet_Ioc hh).trans ?_⟩
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioc,max_eq_left (sub_nonneg.mpr ht)]
  exact (mul_le_mul_of_nonneg_right (sub_le_self r hlr.le)
    (div_nonneg (mul_nonneg hK.le (h.nonneg _ hr)) hlr.le)).trans_eq (by
    have hl := h.ratio;field_simp)

end NonLocalLib.Application.E3.MeasureData
