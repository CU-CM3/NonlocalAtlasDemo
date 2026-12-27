module

public import NonLocalLib.Application.E2HarnackDistant
public import NonLocalLib.Application.E2HarnackNear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E2 · Integration of the exterior comparison
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E2.Harnack
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}
omit [Nontrivial E] in
theorem distant (hp : 1 < p) (ht : 0 < t) (ht' : t ≤ R) (hh : 0 < h)
    (hg : Integrable (gain p (dim E+σ)) μ)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hv : Solution μ Ω p (dim E+σ) L K₀ 0 (fun x => h-u x))
    (hn : ∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x)
    (hT : t^σ * outside μ p σ (minus u) o R ≤ h^(p-1))
    (hC : negativeMoment μ p σ (fun x => h-u x) o t ≤ C*h^(p-1)) :
    t^σ * outside μ p σ u o t ≤ farCost μ p σ C * h^(p-1) := by
  have h₀ : 0 ≤ t^(-dim E) * localNeg μ p (fun x => h-u x) o t :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => rpow_nonneg (nonneg _) _)
  have h₁ := (le_add_of_nonneg_left h₀).trans hC
  have h₂ := (mul_le_mul_of_nonneg_left (minus_smaller hp ht ht' hg hu hn)
    (rpow_nonneg ht.le σ)).trans hT
  obtain ⟨hk,hb⟩ := shell_estimate ht hg o
  have hj := hk.const_mul (h^(p-1))
  have hs := side_integrable hp hv.neg.measurable hv.neg.tail o ht
  have hm := minus_remote hp hu o t ht
  have h₃ := integral_mono (hu.tail o t ht) (((hj.add hs).const_mul ((2:ℝ)^(p-1))).add hm)
    (far_split hp hh (dim E+σ) o · u)
  rw [Pi.add_def,integral_add ((hj.add hs).const_mul _) hm,integral_const_mul,Pi.add_def,
    integral_add hj hs,integral_const_mul] at h₃
  have h₄ : t^σ * (h^(p-1)*(∫ y in (ball o t)ᶜ, shell (dim E+σ) o y ∂μ)) ≤
      price μ p σ * h^(p-1) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
      (rpow_nonneg hh.le _)) (rpow_nonneg ht.le _)).trans_eq ?_
    rw [rpow_neg ht.le]; field_simp
  refine (mul_le_mul_of_nonneg_left h₃ (rpow_nonneg ht.le _)).trans ?_
  rw [mul_add,mul_left_comm (t^σ),mul_add,farCost,add_mul,one_mul,mul_assoc,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₄ h₁) (by positivity)) h₂

end NonLocalLib.Application.E2.Harnack
