module

public import NonLocalLib.Application.E1OscThicker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Formula (3.5) including the critical case sp = N
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

variable {θ α T₀ M₀ : ℝ}

/-- b = 1/q, so 1−b = 1/q'. At the critical order m is a finite
real with 1/m < 1/q'. -/
def Gamma (N σ p b γ : ℝ) : Prop :=
  if σ = N then
    ∃ m : ℝ, 0 < m ∧ 1/m < 1-b ∧ γ = N*(p/(p-1))*(1-b-1/m)
  else γ = σ*(p/(p-1)) + N*(p/(p-1)*(1-b) - 1/(p-1) - 1)

def beta (N p α γ : ℝ) := γ/(N+α*p+γ)*α

theorem gamma_range (hp : 1 < p) (hn : 0 < N) (hg : N*b < σ)
    (hγ : Gamma N σ p b γ) :
    0 < γ ∧ γ ≤ p/(p-1)*(σ-N*b) := by
  have hp' := zero_lt_one.trans hp
  have h := div_pos hp' (sub_pos.mpr hp)
  unfold Gamma at hγ
  split at hγ
  next he =>
    obtain ⟨m,hm,hm',rfl⟩ := hγ
    refine ⟨mul_pos (mul_pos hn h) (sub_pos.mpr hm'),?_⟩
    rw [he]
    refine le_trans (mul_le_mul_of_nonneg_left
      (sub_le_self (1-b) (by positivity : 0 ≤ 1/m)) (mul_pos hn h).le) ?_
    exact le_of_eq (by ring)
  next _ =>
    have e : γ = p/(p-1)*(σ-N*b) := by
      rw [hγ]
      have := sub_pos.mpr hp
      field_simp
      ring
    exact ⟨e.symm ▸ mul_pos h (sub_pos.mpr hg),e.le⟩

theorem beta_range (hp : 1 < p) (hn : 0 < N) (hg : N*b < σ)
    (ha : 0 < α) (hγ : Gamma N σ p b γ) :
    0 < beta N p α γ ∧ beta N p α γ ≤ α ∧ beta N p α γ * (p-1) ≤ σ-N*b := by
  obtain ⟨h,h'⟩ := gamma_range hp hn hg hγ
  have hp' := zero_lt_one.trans hp
  have hD : 0 < N+α*p+γ := by positivity
  have h₁ : γ ≤ N+α*p+γ := by linarith [mul_pos ha hp']
  have h₂ : α*p ≤ N+α*p+γ := by linarith
  unfold beta
  refine ⟨by positivity,mul_le_of_le_one_left ha.le ((div_le_one hD).mpr h₁),?_⟩
  have h₃ : γ*(p-1) ≤ p*(σ-N*b) := (le_div_iff₀ (sub_pos.mpr hp)).mp
    (by rwa [← div_mul_eq_mul_div])
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hD]
  nlinarith only [mul_le_mul_of_nonneg_left h₃ ha.le,
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hg.le)]

end NonLocalLib.Application.E1.Osc
