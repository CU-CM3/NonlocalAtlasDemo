module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Balancing source and homogeneous oscillation terms at all small scales
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Balance
open Real

def θ (N α p γ : ℝ) := (N+α*p)/(N+α*p+γ)
def β (N α p γ : ℝ) := α*γ/(N+α*p+γ)

variable {N α p γ r : ℝ}

theorem chooseRadius (hN : 0 < N) (ha : 0 < α) (hp : 0 < p) (hg : 0 < γ)
    (hr : 0 < r) (h1 : r ≤ 1) :
    r ≤ r^θ N α p γ ∧ r^θ N α p γ ≤ 1 ∧
    (r^θ N α p γ / r)^N * (r^θ N α p γ)^γ = r^(β N α p γ * p) ∧
    (r/r^θ N α p γ)^(α*p) = r^(β N α p γ * p) := by
  let t := θ N α p γ
  have hden : 0 < N + α*p + γ := by positivity
  have ht : 0 < t := by unfold t θ; positivity
  have ht' : t ≤ 1 := (div_le_one hden).mpr (le_add_of_nonneg_right hg.le)
  have hleft : r^t / r = r^(t-1) := by rw [rpow_sub hr,rpow_one]
  have hright : r / r^t = r^(1-t) := by rw [rpow_sub hr,rpow_one]
  refine ⟨self_le_rpow_of_le_one hr.le h1 ht',rpow_le_one hr.le h1 ht.le,?_,?_⟩
  · rw [hleft,← rpow_mul hr.le,← rpow_mul hr.le,← rpow_add hr]
    congr 1
    unfold t θ β
    field_simp
    ring
  · rw [hright,← rpow_mul hr.le]
    congr 1
    unfold t θ β
    field_simp
    ring

theorem decay {R A B F : ℝ} (hN : 0 < N) (ha : 0 < α) (hp : 0 < p)
    (hg : 0 < γ) (hr : 0 < r) (hr' : r ≤ R) (h1 : R ≤ 1)
    (bound : ∀ s, r ≤ s → s ≤ R^θ N α p γ →
      F ≤ A * ((s / r)^N * s^γ) + B * (r/s)^(α*p)) :
    F ≤ (A+B) * r^(β N α p γ * p) := by
  obtain ⟨h,_,e,e'⟩ := chooseRadius hN ha hp hg hr (hr'.trans h1)
  have hd : 0 ≤ θ N α p γ := by unfold θ; positivity
  have b := bound _ h (rpow_le_rpow hr.le hr' hd)
  rwa [e,e',← add_mul] at b

end NonLocalLib.Kernel.Balance
