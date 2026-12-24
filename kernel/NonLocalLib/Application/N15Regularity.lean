module

public import NonLocalLib.Application.N15Angular
public import NonLocalLib.Application.N15EnergyError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace NonLocalLib.Application.N15.Fractional
open NonLocalLib.Application.N15.Shell

variable {n : ℕ} {s ε C R : ℝ} {Ω : Set (Space n)} {u v f : Space n → ℝ}
    {W : Set (Space n → ℝ)} {δ : Space n → ℝ} {g : Space n → ℝ → ℝ}

abbrev localPairs (Ω : Set (Space n)) :=
  (volume.restrict Ω).prod (volume.restrict Ω)

def L2cost (u : Space n → ℝ) := ∫ x, |u x|^2
def gradCost (D : Space n → Space n) := ∫ x, ‖D x‖^2
def weightedDensity (δ : Space n → ℝ) (D : Space n → Space n)
    (t α : ℝ) (z : Space n × Space n) :=
  min (δ z.1) (δ z.2) ^ (2*α) * ‖D z.1 - D z.2‖^2 / denominator t z

-- claim: N15-result-2@2
/-- The Gagliardo double integral is a nonnegative integral initially.
The split radii yield a finite seminorm without assuming its existence. -/
theorem low (hs : s ∈ Ioo (0:ℝ) (1/2)) (he : 0 < ε) (small : ε ≤ 1/4)
    (h : Polar (volume.restrict Ω) (localPairs Ω) δ (density (s+1/2-ε) u u)
      (profile δ (s+1/2-ε) 0 g) ε C R)
    (hG : Holder g δ C (-1) (2*s+1) 0 (2*s) (volume.restrict Ω)) :
    s+1/2-ε ∈ Ioo (0:ℝ) 1 ∧
    Integrable (density (s+1/2-ε) u u) (localPairs Ω) ∧
      √(∫ z, density (s+1/2-ε) u u z ∂localPairs Ω) ≤ 2*√(C*R)/ε := by
  refine ⟨⟨by linarith only [hs.1,small],by linarith only [hs.2,he]⟩,?_⟩
  have z := gain h he he (by linarith : ε ≤ 2*ε) (by linarith : ε ≤ 1-2*ε) hG
    (by unfold exponent; ring) (by ring) (by unfold exponent; ring) (by ring)
  rwa [← sq ε,Real.sqrt_sq he.le] at z

#print axioms low

lemma sqrt_sum (x y : ℝ) : √(x+y) ≤ √x + √y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have p (a : ℝ) : a ≤ (√a)^2 := by
    rcases le_total a 0 with h|h
    · exact h.trans (sq_nonneg _)
    · exact (sq_sqrt h).symm.le
  nlinarith only [p x,p y,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

-- claim: N15-result-3@2
/-- Use the gradient D of the zero extension. Both interior pairs and
pairs crossing the boundary enter the global polar bound. The first
order term B is kept separate from the weighted seminorm. -/
theorem global_weighted {D : Space n → Space n} {B : ℝ}
    (hs : s ∈ Ioo (1/2:ℝ) 1) (he : 0 < ε) (small : ε ≤ 1/5)
    (h : Polar (volume.restrict Ω) (pairs n) δ (weightedDensity δ D (s-2*ε) (1/2-ε))
      (profile δ (s-2*ε) (1/2-ε) g) ε C R)
    (hG : Holder g δ C (-2) (2*s) (2*s-2) 0 (volume.restrict Ω))
    (hb : 0 ≤ B) (first : L2cost u + gradCost D ≤ B^2) :
    s-2*ε ∈ Ioo (0:ℝ) 1 ∧
    Integrable (weightedDensity δ D (s-2*ε) (1/2-ε)) (pairs n) ∧
    √(L2cost u + gradCost D + ∫ z, weightedDensity δ D (s-2*ε) (1/2-ε) z ∂pairs n)
      ≤ (B+2*√(C*R))/ε := by
  have c := h.weight
  have r := h.cost
  obtain ⟨i,b⟩ := gain h he he (by linarith : ε ≤ 4*ε)
    (by linarith only [hs.1,small] : ε ≤ 2*s-4*ε) hG (by unfold exponent; ring)
    (by ring) (by unfold exponent; ring) (by ring)
  refine ⟨⟨by linarith only [hs.1,small],by linarith only [hs.2,he]⟩,i,?_⟩
  rw [← sq ε,Real.sqrt_sq he.le] at b
  rw [add_div]
  apply (sqrt_sum _ _).trans
  exact add_le_add (((sqrt_le_sqrt first).trans_eq (sqrt_sq hb)).trans
    (le_div_self hb he (by linarith))) b

#print axioms global_weighted

end NonLocalLib.Application.N15.Fractional
