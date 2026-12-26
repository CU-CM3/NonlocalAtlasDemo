module

public import NonLocalLib.Application.F5SlabLink
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, constants for the two-step propagation of height
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def factor (n : ℕ) : ℝ := 2*(9/20:ℝ)^n/(1/40:ℝ)^n

def improvement (n : ℕ) : ℝ := 1/(2*factor n^2)

theorem factor_lower (n : ℕ) : 1 ≤ factor n := by
  rw [factor,one_le_div (by positivity)]
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/40) (by norm_num : (1/40:ℝ) ≤ 9/20) n,
    pow_pos (by norm_num : (0:ℝ) < 9/20) n]

theorem improvement_range (n : ℕ) : improvement n ∈ Ioo (0:ℝ) 1 := by
  have h := factor_lower n
  have hp : 0 < factor n := by linarith
  rw [improvement]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by nlinarith)⟩

theorem chain_gain (n : ℕ) (hp : 0 < P)
    (hη : 4*(factor n^2+factor n)*η = P)
    (h₁ : d*P ≤ factor n * (a*P + 2*ε*η))
    (h₂ : ε*P ≤ factor n * (d*P + 2*ε*η)) :
    improvement n * ε ≤ a := by
  have hf := zero_lt_one.trans_le (factor_lower n)
  have hh := mul_le_mul_of_nonneg_left h₁ hf.le
  have he := congrArg (fun y => ε*y) hη
  rw [improvement,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hh,h₂,he]

theorem transfer_one [NeZero n] (m : Approx b (ball 0 1) E)
    (he : MeasurableSet E) (hrep : Representative (ball 0 1) E)
    (h₀ : (0:X) ∈ frontier E) (hu : ‖e‖ = 1) (hband : UnitBand E e ε)
    (hx : x ∈ frontier E) (hy : y ∈ frontier E)
    (hn : ‖x‖ ≤ 51/100) (hd : dist y x ≤ 27/100)
    (hratio : m.ratioArea x (9/20) ≤ flatCost e + η) :
    planeHeight e ε y * flatCost e ≤ factor n * (planeHeight e ε x * flatCost e + 2*ε*η) :=
  m.transfer he hrep hu (by norm_num) (by norm_num : (0:ℝ) < 1/40)
    (by linarith) (small_overlap hn) hx hy (hband.nn h₀)
    (fun _ hz => hband _ (small_overlap hn hz)) hratio

#print axioms transfer_one

end NonLocalLib.Application.F5.ClassicalArea
