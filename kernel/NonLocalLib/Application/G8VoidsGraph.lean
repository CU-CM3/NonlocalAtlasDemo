module

public import NonLocalLib.Application.G8VoidsResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G8 · Isolating one label row of the untruncated or truncated graph energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {μ : Measure E} {T : E → E} {u : E → ℝ}
    {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞} {M ζ : ℝ≥0∞} {x : E}

def node (z : ℕ → E) (L : ι → E) (n : ℕ) : Fin n ⊕ ι → E :=
  Sum.elim (fun i => z i) L

def mismatch (u : E → ℝ) (a : ℝ) (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal ((u y-a)^2)

def bond (η : ℝ → ℝ) (r : ℝ) (w : E → ℝ≥0∞) (u : E → ℝ) (x y : E) :=
  w x * ENNReal.ofReal (η (dist y x/r)) * mismatch u (u x) y

def total (z : ℕ → E) (L : ι → E) (n : ℕ) (η : ℝ → ℝ)
    (r : ℝ) (w : E → ℝ≥0∞) (u : E → ℝ) :=
  ∑ i : Fin n ⊕ ι, ∑ j : Fin n ⊕ ι,
    bond η r w u (node z L n i) (node z L n j)

/-- Equation (13) after pulling ε⁻ᵈ out of the kernel. The extended
nonnegative weights include hard constraints (zero times infinity is zero). -/
def graph (z : ℕ → E) (L : ι → E) (n d : ℕ) (η : ℝ → ℝ)
    (r : ℝ) (w : E → ℝ≥0∞) (u : E → ℝ) :=
  total z L n η r w u / ((n:ℝ≥0∞)^2 * ENNReal.ofReal r ^ (d+2))

omit [MeasurableSpace E] [BorelSpace E] in
theorem label_row (hr : 0 < r) (hη : ∀ t ∈ Icc (0:ℝ) 1, 1 ≤ η t)
    (i : ι) (hw : w (L i) = ζ) (hu : u (L i) = g i) (n : ℕ) (z : ℕ → E) :
    ζ * (∑ j ∈ Finset.range n, (ball (L i) r).indicator
      (mismatch u (g i)) (z j)) ≤ total z L n η r w u := by
  unfold total
  apply le_trans _ (Finset.single_le_sum (f := fun a : Fin n ⊕ ι =>
    ∑ b : Fin n ⊕ ι, bond η r w u (node z L n a) (node z L n b))
    (fun _ _ => zero_le) (Finset.mem_univ (Sum.inr i)))
  rw [Fintype.sum_sum_type,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply le_trans _ le_self_add
  apply Finset.sum_le_sum
  intro j _
  change ζ * _ ≤ bond η r w u (L i) (z j)
  by_cases hj : z j ∈ ball (L i) r
  · rw [indicator_of_mem hj,bond,hw,hu]
    have hlt := (div_lt_one hr).mpr (mem_ball.mp hj)
    have he := hη (dist (z j) (L i)/r) ⟨by positivity,hlt.le⟩
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr he)) zero_le
  rw [indicator_of_notMem hj,mul_zero]
  exact zero_le

end NonLocalLib.Application.G8.Voids
