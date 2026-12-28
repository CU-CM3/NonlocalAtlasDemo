module

public import NonLocalLib.Application.H4FifthSummed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Absolute summation commutes with the Caputo derivative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real
namespace Modes
variable {μ : ℕ → ℝ} {a b : ℕ → ℝ}

-- claim: H4-t3-6@1
/-- The termwise fractional equation for the infinite eigenfunction
series in (3.27). Both initial absolute sums are pointwise assumptions.
The absolute convergence of the derivative integral is proved. -/
theorem fractional_series (H : Stable P U β) (hμ : ∀ n, 0 ≤ μ n)
    (ha : Summable (fun n => |a n|)) (hb : Summable (fun n => |-μ n * a n|)) :
    let c := fun n t => relax P U (μ n) t * a n
    let u := fun t => ∑' n, c n t
    Continuous u ∧ u 0 = (∑' n, a n) ∧
      ∃ d : ℝ → ℝ, (∃ M : ℝ, 0 ≤ M ∧ ∀ t > 0, |d t| ≤ M*t^(β-1)) ∧
        ∀ t > 0, HasDerivAt u (d t) t ∧
          IntervalIntegrable (fun r => kernel β r • d (t-r)) volume 0 t ∧
          Summable (fun n => |-μ n * c n t|) ∧
          conv (kernel β) d t = ∑' n, -μ n * c n t := by
  let x := seq a ha
  let y := seq (fun n => -μ n * a n) hb
  let u := mix P U (orbit (heatFlow μ hμ) x)
  let v := mix P U (orbit (heatFlow μ hμ) y)
  let d := slope P U β (orbit (heatFlow μ hμ) y)
  have hg : graph (heatFlow μ hμ) x y := (generator hμ x y).mpr fun _ => rfl
  have h := H.fractional (action hμ) hg
  have hs (s : ℝ) : ∑' n, relax P U (μ n) s * a n = total (u s) := (summed H hμ x s).tsum_eq
  have hi : u 0 = x := h.2.2.1
  dsimp only
  simp_rw [hs]
  refine ⟨total.continuous.comp h.1.cont,by rw [hi]; exact (total_series x).tsum_eq.symm,
    fun t => total (d t),?_,?_⟩
  · obtain ⟨M,hM,hb'⟩ := h.2.2.2.1
    exact ⟨M,hM,fun t ht => (lp.norm_tsum_le (d t)).trans (hb' _ ht)⟩
  intro t ht
  obtain ⟨hd,_,ha',hc,hs'⟩ := h.2.2.2.2 t ht
  have hi' : IntervalIntegrable (fun r => total (kernel β r • d (t-r))) volume 0 t :=
    ⟨total.integrable_comp ha'.1,total.integrable_comp ha'.2⟩
  have hv (n : ℕ) : v t n = -μ n * (relax P U (μ n) t * a n) := by
    rw [(generator hμ _ _).mp hs' n,expansion H hμ x t n]
    rfl
  refine ⟨total.hasFDerivAt.comp_hasDerivAt t hd,by simpa only [map_smul] using hi',
    ((series (v t)).summable).congr (fun n => congrArg abs (hv n)),?_⟩
  have hsum : (∑' n, -μ n * (relax P U (μ n) t * a n)) = total (v t) :=
    (tsum_congr (fun n => (hv n).symm)).trans (total_series (v t)).tsum_eq
  rw [hsum,show v t = conv (kernel β) d t from hc.symm,conv,conv,
    ← total.intervalIntegral_comp_comm ha']
  simp only [map_smul,d]

#print axioms fractional_series

end Modes

end NonLocalLib.Application.H4.Fifth
