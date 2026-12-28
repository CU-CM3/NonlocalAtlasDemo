module

public import NonLocalLib.Application.H4FifthEigen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The strong fourth-order equation for the infinite expansion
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

-- claim: H4-t4-1@1
/-- The infinite-series step in (4.9)–(4.12). At each spatial point
it suffices to sum the absolute coefficients of f and Δf. Absolute
summability for Δ²u at positive times follows in the proof. -/
theorem full_series (H : Stable P U (1/2)) (hμ : ∀ n, 0 ≤ μ n)
    (ha : Summable (fun n => |a n|)) (hb : Summable (fun n => |-μ n * a n|))
    (ht : 0 < t) :
    let c := fun n t => relax P U (μ n) t * a n
    Summable (fun n => |c n t|) ∧
    Summable (fun n => |-μ n * c n t|) ∧
    Summable (fun n => |μ n^2 * c n t|) ∧
    HasDerivAt (fun s => ∑' n, c n s)
      ((1 / √(π*t)) * (∑' n, -μ n * a n) + (∑' n, μ n^2 * c n t)) t := by
  let x := seq a ha
  let y := seq (fun n => -μ n * a n) hb
  let u := mix P U (orbit (heatFlow μ hμ) x)
  let v := mix P U (orbit (heatFlow μ hμ) y)
  have hg : graph (heatFlow μ hμ) x y := (generator hμ x y).mpr fun _ => rfl
  have h := H.fourth_order (action hμ) hg
  have hv := (generator hμ _ _).mp (h.2.2.2.2 t ht).1
  obtain ⟨w,hw,hd⟩ := squared H hμ x y (fun _ => rfl) ht
  have hs (s : ℝ) : ∑' n, relax P U (μ n) s * a n = total (u s) := (summed H hμ x s).tsum_eq
  have hy : ∑' n, -μ n * a n = total y := (total_series y).tsum_eq
  have hw' : ∑' n, μ n^2 * (relax P U (μ n) t * a n) = total w := by
    rw [← (total_series w).tsum_eq]
    exact tsum_congr fun n => (hw n).symm
  refine ⟨?_,?_,?_,?_⟩
  · exact ((series (u t)).summable).congr fun n => congrArg abs (expansion H hμ x t n)
  · apply ((series (v t)).summable).congr
    intro n
    rw [hv n,expansion H hμ x t n]
    rfl
  · exact ((series w).summable).congr fun n => congrArg abs (hw n)
  dsimp only
  simp_rw [hs,hy,hw']
  have hh := total.hasFDerivAt.comp_hasDerivAt t hd
  rw [map_add,map_smul,smul_eq_mul] at hh
  exact hh

#print axioms full_series

end Modes

end NonLocalLib.Application.H4.Fifth
