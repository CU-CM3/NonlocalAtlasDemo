module

public import NonLocalLib.Application.H4FifthHeatUniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Recover a continuous representative from the absolute spatial expansion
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
open Real Modes
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
    {ν : Measure D} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {φ : ℕ → C(D,ℝ)}
    {u v d e : ℝ × D → ℝ} {β t : ℝ} {μ : ℕ → ℝ} {f : ℕ → D → ℝ}
variable {g : C(D,ℝ)}
variable {T : ℝ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν} {y : C(D,ℝ)}

variable [SecondCountableTopology D]

namespace Represents

-- claim: H4-t4-4@1
/-- A uniformly absolutely convergent expansion of an L² source
gives a continuous representative, including on the boundary.
This requires neither continuity of the source nor its boundary
values as a separate assumption. -/
theorem extension (b : Represents B φ) (v : Lp ℝ 2 ν)
    (ha : ∃ A : D → ℝ, TendstoUniformly
      (fun k z => ∑ n ∈ Finset.range k, |⟪B n,v⟫ * φ n z|) A atTop) :
    ∃ y : C(D,ℝ), embed ν y = v ∧ ∀ z, (∀ n, φ n z = 0) → y z = 0 := by
  obtain ⟨A,hA⟩ := ha
  let c := fun n => ⟪B n,v⟫
  let f := fun n z => c n * φ n z
  have hc : Continuous A := hA.continuous
    (Eventually.frequently (Eventually.of_forall fun k =>
      continuous_finsetSum _ (fun n _ => (continuous_const.mul (φ n).continuous).abs)))
  have hs (z : D) : HasSum (fun n => |f n z|) (A z) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n => abs_nonneg (f n z)) _).mpr (hA.tendsto_at z)
  let x := packet f (fun z => (hs z).summable)
  have he : (fun z => ∑' n, |f n z|) = A := funext (fun z => (hs z).tsum_eq)
  have hx : Continuous x := packet_cont (fun n => continuous_const.mul (φ n).continuous)
    _ (he.symm ▸ hc)
  let y : C(D,ℝ) := ⟨fun z => total (x z),total.continuous.comp hx⟩
  refine ⟨y,?_,?_⟩
  · apply B.repr.injective
    apply lp.ext
    funext n
    rw [B.repr_apply_apply,B.repr_apply_apply]
    exact b.series_test n hx (g:=y) (fun _ => rfl) (c:=c) (fun _ _ => rfl)
  intro z hz
  have h₀ : x z = 0 := by
    apply lp.ext
    funext n
    change c n * φ n z = 0
    rw [hz n,mul_zero]
  change total (x z) = 0
  rw [h₀,map_zero]

#print axioms extension

end Represents

end Unique

end NonLocalLib.Application.H4.Fifth
