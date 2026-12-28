module

public import NonLocalLib.Application.I6FifthGaugeCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform normalized control of the cutoff cost on boundary layers
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

namespace Hub
variable (P : Hub T)

variable {δ K : ℝ}

structure Band (P : Hub T) (K δ : ℝ) where
  p : Field d
  inner : tsupport p.u ⊆ interior (body T)
  size : ∀ x, |p.u x| ≤ 1
  cost : ∀ x, mask p δ x ≤ K
  zero : ∀ x, P.radius x ≤ 1-δ/2 → mask p δ x = 0

theorem bands : ∃ K ≥ (0:ℝ), ∀ δ > (0:ℝ), Nonempty (Band P K δ) := by
  obtain ⟨k,hk⟩ := P.radius_lip
  obtain ⟨M,_,hM⟩ := first_bound
  have hl : LipschitzWith k (fun x => 1-P.radius x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_left]
    exact hk.dist_le_mul x y
  refine ⟨1+(8*M*k)^2,by positivity,fun δ hδ => ?_⟩
  obtain ⟨f,hf,hd⟩ := approximate_lip hl (show 0 < δ/16 by positivity)
  refine ⟨cutoff (8/δ) f,P.core_support f hδ hf,fun x => ?_,mask_bound f hδ hd hM,
    fun _ hx => P.core_flat f hδ hf hx⟩
  change |χ (rampArg (8/δ) f x)| ≤ 1
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem mask_cont (f : Field d) (δ : ℝ) : Continuous (mask f δ) :=
  ((continuous_const.sub f.cont).pow 2).add (continuous_const.mul (f.cgrad.norm.pow 2))

#print axioms bands

end Hub

end NonLocalLib.Application.I6.Graded.Fifth
