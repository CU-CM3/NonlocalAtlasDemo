module

public import NonLocalLib.Application.I6FifthGraph
public import NonLocalLib.Application.I6FifthCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The strong-domain estimate (3.3) and boundary-compatible H² approximation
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
variable [Fintype σ] {D : Form T B A}

/-- The Hessian part of (3.3). The right-hand side is identified by
the weak form of (1.5). This estimate is only asked on the strong
domain and imposes no existence of H² solutions. -/
def Elliptic (D : Form T B A) : Prop :=
  ∀ (u : F) (q : MatrixSpace T), (D.pair u,q) ∈ secondGraph T →
  ∀ x : Lp ℝ 2 (baseVol T), (∀ w : F, ⟪u,w⟫ = ⟪x,B.inc w⟫) → ‖q‖^2 ≤ A * ‖x‖^2

namespace Hats
variable (L : Hats D)

theorem regular_core (P : Physical T A ρ) (hh : h ≤ A) (hb : BoundaryPicks T)
    (hell : Elliptic D) (u : F) (hu : u ∈ D.strong)
    (x : Lp ℝ 2 (baseVol T)) (weak : ∀ w, ⟪u,w⟫ = ⟪x,B.inc w⟫) :
    (L.coordinates P hh).hasTwo u (costFactor A * ‖x‖^2) := by
  obtain ⟨q,hq⟩ := hu
  have he := hell u q hq x weak
  intro δ hd
  let y := (D.pair u,q)
  have h₁ : ∀ᶠ z : PairSpace T × MatrixSpace T in 𝓝 y,
      ‖D.pair u - z.1‖^2 < δ := by
    have hc : Continuous (fun z : PairSpace T × MatrixSpace T => ‖D.pair u - z.1‖^2) :=
      (continuous_const.sub continuous_fst).norm.pow 2
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [y] using hd))
  have h₂ : ∀ᶠ z : PairSpace T × MatrixSpace T in 𝓝 y,
      A * ‖z.2‖^2 < costFactor A * ‖x‖^2 + δ := by
    have hc : Continuous (fun z : PairSpace T × MatrixSpace T => A * ‖z.2‖^2) :=
      continuous_const.mul (continuous_snd.norm.pow 2)
    have hx := mul_le_mul_of_nonneg_left he (zero_le_one.trans P.factor)
    rw [← mul_assoc,← pow_two] at hx
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    exact lt_add_of_le_of_pos (hx.trans (mul_le_mul_of_nonneg_right
      (factor_bound P.factor).2.1 (sq_nonneg _))) hd
  have h₃ : ∀ᶠ z : PairSpace T × MatrixSpace T in 𝓝 y,
      ∀ f, smoothPair T f = z.1 → T.edgeSize f δ :=
    (continuous_fst.tendsto y).eventually (P.edge_near D hb u hd)
  change y ∈ closure (Set.range (jet T)) at hq
  obtain ⟨z,⟨hz₁,hz₂,hz₃⟩,f,rfl⟩ := mem_closure_iff_nhds.mp hq _ (h₁.and (h₂.and h₃))
  refine ⟨f,hz₁.le,?_,hz₃ f rfl⟩
  have ht := P.hessian_total f
  rw [← hessian_sq] at ht
  exact ht.trans hz₂.le

#print axioms regular_core

end Hats

end NonLocalLib.Application.I6.Graded.Fifth
