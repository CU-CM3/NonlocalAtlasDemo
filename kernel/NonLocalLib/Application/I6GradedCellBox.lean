module

public import NonLocalLib.Application.I6GradedStateBox
public import NonLocalLib.Application.I6GradedOptimalOrder
public import NonLocalLib.Application.I6GradedFully
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control and strong state estimates on the same fully discrete grid
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s a b : ℝ}
variable {Y : ℝ}
variable {M : ℕ} {γ : ℝ}

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable {X F E G Tr : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    [AddCommGroup Tr] [Module ℝ Tr] [Lattice Tr]
    {B : Base (Lp ℝ 2 ν) F}

open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ Z : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Z]
    {U : Submodule ℝ F} {W : Submodule ℝ (Lp ℝ 2 ν)}
    {T : Board d h C N ι σ}

namespace Coordinates
open Mesh NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
variable (P : Coordinates T B U W Z A ρ)
variable [CompleteSpace F] [CompleteSpace E]
    [U.HasOrthogonalProjection] {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    {D : Slab B E s Y} {κ Q cells : ℝ}

variable (L : LatticeData B G Tr) {lo hi : G}
    {μ R₀ : ℝ} {z w u : Lp ℝ 2 ν}


variable [W.HasOrthogonalProjection] [IsFiniteMeasure ν] {parts : ι → Set X}

-- claim: I6-t5-16@1
/-- (5.28)–(5.29) for constant bounds. Both the strong trace and the
comparison of cell means are derived. The H¹ representative is obtained
from the continuous minimization, with the same regularity assumption
on the horizontal inverse as in the trace estimates. -/
theorem cell_comparison (reg : P.Regular) (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (tensor : D.TensorSpace γ M U V)
    (hc : 0 < cells) (hq : 0 ≤ Q)
    (number : cells ≤ (Q*M)^(d+1))
    (hab : a ≤ b) (hl : ∀ᵐ x ∂ν, L.val lo x = a) (hh : ∀ᵐ x ∂ν, L.val hi x = b)
    (hm : 0 < μ) (sign : s ≤ 1/2 → L.trace lo ≤ 0 ∧ 0 ≤ L.trace hi)
    (hu : B.sob (1-s) u R₀)
    (cover : Cells ν parts W) (closed : IsClosed (W : Set (Lp ℝ 2 ν)))
    (hz : z ∈ box ν a b) (hw : w ∈ box ν a b ∩ (W : Set (Lp ℝ 2 ν)))
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state D.J) u μ) (box ν a b) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost (discrete D.J V) u μ)
      (box ν a b ∩ (W : Set (Lp ℝ 2 ν))) w) :
    ∃ v : G, L.val v = z ∧ (s ≤ 1/2 → L.trace v = 0) ∧
    let K := (L.embedding D.order).choose
    let J := linearSize A C d N * κ
    let Pc := meanSize A d * κ
    let A₀ := totalFactor s γ J Pc μ B * (Q*K) *
      (countRate Y (2*s) 1 cells d * (‖v‖ + B.size (1-s) u))
    let D₀ := cellFactor₀ μ (B.embed s)
    ‖w-z‖ ≤ D₀ * A₀ ∧
      B.sob s (discrete D.J V w - state D.J z) ((B.embed s * D₀+1)*A₀) := by
  have hab' : ∀ᵐ x ∂ν, L.val lo x ≤ L.val hi x := by
    filter_upwards [hl,hh] with x h₁ h₂
    rw [h₁,h₂]
    exact hab
  have eq : box ν a b = boxOf ν (L.val lo) (L.val hi) := by
    ext r
    change (∀ᵐ x ∂ν, r x ∈ Icc a b) ↔ ∀ᵐ x ∂ν, r x ∈ Icc (L.val lo x) (L.val hi x)
    apply eventually_congr
    filter_upwards [hl,hh] with x h₁ h₂
    simp only [h₁,h₂]
  have opt := (minimum_iff (state D.J) u μ (box_closed ν a b) (box_convex ν a b) hm hz).mp first
  have hz' := hz
  rw [eq] at hz' opt
  obtain ⟨v,hv,htr⟩ := L.optimal_H1 (D:=D) hab' hm sign hu hz' opt
  refine ⟨v,hv,htr,?_⟩
  have emb := (L.embedding D.order).choose_spec
  have hr := emb.2 v htr
  rw [hv] at hr
  have pos : 0 ≤ meanSize A d * κ := by
    have hp : 0 < κ/(M:ℝ) := diam ▸ T.positive
    have hk := (lt_div_iff₀ (by positivity : (0:ℝ) < M)).mp hp
    rw [zero_mul] at hk
    exact mul_nonneg (Real.sqrt_nonneg _) hk.le
  have base : B.Means W (meanSize A d * κ / (M:ℝ)) := by
    rw [mul_div_assoc,← diam]
    exact P.means
  have mesh := P.grid reg diam height grade layers tensor
  have est := mesh.fully_discrete (n:=d) hc hq number
    emb.1 (norm_nonneg v) pos base hr hu.exact_norm.1 hm cover closed hz hw first second
  exact est

#print axioms cell_comparison

end Coordinates

end NonLocalLib.Application.I6.Graded
