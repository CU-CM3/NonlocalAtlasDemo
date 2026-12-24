module

public import NonLocalLib.Application.N2Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

open NonLocalLib.Application.C10.Average
open NonLocalLib.Application.C10 (Space)
variable {n : ℕ}
local notation "R" => Space n
local notation "Y" => Lp ℝ 2 (volume : Measure (Space n))

variable {Ω K : Set (Space n)} {u : Space n → ℝ}
    {d : Fin (finrank ℝ (Space n)) → Space n → ℝ}

/-- Local graph convention for the boundary on p. 1648. In coordinates
with vertical unit vector a, membership near a boundary point means
being above the height of the orthogonal projection. The argument only
uses continuity, so the piecewise affine case needs no face estimates. -/
def GraphBoundary (Ω : Set R) : Prop :=
  ∀ x ∈ frontier Ω, ∃ a : R, ‖a‖ = 1 ∧ ∃ b : R → ℝ, Continuous b ∧
    ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ b (y - ⟪a,y⟫ • a) < ⟪a,y⟫

theorem GraphBoundary.segments (geo : GraphBoundary Ω) : SegmentDomain Ω := by
  intro x hx
  obtain ⟨a, ha, b, hb, eq⟩ := geo x hx
  obtain ⟨ε, pos, near⟩ := Metric.mem_nhds_iff.mp eq
  have chart (y : R) (hy : y ∈ ball x ε) :
      y ∈ Ω ↔ b (y - ⟪a,y⟫ • a) < ⟪a,y⟫ := near hy
  have cl : closure Ω ⊆ (ball x ε)ᶜ ∪ {y | b (y - ⟪a,y⟫ • a) ≤ ⟪a,y⟫} := by
    apply closure_minimal
    · intro y hy
      rcases em (y ∈ ball x ε) with h | h
      · exact Or.inr ((chart y h).mp hy).le
      · exact Or.inl h
    · have c : Continuous (fun y => ⟪a,y⟫) := continuous_const.inner continuous_id
      exact isOpen_ball.isClosed_compl.union
        (isClosed_le (hb.comp (continuous_id.sub (c.smul continuous_const))) c)
  refine ⟨ball x (ε/2), isOpen_ball, mem_ball_self (half_pos pos), a, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos pos))] with t ht small
  have tpos : 0 < t := ht
  intro y hy
  have dy := mem_ball.mp hy.1
  have sub := (cl hy.2).resolve_left (not_not.mpr (mem_ball.mpr
    (dy.trans (half_lt_self pos))))
  have d : dist (y + t • a) y = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ha, mul_one,
      Real.norm_of_nonneg tpos.le]
  have yn : y + t • a ∈ ball x ε := by
    apply mem_ball.mpr
    refine (dist_triangle _ y _).trans_lt ?_
    change t < ε / 2 at small
    linarith [d]
  apply (chart _ yn).mpr
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha,
    one_pow, mul_one, add_smul, add_sub_add_right_eq_sub]
  exact lt_of_le_of_lt sub (lt_add_of_pos_right _ tpos)

variable [NeZero n] {k : ℝ → ℝ}

-- claim: N2-lemma-3-3@2
/-- N2 Lemma 3.3, p. 1651, with a finite common energy bound. In the
local graph convention for the piecewise planar boundary, every strong
cluster point belongs to the H¹₀ closure with all first derivatives.
The energies are the physical ball integrals of (3.7). -/
theorem physicalCompact (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (geo : GraphBoundary Ω) (p : Profile R k) (mono : AntitoneOn k (Ioc 0 1))
    (r : ℕ → ℝ) (pos : ∀ n, 0 < r n) (lim : Tendsto r atTop (𝓝 0))
    (w : ℕ → R → ℝ) (h : ∀ n, Physical Ω k (r n) (w n))
    {M : ℝ} (bound : ∀ n, sourceBilinear Ω k (r n) (w n) (w n) ≤ M) :
    IsCompact (closure (range (fun n => (h n).square.asLp))) ∧
      ∀ g, MapClusterPt g atTop (fun n => (h n).square.asLp) →
        ∃ U ∈ dirichlet Ω, U.1 = g := by
  have f (n) := ((physical_iff o.measurableSet p mono (pos n)).mp (h n)).finite
  simp_rw [SourceForm.diagonal] at bound
  obtain ⟨comp, classify⟩ := volumeCompact o bounded p mono r pos lim w
    (fun n => (h n).square) (fun n => (h n).outside) f bound
  refine ⟨comp, fun g hg => ?_⟩
  obtain ⟨first, off⟩ := classify g hg
  exact trace_of_segments o bounded geo.segments ⊤ g (Submodule.mem_top) first off

#print axioms physicalCompact

open BondGraph

-- claim: N2-theorem-3-12@2
/-- N2 Theorem 3.12, fixed-space reading. D is the common closed L²
space before imposing finite energy. It can contain jumps. Prove the
intersection identity for all positive horizons, existence, uniqueness
and the strong L² limit of the solutions to (3.10). The local bilinear
form pairs gradients of u and v. -/
theorem fixedIntersection (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (geo : GraphBoundary Ω) (p : Profile R k) (mono : AntitoneOn k (Ioc 0 1))
    (r : ℕ → ℝ) (h : ∀ j, r j ∈ Ioc (0 : ℝ) 1) (lim : Tendsto r atTop (𝓝 0))
    (D : Submodule ℝ Y) (closed : IsClosed (D : Set Y)) (f : Y) :
    let W := fun δ => trialSpace bounded.measure_lt_top.ne k δ D
    (∀ V ∈ dirichlet Ω, V.1 ∈ D ↔ ∀ δ > 0, ∃ y : W δ, observe _ y.val = V.1) ∧
    ∃ (u : ℕ → R → ℝ) (hu : ∀ j, Discrete (W (r j)) f (u j)) (U : Jet R),
      (∀ j v, Discrete (W (r j)) f v → u j =ᵐ[volume] v) ∧
      LocalDiscrete Ω D f U ∧ (∀ V, LocalDiscrete Ω D f V → V = U) ∧
      Tendsto (fun j => (hu j).square.asLp) atTop (𝓝 U.1) := by
  intro W
  refine ⟨?_, fixed_physical_limit o bounded p mono r h lim D closed
    (trace_of_segments o bounded geo.segments D) f⟩
  intro V hV
  constructor
  · intro mem δ pos
    obtain ⟨x, hx, _⟩ := lift_dirichlet bounded.measure_lt_top.ne o bounded p mono pos hV
    exact ⟨⟨x, show observe _ x ∈ D by rw [hx]; exact mem⟩, hx⟩
  · intro all
    obtain ⟨x, hx⟩ := all 1 zero_lt_one
    rw [← hx]
    exact x.property

#print axioms fixedIntersection

end NonLocalLib.Application.N2
