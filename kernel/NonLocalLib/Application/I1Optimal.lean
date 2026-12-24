module

public import NonLocalLib.Application.I1Coefficient
public import NonLocalLib.Application.I1Minimum
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Tactic.Positivity

@[expose] public section

open Set MeasureTheory NonLocalLib.Kernel.Variational Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section
namespace NonLocalLib.Application.I1.Coefficient

/-!
# I1 · Existence for the closed Lipschitz parameter class

Use the zero-exterior setting in §3.1. The compact metric space X is
the closure of the bounded pair domain. A uniformly closed subclass
can also impose symmetry or a tighter joint norm bound. We prove
compactness directly, without assuming that all W¹,∞ domains have
representatives with a common Lipschitz constant.
-/

variable {X E H Y : Type*} [MetricSpace X] [CompactSpace X]
    {c b : ℝ} {L : ℝ≥0} {K : Set (BoundedContinuousFunction X ℝ)}

def admissible (c b : ℝ) (L : ℝ≥0) (K : Set (BoundedContinuousFunction X ℝ)) :=
  K ∩ {p : BoundedContinuousFunction X ℝ | ∀ x, p x ∈ Icc c b ∧ ∀ y, dist (p x) (p y) ≤ L * dist x y}

theorem compact (hK : IsClosed K) : IsCompact (admissible c b L K) := by
  have m (x : X) : Continuous (fun p : BoundedContinuousFunction X ℝ => p x) := continuous_eval_const _
  have s : IsClosed (admissible c b L K) := by
    apply hK.inter
    simp only [Set.ofPred_forall,Set.ofPred_and]
    exact isClosed_iInter fun x => (isClosed_Icc.preimage (m x)).inter
      (isClosed_iInter fun y => isClosed_le ((m x).dist (m y)) continuous_const)
  refine BoundedContinuousFunction.arzela_ascoli₂ (Icc c b) isCompact_Icc _ s
    (fun _ x hp => (hp.2 x).1) ?_
  refine Metric.equicontinuous_of_continuity_modulus (fun t => (L:ℝ)*t) ?_ _ ?_
  · simpa using (tendsto_const_nhds.mul tendsto_id :
      Tendsto (fun t => (L:ℝ)*t) (𝓝 0) (𝓝 ((L:ℝ)*0)))
  rintro x y ⟨p,hp⟩
  exact (hp.2 x).2 y

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : E →ₗᵢ[ℝ] Lp H 2 μ) (f : StrongDual ℝ E)

def equation (p : BoundedContinuousFunction X ℝ) (u : E) :=
  ∀ z, (∫ x, p x * ⟪D u x,D z x⟫ ∂μ) = f z

omit [CompactSpace X] [CompleteSpace E] in
theorem equation_iff (p : BoundedContinuousFunction X ℝ) (u : E) :
    equation D f p u ↔ ∀ z, form D (BoundedContinuousFunction.toLp ∞ μ ℝ p) u z = f z := by
  unfold equation
  apply forall_congr'
  intro z
  rw [form_eq]
  apply iff_of_eq
  congr 1
  apply integral_congr_ae
  filter_upwards [BoundedContinuousFunction.coeFn_toLp ∞ μ ℝ p] with x hx
  rw [hx]

-- claim: I1-result-1@2
/-- Theorem 3.1, pp. 5–7. The state is in the zero-exterior energy
space with gradient D and observed through the continuous inclusion J.
There is an actual minimizing pair for the two-point weak constraint.
There is no assertion of uniqueness or a parameter recovery rate. -/
theorem existence (hc : 0 < c) (hK : IsClosed K)
    (ne : (admissible c b L K).Nonempty)
    (J : E →L[ℝ] Y) (target : Y) :
    ∃ p ∈ admissible c b L K, ∃ u, equation D f p u ∧
      ∀ q ∈ admissible c b L K, ∀ v, equation D f q v →
        ‖J u - target‖^2 / 2 ≤ ‖J v - target‖^2 / 2 := by
  let C := ↥(admissible c b L K)
  let _ : Nonempty C := ne.to_subtype
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp (compact hK)
  let W : (BoundedContinuousFunction X ℝ) →L[ℝ] Lp ℝ ∞ μ := BoundedContinuousFunction.toLp ∞ μ ℝ
  let A := fun p : C => form D (W p)
  have z (p : C) : ∀ᵐ x ∂μ, c ≤ W p x := by
    filter_upwards [BoundedContinuousFunction.coeFn_toLp ∞ μ ℝ p.val] with x hx
    exact ((p.property.2 x).1.1).trans_eq hx.symm
  have hA (p : C) : IsCoercive (A p) := coercive D hc (z p)
  have gap (p q : C) (u v : E) :
      |A p u v - A q u v| ≤ ‖W‖ * dist p q * ‖u‖ * ‖v‖ := by
    have h : ‖W p - W q‖ ≤ ‖W‖ * dist p q := by
      rw [← map_sub,Subtype.dist_eq,dist_eq_norm]
      exact W.le_opNorm _
    exact (discrepancy D (W p) (W q) u v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _))
  obtain ⟨p,hp⟩ := I1Minimum.bestFit A hA f J target hc (norm_nonneg W)
    (fun p => lower D (z p)) gap
  refine ⟨p,p.property,solve (A p) (hA p) f,(equation_iff D f _ _).mpr
    (solve_apply _ (hA p) f),?_⟩
  intro q hq v hv
  have e : v = solve (A ⟨q,hq⟩) (hA _) f :=
    eq_solve _ (hA _) f ((equation_iff D f _ _).mp hv)
  rw [e]
  exact div_le_div_of_nonneg_right (hp ⟨q,hq⟩) (by positivity)

#print axioms existence

end NonLocalLib.Application.I1.Coefficient
end
