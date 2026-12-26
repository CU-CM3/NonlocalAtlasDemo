module

public import NonLocalLib.Application.H7ContinueMeshModulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Compactness of the inverse without a mesh-refinement assumption
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

variable {R : Polytope d}
  {H E G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {S : H →L[ℝ] H} {ι : E →ₗᵢ[ℝ] H} {grad : H → G} {A : E →ₗ[ℝ] E}
  {P J : H →ₗ[ℝ] E}

def Dirichlet.disc (D : Dirichlet R S grad) :
    Set (BoundedContinuousFunction (↥R.body) ℝ) :=
  {g | ∃ f : DirichletTest R, ‖D.source f‖ ≤ 1 ∧ R.clip f.value f.value_cont = g}

theorem Dirichlet.closure_disc (D : Dirichlet R S grad) (hd₀ : 0 < d) (hd : d ≤ 3) :
    IsCompact (closure D.disc) := by
  let M := Real.sqrt (R.oscCost ‖S‖)
  apply BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc
  · rintro _ y ⟨f,hf,rfl⟩
    exact abs_le.mp (D.value_bound f hd₀ hd hf y.property)
  intro y
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  have ht : Tendsto (fun t : ℝ => t^2 * R.oscCost ‖S‖) (𝓝[>] 0) (𝓝 0) := by
    have he : Continuous (fun t : ℝ => t^2 * R.oscCost ‖S‖) :=
      (continuous_id.pow 2).mul continuous_const
    simpa using he.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0:ℝ) 1 :=
    (eventually_mem_set.mpr self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one))
  obtain ⟨t,ht₁,ht₂⟩ := (hs.and (ht.eventually (gt_mem_nhds (sq_pos_of_pos hε)))).exists
  refine ⟨R.spanBound*t^4,mul_pos R.span_pos (pow_pos ht₁.1 4),?_⟩
  rintro z hδ ⟨_,f,hf,rfl⟩
  have hdist : ‖(y : Plane d)-z‖ ≤ R.spanBound*t^4 := by
    rw [← dist_eq_norm,dist_comm]
    exact hδ.le
  change dist (f.value y) (f.value z) < ε
  rw [Real.dist_eq]
  apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  exact (D.modulus f hd hf y.property z.property ht₁ hdist).trans_lt ht₂

/-- Compactness of the Dirichlet inverse. Smooth solutions with
bounded load are compact in the supremum norm after taking closure.
Density of their loads extends the result to the entire L² ball. -/
theorem Dirichlet.compact (D : Dirichlet R S grad) (hd₀ : 0 < d) (hd : d ≤ 3) :
    IsCompactOperator S := by
  let K := D.represent '' (closure D.disc)
  have hc : IsCompact K := (D.closure_disc hd₀ hd).image D.represent.continuous
  refine ⟨K,hc,?_⟩
  have hh : Set.range D.source ⊆ {x : H | 1 ≤ ‖x‖} ∪ (S ⁻¹' K) := by
    rintro _ ⟨f,rfl⟩
    rcases le_total 1 ‖D.source f‖ with h|h
    · exact Or.inl h
    exact Or.inr ⟨_,subset_closure ⟨f,h,rfl⟩,(D.solve f).symm⟩
  have hcl := (isClosed_le (continuous_const (y := (1:ℝ))) (continuous_norm (E := H))).union
    (hc.isClosed.preimage S.continuous)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one) ?_
  intro x hx
  rw [Metric.mem_ball,dist_zero_right] at hx
  exact (closure_minimal hh hcl (D.dense_source x)).resolve_left (not_le.mpr hx)

#print axioms Dirichlet.compact

end NonLocalLib.Application.H7Continue
