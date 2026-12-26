module

public import NonLocalLib.Application.H7ContinueMeshOscillation
public import NonLocalLib.Application.H7ContinueMeshPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · A common modulus of continuity on the whole polygon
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

variable {y z : Plane d}

def Polytope.oscCost (R : Polytope d) (M : ℝ) :=
  3 * (8 * (2*R.spanBound)^4 + R.spanBound^2 * (M^2+1)) / volume.real R.body

theorem Dirichlet.modulus (D : Dirichlet R S grad) (f : DirichletTest R)
    (hd : d ≤ 3) (hf : ‖D.source f‖ ≤ 1) (hy : y ∈ R.body) (hz : z ∈ R.body)
    (ht : t ∈ Ioc (0:ℝ) 1) (hδ : ‖y-z‖ ≤ R.spanBound * t^4) :
    (f.value y - f.value z)^2 ≤ t^2 * R.oscCost ‖S‖ := by
  have hδ' : ‖y-z‖ ≤ R.spanBound * t^2 :=
    hδ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1.le ht.2
      (by decide : 2 ≤ 4)) R.span_pos.le)
  have hz' : z ∈ R.patch y t := by
    refine ⟨hz,Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm,norm_sub_rev]
    exact hδ'
  have hm (x) (hx : x ∈ R.patch y t) : ‖x-y‖ ≤ R.spanBound * t^2 := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp hx.2
  have h₁ (x) (hx : x ∈ R.patch y t) : ‖x-y‖ ≤ 2*R.spanBound * t^2 :=
    (hm x hx).trans (by linarith only [mul_nonneg R.span_pos.le (sq_nonneg t)])
  have h₂ (x) (hx : x ∈ R.patch y t) : ‖x-z‖ ≤ 2*R.spanBound * t^2 :=
    (norm_sub_le_norm_sub_add_norm_sub x y z).trans (by linarith only [hm x hx,hδ'])
  have hh := D.local_osc f hd hf (R.patch_compact y t) (R.patch_convex y t)
    inter_subset_left (Polytope.patch_mem hy t) hz' h₁ h₂ hδ
  have ha := (mul_le_mul_of_nonneg_right (Polytope.patch_volume hd hy ht)
    (sq_nonneg _)).trans hh
  rw [Polytope.oscCost,← mul_div_assoc,le_div_iff₀ R.volume_pos]
  apply (mul_le_mul_iff_right₀ (pow_pos ht.1 6)).mp
  convert ha using 1 <;> ring

theorem Dirichlet.value_bound (D : Dirichlet R S grad) (f : DirichletTest R)
    (hd₀ : 0 < d) (hd : d ≤ 3) (hf : ‖D.source f‖ ≤ 1) (hy : y ∈ R.body) :
    |f.value y| ≤ Real.sqrt (R.oscCost ‖S‖) := by
  have : NeZero d := ⟨hd₀.ne'⟩
  have hh : R.body ≠ univ := by
    intro he
    have hc := R.compact
    rw [he] at hc
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (Plane d)))
      (isCompact_univ_iff.mp hc)
  obtain ⟨z,hz⟩ := nonempty_frontier_iff.mpr
    (And.intro (R.interior_nonempty.mono interior_subset) hh)
  have hz' : z ∈ R.body := R.compact.isClosed.frontier_subset hz
  have hδ : ‖y-z‖ ≤ R.spanBound * 1^4 := by simpa using R.dist hy hz'
  have h := D.modulus f hd hf hy hz' ⟨zero_lt_one,le_rfl⟩ hδ
  rw [f.zero z hz,sub_zero,one_pow,one_mul] at h
  exact Real.abs_le_sqrt h

#print axioms Dirichlet.modulus
#print axioms Dirichlet.value_bound

end NonLocalLib.Application.H7Continue
