module

public import NonLocalLib.Application.I7Smooth
public import NonLocalLib.Kernel.CellBox
public import NonLocalLib.Kernel.ProjectedControl
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open Set MeasureTheory NonLocalLib.Kernel.Optimality
open scoped RealInnerProductSpace InnerProductSpace

namespace NonLocalLib.Application.I7.Approximation

/-!
# I7 · Graded-mesh transfer from local trial estimates

For grading parameter two, a layer at boundary distance comparable
with r has area at most K r and squared diameters at most K h² r.
We include the strip of width h² as the innermost layer. The independent
local interpolation assumptions below concern the continuous pair and
do not involve either discrete optimum.
-/

def logRate (N : ℕ) := Real.log N / Real.sqrt N

structure Layers (ι : Type*) (N : ℕ) (K h : ℝ) where
  count : ℕ
  zone : Fin count → Finset ι
  area : ι → ℝ
  size : ι → ℝ
  radius : Fin count → ℝ
  pos : 0 ≤ h
  scale : 1 ≤ K
  many : 1 ≤ Real.log N
  nodes : (N:ℝ)*h^2 ≤ K*Real.log N
  levels : (count:ℝ) ≤ K*Real.log N
  positive : ∀ j, 0 < radius j
  mass : ∀ j, ∑ i ∈ zone j, area i ≤ K * radius j
  measurable : ∀ i, 0 ≤ area i
  mesh : ∀ j, ∀ i ∈ zone j, size i ^ 2 ≤ K * h^2 * radius j

variable {ι : Type*} {N : ℕ} {K h C : ℝ} (L : Layers ι N K h)

include L in
theorem node_pos : 0 < (N:ℝ) := by
  by_contra! e
  have z := le_antisymm e (Nat.cast_nonneg N)
  have t := L.many
  rw [z,Real.log_zero] at t
  norm_num at t

include L in
theorem mesh_rate : h ≤ K * logRate N := by
  have n := node_pos L
  have k := zero_lt_one.trans_le L.scale
  have g := zero_lt_one.trans_le L.many
  unfold logRate
  apply (sq_le_sq₀ L.pos (by positivity)).mp
  rw [mul_pow,div_pow,Real.sq_sqrt n.le,← mul_div_assoc,le_div_iff₀ n,mul_comm]
  rw [← mul_pow]
  have t : 1 ≤ K*Real.log N := one_le_mul_of_one_le_of_one_le L.scale L.many
  exact L.nodes.trans (le_self_pow₀ t (by decide))

include L in
theorem sum_rate (e : ι → ℝ)
    (localError : ∀ j, ∀ i ∈ L.zone j,
      e i ≤ C^2 * L.area i * L.size i ^ 2 / L.radius j ^ 2) :
    (∑ j, ∑ i ∈ L.zone j, e i) ≤ (K^2*C*logRate N)^2 := by
  have k := zero_lt_one.trans_le L.scale
  have g := zero_lt_one.trans_le L.many
  have n := node_pos L
  have one (j : Fin L.count) :
      (∑ i ∈ L.zone j, e i) ≤ K^2*C^2*h^2 := by
    have r := L.positive j
    let a := C^2*K*h^2/L.radius j
    have l (i : ι) (hi : i ∈ L.zone j) : e i ≤ a * L.area i := by
      refine (localError j i hi).trans ?_
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (L.mesh j i hi) (mul_nonneg (sq_nonneg _) (L.measurable i)))
        (sq_nonneg _)).trans_eq ?_
      unfold a
      field_simp
    refine (Finset.sum_le_sum l).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (L.mass j) (by unfold a; positivity : 0 ≤ a)).trans_eq ?_
    unfold a
    field_simp
  refine (Finset.sum_le_sum (fun j _ => one j)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right L.levels (by positivity : 0 ≤ K^2*C^2*h^2)).trans ?_
  unfold logRate
  rw [mul_pow (K^2*C),div_pow,Real.sq_sqrt n.le,← mul_div_assoc,le_div_iff₀ n]
  have j := mul_le_mul_of_nonneg_left L.nodes
    (show 0 ≤ K*Real.log N*(K^2*C^2) by positivity)
  linarith only [j]

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace E] [CompleteSpace H]
    (J : E →L[ℝ] H) (F : E) (y : H)
    (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    {W : Submodule ℝ H} [W.HasOrthogonalProjection] {α : ℝ}

def Interpolates (u : E) (C : ℝ) :=
  ∃ v ∈ V, ∃ e : ι → ℝ, ‖u-v‖^2 ≤ (∑ j, ∑ i ∈ L.zone j, e i) ∧
    ∀ j, ∀ i ∈ L.zone j, e i ≤ C^2 * L.area i * L.size i ^ 2 / L.radius j ^ 2

omit [CompleteSpace E] in
theorem defect_rate {u : E} (h : Interpolates L V u C) (hc : 0 ≤ C) :
    defect V u ≤ K^2*C*logRate N := by
  obtain ⟨v,hv,e,l,p⟩ := h
  have b := zero_lt_one.trans_le L.many
  have n := node_pos L
  refine (best V u hv).trans (le_of_sq_le_sq (l.trans (sum_rate L e p)) ?_)
  unfold logRate
  positivity

theorem dualBound : dualScale J V ≤ ‖J‖ := by
  apply dualTrial J V (norm_nonneg _)
  intro z
  refine ⟨0,V.zero_mem,?_⟩
  rw [sub_zero]
  exact (J.adjoint.le_opNorm _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])

def gradedFactor (α L K C : ℝ) :=
  factor α L (2*K^2*C) (L*(K^2*C))

section Graded

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : ι → Set X} [Countable ι]
    {a b : ℝ} {W : Submodule ℝ (Lp ℝ 2 μ)} [W.HasOrthogonalProjection]

include L in
theorem cell_rate (cells : Cells μ A W) {p q : Lp ℝ 2 μ}
    (diam : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≤ K*h)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, |p x-p y| ≤ dist x y*(q x+q y))
    (pos : ∀ᵐ x ∂μ, 0 ≤ q x) (bound : ‖q‖ ≤ C) :
    defect W p ≤ 2*K^2*C*logRate N := by
  have k := zero_lt_one.trans_le L.scale
  have ht := L.pos
  refine (gradient cells p (B := K*h) (by positivity) q ?_).trans ?_
  · intro i
    filter_upwards [ae_restrict_of_ae hp,ae_restrict_of_ae pos,
      ae_restrict_mem (cells.measurable i)] with x hx px mx
    filter_upwards [ae_restrict_of_ae hx,ae_restrict_of_ae pos,
      ae_restrict_mem (cells.measurable i)] with y hy py my
    exact hy.trans (mul_le_mul_of_nonneg_right (diam i x mx y my) (add_nonneg px py))
  have j := mul_le_mul_of_nonneg_left (mesh_rate L) k.le
  exact (mul_le_mul (mul_le_mul_of_nonneg_left j zero_le_two) bound
    (norm_nonneg _) ((by positivity : 0 ≤ 2*(K*h)).trans
      (mul_le_mul_of_nonneg_left j zero_le_two))).trans_eq (by ring)

-- claim: I7-result-5@2
/-- Theorem 12, (65)–(66), using a graded boundary-strip criterion.
The local approximation and gradient assumptions pertain only to the
continuous solution. No consistency estimates for a discrete minimizer
or a discrete-state response are used as hypotheses. -/
theorem graded (I : E →L[ℝ] Lp ℝ 2 μ) (target : Lp ℝ 2 μ)
    (cells : Cells μ A W) {z w q : Lp ℝ 2 μ} (ha : 0 < α) (hc : 0 ≤ C)
    (hz : z ∈ box μ a b) (hw : w ∈ box μ a b ∩ (W : Set (Lp ℝ 2 μ)))
    (exactOpt : IsMinOn (exactCost I F target α) (box μ a b) z)
    (discOpt : IsMinOn (tracking I F target V α) (box μ a b ∩ (W : Set (Lp ℝ 2 μ))) w)
    (primal : Interpolates L V (state I F z) C)
    (adj : Interpolates L V (adjointState I F target z) C)
    (diam : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≤ K*h)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      |I (adjointState I F target z) x - I (adjointState I F target z) y| ≤
      dist x y*(q x+q y))
    (pos : ∀ᵐ x ∂μ, 0 ≤ q x) (bound : ‖q‖ ≤ C) :
    ‖w-z‖ ≤ gradedFactor α ‖I‖ K C * logRate N ∧
    ‖discrete I F V w - state I F z‖ ≤
      (‖I‖ * gradedFactor α ‖I‖ K C + K^2*C) * logRate N := by
  have b := zero_lt_one.trans_le L.many
  have n := node_pos L
  have r : 0 ≤ logRate N := by unfold logRate; positivity
  have u := defect_rate L V primal hc
  have p := defect_rate L V adj hc
  have d : bestScale I F target V z ≤ ‖I‖ * (K^2*C) * logRate N := by
    rw [bestScale,mul_assoc ‖I‖]
    exact mul_le_mul (dualBound I V) (max_le u p)
      ((norm_nonneg _).trans (le_max_left _ _)) (norm_nonneg _)
  have j := fromBounds I F target V (box_closed _ _ _) (box_convex _ _ _)
    (fun _ h => cells.project h) ha hz hw exactOpt discOpt r
    (cell_rate L cells diam hp pos bound) d
  refine ⟨j.1,j.2.trans ?_⟩
  rw [add_mul,mul_assoc ‖I‖]
  exact add_le_add le_rfl u

#print axioms graded

end Graded

end NonLocalLib.Application.I7.Approximation
end
