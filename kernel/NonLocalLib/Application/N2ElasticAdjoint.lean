module

public import NonLocalLib.Application.N2ElasticTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

namespace Elastic

local notation "I" => Fin (finrank ℝ E)

variable {r : ℝ}

omit [Nontrivial E] in
section

theorem jet_parts {U : Jet E} (h : U ∈ dirichlet Ω) (test : Interior univ v) (j : I) :
    ⟪U.1, (jet test).2 j⟫ = -⟪U.2 j, (jet test).1⟫ := by
  obtain ⟨u,hu,lim⟩ := smooth_density h
  have t := tendsto_pi_nhds.mp lim.snd_nhds j
  apply tendsto_nhds_unique (lim.fst_nhds.inner (tendsto_const_nhds (x := (jet test).2 j)))
  apply ((t.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (jet test).1))).neg).congr
  intro n
  have dx := partialD_interior (hu n) j
  have dt := partialD_interior test j
  change -⟪dx.square.asLp, test.square.asLp⟫ = ⟪(hu n).square.asLp, dt.square.asLp⟫
  rw [Square.test, Square.test]
  exact (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := axis j)
    (dx.square.product test.square) ((hu n).square.product dt.square)
    ((hu n).square.product test.square)
    (fun x _ => (hu n).smooth.differentiable (by simp) x)
    (fun x _ => test.smooth.differentiable (by simp) x)).symm

theorem slope_adj (i : I) (r : ℝ) (f g : X) (z : E) :
    ⟪axisSlope i r f z, g⟫ = -⟪f, axisSlope i r g (-z)⟫ := by
  simp only [axisSlope, slope, diff, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, inner_neg_right, norm_neg, smul_neg]
  rw [move_adj]
  ring

theorem strain_adj (U : VectorField E) (r : ℝ) (g : X) (z : E) :
    ⟪strain U r z,g⟫ = ∑ i, -⟪U i,axisSlope i r g (-z)⟫ := by
  rw [strain_sum, sum_inner]
  simp_rw [slope_adj]

theorem angular_adj {V : LocalField E} (h : localSpace Ω V)
    (test : Interior univ v) (z : E) :
    ⟪angular (tensor V) z, (jet test).1⟫ =
      ∑ i, -⟪(V i).1, probeRow i (jet test).2 (-z)⟫ := by
  rw [angular,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [probeRow, inner_sum, sum_inner, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left, real_inner_smul_right, jet_parts (h i)]
  simp [probe, tensor]

variable {V : LocalField E} {W : ℕ → VectorField E} {radii : ℕ → ℝ}

theorem strain_weak_test (h : localSpace Ω V)
    (lim : Tendsto W atTop (𝓝 (values V)))
    (hr : ∀ j, radii j ∈ Ioc (0:ℝ) 1) (shrinks : Tendsto radii atTop (𝓝 0))
    (test : Interior univ v) (z : E) :
    Tendsto (fun j => ⟪strain (W j) (radii j) z, (jet test).1⟫)
      atTop (𝓝 ⟪angular (tensor V) z,(jet test).1⟫) := by
  simp_rw [strain_adj, angular_adj h test z]
  exact tendsto_finsetSum _ fun i _ =>
    ((tendsto_pi_nhds.mp lim i).inner (axisSlope_limit i (jet_mem test)
      (fun _ => jet_mem test) tendsto_const_nhds hr shrinks (-z))).neg

theorem strain_weak_bound (W : VectorField E) (hr : r ∈ Ioc (0:ℝ) 1)
    (test : Interior univ v) (z : E) :
    |⟪strain W r z,(jet test).1⟫| ≤ (∑ i, ‖W i‖) * (∑ j, ‖(jet test).2 j‖) := by
  rw [strain_adj, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_neg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (axisSlope_bound i (jet_mem test) hr _) (norm_nonneg _))

theorem dense_tests (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Dense {g : Lp ℝ 2 (volume : Measure E) | ∃ v : E → ℝ, ∃ hv : Interior univ v,
      g = (jet hv).1} := by
  intro g
  choose v c m e using fun j : ℕ => MemLp.exist_eLpNorm_sub_le
    (ε:=1/((j:ℝ)+1)) (by norm_num) (by norm_num) (Lp.memLp g) (by positivity)
  have hv (j) : Interior univ (v j) := ⟨m j,c j,subset_univ _⟩
  have ht : Tendsto (fun j => eLpNorm (v j - ⇑g) 2 volume) atTop (𝓝 0) := by
    have t := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rw [ENNReal.ofReal_zero] at t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => bot_le) (fun j => (eLpNorm_sub_comm (v j) ⇑g 2 volume).trans_le (e j))
  refine mem_closure_iff_seq_limit.mpr
    ⟨fun j => (jet (hv j)).1, fun j => ⟨v j,hv j,rfl⟩, ?_⟩
  have t := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v (fun j => (hv j).square.memLp)
    ⇑g (Lp.memLp g)).mpr ht
  rw [Lp.toLp_coeFn] at t
  exact t

end

omit [Nontrivial E] in
section

variable {V : LocalField E} {W : ℕ → VectorField E} {radii : ℕ → ℝ} {φ : E → ℝ}

/-- A bounded angular moment of an L²-valued bond field. -/
def average (k : ℝ → ℝ) (φ : E → ℝ) (g : E → X) :=
  ∫ z, φ z • g z ∂momentLaw E k

theorem avg_integrable (p : Profile E k) (m : Measurable φ) (b : ∀ z, |φ z| ≤ 1)
    {g : E → X} (h : MemLp g 2 (momentLaw E k)) :
    Integrable (fun z => φ z • g z) (momentLaw E k) := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  exact (h.integrable (by norm_num)).norm.mono' (m.aestronglyMeasurable.smul h.aestronglyMeasurable)
    (Eventually.of_forall fun z => by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (b z))

theorem average_pair (p : Profile E k) (m : Measurable φ) (b : ∀ z, |φ z| ≤ 1)
    {g : E → X} (h : MemLp g 2 (momentLaw E k)) (f : X) :
    ⟪average k φ g, f⟫ = ∫ z, φ z * ⟪g z, f⟫ ∂momentLaw E k := by
  rw [average,real_inner_comm, ← integral_inner (avg_integrable p m b h)]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [real_inner_smul_right,real_inner_comm f])

theorem average_bound (p : Profile E k) (b : ∀ z, |φ z| ≤ 1)
    {g : E → X} (h : MemLp g 2 (momentLaw E k)) :
    ‖average k φ g‖ ≤ (finrank ℝ E : ℝ) + ∫ z, ‖g z‖ ^ 2 ∂momentLaw E k := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  have sq := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have bd : Integrable (fun z => 1 + ‖g z‖ ^ 2) (momentLaw E k) :=
    (integrable_const _).add sq
  have e := norm_integral_le_of_norm_le bd (f := fun z => φ z • g z)
    (Eventually.of_forall fun z => by
      rw [norm_smul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (show ‖φ z‖ ≤ 1 from b z)).trans
      nlinarith only [sq_nonneg (‖g z‖-1)])
  rw [integral_add (integrable_const _) sq, integral_const, moment_total p,
    smul_eq_mul, mul_one] at e
  exact e

theorem average_test (p : Profile E k) (m : Measurable φ) (b : ∀ z, |φ z| ≤ 1)
    (h : localSpace Ω V) (lim : Tendsto W atTop (𝓝 (values V)))
    (hr : ∀ j, radii j ∈ Ioc (0:ℝ) 1) (shrinks : Tendsto radii atTop (𝓝 0))
    (adm : ∀ j, MemLp (strain (W j) (radii j)) 2 (momentLaw E k))
    (test : Interior univ v) :
    Tendsto (fun j => ⟪average k φ (strain (W j) (radii j)), (jet test).1⟫) atTop
      (𝓝 ⟪average k φ (angular (tensor V)), (jet test).1⟫) := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  have t := tendsto_finsetSum Finset.univ fun i _ => (tendsto_pi_nhds.mp lim i).norm
  obtain ⟨C,c⟩ := uniform_of_eventual
    (t.eventually (ge_mem_nhds (lt_add_one (∑ i, ‖values V i‖))))
  simp_rw [fun j => average_pair p m b (adm j) (jet test).1,
    average_pair p m b (angular_mem p (tensor V)) (jet test).1]
  refine tendsto_integral_of_dominated_convergence
    (fun _ => C * (∑ j, ‖(jet test).2 j‖)) ?_ (integrable_const _) ?_ ?_
  · intro j
    exact m.aestronglyMeasurable.mul
      ((adm j).aestronglyMeasurable.inner aestronglyMeasurable_const)
  · intro j
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (b z)).trans
      ((strain_weak_bound _ (hr j) test z).trans
        (mul_le_mul_of_nonneg_right (c j) (Finset.sum_nonneg fun _ _ => norm_nonneg _)))
  · exact Eventually.of_forall fun z =>
      (strain_weak_test h lim hr shrinks test z).const_mul _

/-- Weak convergence of all bounded angular moments. The moment weights
used below are 1 and the normalized products of coordinate projections. -/
theorem average_limit (p : Profile E k) (m : Measurable φ) (b : ∀ z, |φ z| ≤ 1)
    (h : localSpace Ω V) (lim : Tendsto W atTop (𝓝 (values V)))
    (hr : ∀ j, radii j ∈ Ioc (0:ℝ) 1) (shrinks : Tendsto radii atTop (𝓝 0))
    (adm : ∀ j, MemLp (strain (W j) (radii j)) 2 (momentLaw E k))
    {B : ℝ} (bd : ∀ j, (∫ z, ‖strain (W j) (radii j) z‖ ^ 2 ∂momentLaw E k) ≤ B)
    (f : X) :
    Tendsto (fun j => ⟪average k φ (strain (W j) (radii j)), f⟫) atTop
      (𝓝 ⟪average k φ (angular (tensor V)), f⟫) := by
  let C := (finrank ℝ E : ℝ) + B
  let T := fun j => InnerProductSpace.toDual ℝ X (average k φ (strain (W j) (radii j)))
  let T₀ := InnerProductSpace.toDual ℝ X (average k φ (angular (tensor V)))
  have est (j) : ‖T j‖ ≤ C := by
    unfold T
    rw [LinearIsometryEquiv.norm_map]
    exact (average_bound p b (adm j)).trans (add_le_add_right (bd j) _)
  have l := WeakClosure.denseTests T T₀ ((norm_nonneg _).trans (est 0))
    (Eventually.of_forall est) (dense_tests E) (by
      rintro _ ⟨v,hv,rfl⟩
      exact average_test p m b h lim hr shrinks adm hv)
  exact WeakDual.tendsto_iff_forall_eval_tendsto.mp l f

#print axioms average_limit

end

end Elastic

end NonLocalLib.Application.N2
