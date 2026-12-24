module

public import NonLocalLib.Application.N2ElasticAdjoint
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

/-- The state-based form in normalized displacement coordinates. The
first coefficient multiplies the two dilatations. The second multiplies
the longitudinal extensions. -/
def action (k : ℝ → ℝ) (C A : X →L[ℝ] X) (g q : E → X) : ℝ :=
  ⟪∫ z, g z ∂momentLaw E k, C (∫ z, q z ∂momentLaw E k)⟫ +
    ∫ z, ⟪g z, A (q z)⟫ ∂momentLaw E k

def size (k : ℝ → ℝ) (g : E → X) :=
  Real.sqrt (∫ z, ‖g z‖ ^ 2 ∂momentLaw E k)

variable {g q q' : E → Lp ℝ 2 (volume : Measure E)}

theorem norm_size (h : MemLp g 2 (momentLaw E k)) : ‖h.norm.toLp _‖ = size k g := by
  have t : ‖h.norm.toLp _‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂momentLaw E k := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.norm.coeFn_toLp] with z hz
    rw [Real.inner_apply,hz,sq]
  rw [size, ← t, Real.sqrt_sq (norm_nonneg _)]

theorem product_cost (h : MemLp g 2 (momentLaw E k)) (l : MemLp q 2 (momentLaw E k)) :
    (∫ z, ‖g z‖ * ‖q z‖ ∂momentLaw E k) ≤ size k g * size k q := by
  have b : ⟪h.norm.toLp _, l.norm.toLp _⟫ = ∫ z, ‖g z‖ * ‖q z‖ ∂momentLaw E k := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.norm.coeFn_toLp,l.norm.coeFn_toLp] with z hz lz
    rw [Real.inner_apply,hz,lz,mul_comm]
  rw [← b,← norm_size h,← norm_size l]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem integral_size (p : Profile E k) (h : MemLp g 2 (momentLaw E k)) :
    ‖∫ z, g z ∂momentLaw E k‖ ≤ Real.sqrt (finrank ℝ E) * size k g := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  have i := h.norm
  have b : MemLp (fun _ => (1:ℝ)) 2 (momentLaw E k) := memLp_const _
  have t : ⟪b.toLp _,i.toLp _⟫ = ∫ z, ‖g z‖ ∂momentLaw E k := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [b.coeFn_toLp,i.coeFn_toLp] with z hz iz
    rw [Real.inner_apply,hz,iz,one_mul]
  have e : ‖b.toLp _‖ ^ 2 = finrank ℝ E := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← moment_total p]
    have ij : (∫ z, ⟪b.toLp _ z,b.toLp _ z⟫ ∂momentLaw E k) =
        ∫ _z, (1:ℝ) ∂momentLaw E k := by
      apply integral_congr_ae
      filter_upwards [b.coeFn_toLp] with z hz
      rw [Real.inner_apply,hz,one_mul]
    rw [ij,integral_const,smul_eq_mul,mul_one]
  apply (norm_integral_le_integral_norm _).trans
  rw [← t,← e, Real.sqrt_sq (norm_nonneg _), ← norm_size h]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem point_bound (A : X →L[ℝ] X) (x y : X) : ‖⟪x,A y⟫‖ ≤ ‖A‖ * (‖x‖ * ‖y‖) := by
  apply (norm_inner_le_norm _ _).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)

theorem action_integrable (A : X →L[ℝ] X) (h : MemLp g 2 (momentLaw E k))
    (l : MemLp q 2 (momentLaw E k)) :
    Integrable (fun z => ⟪g z, A (q z)⟫) (momentLaw E k) :=
  ((h.norm.integrable_mul l.norm).const_mul ‖A‖).mono'
    (h.aestronglyMeasurable.inner (A.continuous.comp_aestronglyMeasurable l.aestronglyMeasurable))
    (Eventually.of_forall fun z => point_bound A (g z) (q z))

theorem action_bound (p : Profile E k) (C A : X →L[ℝ] X)
    (h : MemLp g 2 (momentLaw E k)) (l : MemLp q 2 (momentLaw E k)) :
    |action k C A g q| ≤ ((finrank ℝ E : ℝ) * ‖C‖ + ‖A‖) * size k g * size k q := by
  have a := mul_le_mul (integral_size p h) (integral_size p l)
    (norm_nonneg _) (by unfold size; positivity)
  have b := norm_integral_le_of_norm_le ((h.norm.integrable_mul l.norm).const_mul ‖A‖)
    (f := fun z => ⟪g z,A (q z)⟫) (Eventually.of_forall fun z => point_bound A (g z) (q z))
  rw [integral_const_mul] at b
  rw [← Real.norm_eq_abs,action]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add
    ((point_bound C _ _).trans (mul_le_mul_of_nonneg_left a (norm_nonneg _)))
    (b.trans (mul_le_mul_of_nonneg_left (product_cost h l) (norm_nonneg _)))).trans_eq ?_
  rw [mul_mul_mul_comm (Real.sqrt _) (size k g), ← sq,
    Real.sq_sqrt (by positivity)]
  ring

theorem action_sub (p : Profile E k) (C A : X →L[ℝ] X)
    (h : MemLp g 2 (momentLaw E k)) (l : MemLp q 2 (momentLaw E k))
    (l' : MemLp q' 2 (momentLaw E k)) :
    action k C A g (q-q') = action k C A g q - action k C A g q' := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  simp only [action, Pi.sub_apply, integral_sub (l.integrable (by norm_num))
    (l'.integrable (by norm_num)), map_sub, inner_sub_right, integral_sub
    (action_integrable A h l) (action_integrable A h l')]
  ring

theorem action_angular (p : Profile E k) (C A : X →L[ℝ] X) (V : Tensor E)
    (h : MemLp g 2 (momentLaw E k)) :
    action k C A g (angular V) =
      ⟪average k (fun _ => 1) g,C (∫ z, angular V z ∂momentLaw E k)⟫ +
      ∑ i, ∑ j, ⟪average k (probe i j) g,A (V i j)⟫ := by
  have b (i j) := avg_integrable p (probe_measurable i j) (probe_bound i j) h
  have each (i j) : Integrable (fun z => probe i j z * ⟪g z,A (V i j)⟫)
      (momentLaw E k) := by
    have m := (b i j).inner_const (𝕜 := ℝ) (A (V i j))
    simpa only [real_inner_smul_left] using m
  simp only [action, show average k (fun _ => 1) g = ∫ z, g z ∂momentLaw E k by simp [average]]
  congr 1
  simp only [angular,map_sum,map_smul,inner_sum,real_inner_smul_right]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => each i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => each i j)]
  exact Finset.sum_congr rfl fun j _ =>
    (average_pair p (probe_measurable i j) (probe_bound i j) h _).symm

variable {radii : ℕ → ℝ} {W : ℕ → VectorField E}
    {U V : LocalField E} {Z : ℕ → LocalField E}

/-- Extend weak convergence of the finitely many stress moments to a
sequence of comparison tests converging in H¹, jointly with the horizon. -/
theorem action_limit (p : Profile E k) (C A : X →L[ℝ] X) (h : localSpace Ω U)
    (lim : Tendsto W atTop (𝓝 (values U)))
    (hr : ∀ j, radii j ∈ Ioc (0:ℝ) 1) (shrinks : Tendsto radii atTop (𝓝 0))
    (adm : ∀ j, MemLp (strain (W j) (radii j)) 2 (momentLaw E k))
    {B : ℝ} (bd : ∀ j, (∫ z, ‖strain (W j) (radii j) z‖ ^ 2 ∂momentLaw E k) ≤ B)
    (hv : localSpace Ω V) (hz : ∀ j, localSpace Ω (Z j)) (lz : Tendsto Z atTop (𝓝 V)) :
    Tendsto (fun j => action k C A (strain (W j) (radii j))
      (strain (values (Z j)) (radii j))) atTop
      (𝓝 (action k C A (angular (tensor U)) (angular (tensor V)))) := by
  let G := fun j => strain (W j) (radii j)
  let H := fun j => strain (values (Z j)) (radii j)
  let T := angular (tensor V)
  have main : Tendsto (fun j => action k C A (G j) T) atTop
      (𝓝 (action k C A (angular (tensor U)) T)) := by
    unfold G T
    simp_rw [fun j => action_angular p C A (tensor V) (adm j),
      action_angular p C A (tensor V) (angular_mem p (tensor U))]
    exact (average_limit p measurable_const (fun _ => by simp) h lim hr shrinks adm bd _).add
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        average_limit p (probe_measurable i j) (probe_bound i j) h lim hr shrinks adm bd _)
  have err : Tendsto (fun j => size k (H j - T)) atTop (𝓝 0) := by
    have a := (strain_L2 p hv hz lz hr shrinks).sqrt
    rw [Real.sqrt_zero] at a
    exact a
  let M := ((finrank ℝ E : ℝ) * ‖C‖ + ‖A‖) * Real.sqrt B
  have diff : Tendsto (fun j => action k C A (G j) (H j - T)) atTop (𝓝 0) := by
    have t := err.const_mul M
    rw [mul_zero] at t
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ t
    intro j
    rw [Real.norm_eq_abs]
    have h' := (strain_mem p (hz j) (hr j)).sub (angular_mem p (tensor V))
    refine (action_bound p C A (adm j) h').trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (bd j)) (by positivity))
      (Real.sqrt_nonneg _)
  have t := diff.add main
  rw [zero_add] at t
  apply t.congr
  intro j
  rw [action_sub p _ _ (adm j) (strain_mem p (hz j) (hr j)) (angular_mem p (tensor V)),
    sub_add_cancel]

#print axioms action_limit

end

end Elastic

end NonLocalLib.Application.N2
