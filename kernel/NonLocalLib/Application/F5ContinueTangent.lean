module

public import NonLocalLib.Application.F5RoundTwo
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The classical graph in F5, Section 6.1

We normalize a polynomial average of the graph area by the tangent-plane
integral. The Jacobian and the determinant of the radial stretch along
the gradient cancel, so the density constant is independent of the slope.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Graph
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal
variable {n : ℕ}
local notation "X" => Space n

/-- Area factor of a scalar graph at gradient p. -/
def jac (p : X) : ℝ := Real.sqrt (1+‖p‖^2)

theorem jac_pos (p : X) : 0 < jac p := by unfold jac; positivity

theorem jac_sq (p : X) : jac p ^ 2 = 1+‖p‖^2 :=
  Real.sq_sqrt (by positivity)

theorem jac_ge_one (p : X) : 1 ≤ jac p := by
  nlinarith [jac_sq p,jac_pos p,sq_nonneg ‖p‖]

theorem jac_ge_norm (p : X) : ‖p‖ ≤ jac p := by
  nlinarith [jac_sq p,jac_pos p,norm_nonneg p]

theorem jac_cont : Continuous (jac : X → ℝ) := by unfold jac; fun_prop

def ray (p : X) : ℝ →ₗ[ℝ] X :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight ((jac p + 1)⁻¹ • p)

def tilt (p : X) : X →ₗ[ℝ] X :=
  LinearMap.id + (ray p).comp (innerSL ℝ p).toLinearMap

theorem tilt_det (p : X) : LinearMap.det (tilt p) = jac p := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let c := Module.Basis.singleton Unit ℝ
  have hp := jac_pos p
  have he : ((innerSL ℝ p).toLinearMap.comp (ray p)) = (jac p - 1) • LinearMap.id := by
    apply LinearMap.ext
    intro t
    change ⟪p,t • (jac p + 1)⁻¹ • p⟫ = (jac p - 1) * t
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    rw [show ‖p‖^2 = (jac p - 1) * (jac p + 1) by nlinarith [jac_sq p]]
    field_simp
  rw [← LinearMap.det_toMatrix b,tilt,map_add,LinearMap.toMatrix_id,LinearMap.toMatrix_comp _ c,
    Matrix.det_one_add_mul_comm,← LinearMap.toMatrix_comp,he]
  simp [Matrix.det_unique]

theorem tilt_norm (p z : X) : ‖tilt p z‖^2 = ‖z‖^2 + ⟪p,z⟫^2 := by
  have hp := jac_pos p
  change ‖z + ⟪p,z⟫ • (jac p + 1)⁻¹ • p‖^2 = _
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_smul_right,real_inner_comm z p,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,
    show ‖p‖^2 = (jac p - 1) * (jac p + 1) by nlinarith [jac_sq p]]
  field_simp
  ring

/-- Squared extrinsic distance from the point above x. -/
def gap (v : X → ℝ) (x z : X) : ℝ := ‖z-x‖^2 + (v z - v x)^2

/-- The positive part is squared when used as a C¹ test. -/
def cap (R d : ℝ) : ℝ := max (R^2 - d) 0

def weight (v : X → ℝ) (x : X) (R : ℝ) (z : X) : ℝ :=
  cap R (gap v x z) ^ 2

def base (n : ℕ) : ℝ := ∫ z : Space n, cap 1 (‖z‖^2) ^ 2

theorem cap_nn (R d : ℝ) : 0 ≤ cap R d := le_max_right _ _

theorem cap_vanish {R d : ℝ} (h : R^2 ≤ d) : cap R d = 0 :=
  max_eq_right (sub_nonpos.mpr h)

theorem cap_decr {R d e : ℝ} (h : d ≤ e) : cap R e ≤ cap R d :=
  max_le_max (sub_le_sub_left h _) le_rfl

theorem cap_cut (v : X → ℝ) (x z : X) {R : ℝ} (hR : 0 ≤ R) (h : R ≤ ‖z-x‖) :
    cap R (gap v x z) = 0 :=
  cap_vanish ((pow_le_pow_left₀ hR h 2).trans (le_add_of_nonneg_right (sq_nonneg _)))

theorem diskSupport {x : X} {R : ℝ} {f : X → ℝ}
    (h : ∀ z, R ≤ ‖z-x‖ → f z = 0) : HasCompactSupport f := by
  apply HasCompactSupport.intro (isCompact_closedBall x R)
  intro z hz
  exact h z (le_of_not_ge (by simpa only [mem_closedBall,dist_eq_norm] using hz))

theorem cap_cont : Continuous (fun z : ℝ × ℝ => cap z.1 z.2) := by
  unfold cap; fun_prop

theorem base_pos (n : ℕ) : 0 < base n := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x:=0) ?_ ?_
    (fun _ => sq_nonneg _) ?_
  · unfold cap; fun_prop
  · refine diskSupport (x:=0) (R:=1) fun z hz => ?_
    rw [sub_zero] at hz
    rw [cap_vanish (pow_le_pow_left₀ zero_le_one hz 2), zero_pow (by decide : 2 ≠ 0)]
  · norm_num [cap]

theorem integral_tilt (p : X) :
    (∫ z : X, cap 1 (‖z‖^2+⟪p,z⟫^2)^2) = (jac p)⁻¹ * base n := by
  let f : X → ℝ := fun z => cap 1 (‖z‖^2)^2
  have hc : Continuous f := by unfold f cap; fun_prop
  have hm : Measurable (tilt p) := (tilt p).continuous_of_finiteDimensional.measurable
  have hd : LinearMap.det (tilt p) ≠ 0 := by rw [tilt_det]; exact (jac_pos p).ne'
  have h := integral_map (μ:=volume) hm.aemeasurable hc.aestronglyMeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd,integral_smul_measure,
    tilt_det,ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (inv_pos.mpr (jac_pos p)),
    smul_eq_mul] at h
  simpa only [f,tilt_norm,base] using h.symm

variable {x : Space n} {R : ℝ} {v u : Space n → ℝ} {g : Space n → Space n}

def zoom (v u : X → ℝ) (x : X) (R : ℝ) (z : X) : ℝ :=
  cap 1 (‖z‖^2 + (R⁻¹ * (v (x + R • z) - v x))^2)^2 * u (x + R • z)

theorem rescale (v u : X → ℝ) (x : X) (hr : 0 < R) :
    (∫ z, weight v x R z * u z) / R^(n+4) = ∫ z, zoom v u x R z := by
  let f := fun z => weight v x R z * u z
  have h := volume.integral_comp_smul_of_nonneg (fun z => f (x+z)) R (hR:=hr.le)
  rw [integral_add_left_eq_self,smul_eq_mul,show Module.finrank ℝ X = n by simp [Space]] at h
  have eq (z : X) : f (x + R • z) = R^4 * zoom v u x R z := by
    have e : cap R (gap v x (x + R • z)) =
        R^2 * cap 1 (‖z‖^2+(R⁻¹ * (v (x+R • z)-v x))^2) := by
      rw [gap,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,cap,cap,
        mul_max_of_nonneg _ _ (sq_nonneg R),mul_zero]
      congr 1
      field_simp
    unfold f weight zoom
    rw [e]; ring
  simp only [eq,integral_const_mul] at h
  change (∫ z, f z) / R^(n+4) = _
  rw [pow_add]
  field_simp at h ⊢
  linarith

theorem planar (x : X) (hr : 0 < R) :
    (∫ z, cap R (‖z-x‖^2)^2) = R^(n+4) * base n := by
  have h := rescale (fun _ => 0) (fun _ => 1) x hr
  simp only [weight,gap,zoom,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
    mul_one,div_eq_iff (by positivity : R^(n+4) ≠ 0)] at h
  rw [mul_comm]
  exact h

theorem zoom_bound (v : X → ℝ) (hu : Continuous u) (x : X) :
    ∃ B : X → ℝ, Integrable B ∧ ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᵐ z ∂volume,
      ‖zoom v u x R z‖ ≤ B z := by
  have hbound : ∃ M, ∀ z ∈ closedBall x (1:ℝ), ‖u z‖ ≤ M :=
    (isCompact_closedBall x 1).exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨M,hM⟩ := hbound
  refine ⟨(closedBall (0:X) 1).indicator (fun _ => M),
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (C:=M) measure_closedBall_lt_top.ne),?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with R hR hR₁
  have hr : 0 < R := hR
  filter_upwards with z
  by_cases hz : z ∈ closedBall (0:X) 1
  · rw [indicator_of_mem hz,zoom,norm_mul]
    have hm : x + R • z ∈ closedBall x 1 := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hz)).trans hR₁.le
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hM _ hm)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_one₀ (cap_nn _ _)
    exact max_le (by nlinarith [sq_nonneg ‖z‖,sq_nonneg (R⁻¹*(v (x+R • z)-v x))])
      zero_le_one
  rw [indicator_of_notMem hz,zoom,cap_vanish,zero_pow (by decide : 2 ≠ 0),zero_mul,norm_zero]
  exact (pow_le_pow_left₀ zero_le_one (le_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)) 2).trans
    (le_add_of_nonneg_right (sq_nonneg _))

/-- The normalized graph average tends to its tangent-plane value at x.
The calculation includes the area density of the tilted graph. -/
theorem density (hv : Continuous v) (hg : Continuous g) (hu : Continuous u)
    (hd : HasFDerivAt v (innerSL ℝ (g x)) x) :
    Tendsto (fun R => (∫ z, weight v x R z * (u z * jac (g z))) / R^(n+4))
      (𝓝[>] (0:ℝ)) (𝓝 (base n * u x)) := by
  let b := fun z => u z * jac (g z)
  have cb : Continuous b := hu.mul (jac_cont.comp hg)
  let f := fun z : X => cap 1 (‖z‖^2 + ⟪g x,z⟫^2)^2 * b x
  have eq : (∫ z, f z) = base n * u x := by
    unfold f
    rw [integral_mul_const]
    rw [integral_tilt]
    unfold b
    have hp := jac_pos (g x)
    field_simp
  rw [← eq]
  obtain ⟨B,hB,hb⟩ := zoom_bound v cb x
  have h : Tendsto (fun R => ∫ z, zoom v b x R z) (𝓝[>] (0:ℝ)) (𝓝 (∫ z, f z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (l:=𝓝[>] (0:ℝ)) (F:=zoom v b x) (f:=f) B ?_ hb hB ?_
    · filter_upwards with R
      apply Continuous.aestronglyMeasurable
      unfold zoom cap; fun_prop
    filter_upwards with z
    have h₁ : Tendsto (fun t : ℝ => t⁻¹ * (v (x+t • z)-v x)) (𝓝[>] 0) (𝓝 ⟪g x,z⟫) :=
      (hd.hasLineDerivAt z).tendsto_slope_zero_right
    have h₂ : Tendsto (fun t : ℝ => x + t • z) (𝓝[>] 0) (𝓝 x) := by
      simpa using ((tendsto_id'.mpr (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).smul_const z).const_add x
    have h₃ := (h₁.pow 2).const_add (‖z‖^2)
    exact (((h₃.const_sub (1^2:ℝ)).max tendsto_const_nhds).pow 2).mul ((cb.tendsto x).comp h₂)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hr
  exact (rescale v b x hr).symm

#print axioms density

end NonLocalLib.Application.F5.Graph
