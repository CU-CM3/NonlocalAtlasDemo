module

public import NonLocalLib.Application.P20Average
public import NonLocalLib.Application.P12Semidiscrete
public import NonLocalLib.Application.P20Energy
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P20.State

open NonLocalLib.Application.P12.Cohesion

/-!
# P20 · The translated-sample estimate

On a uniform grid, shifting every center by the same vector selects the
same cell-index offset. Consequently the sampled values are a translate
of the piecewise constant extension. We state this geometric condition
without assuming point evaluation is bounded on the ambient L² space.
-/

variable {d : ℕ} {D : Set (Space d)} {u v : P20.Field D}
    {w r s : Space d → Space d} {A : ℝ}

structure Representative (u : P20.Field D) (w : Space d → Space d) : Prop where
  meas : Measurable w
  bdd : Hydro.Bounded w
  eq : w =ᵐ[volume.restrict D] ⇑u
  zero : ∀ x, x ∉ D → w x = 0

def Grid (s w : Space d → Space d) : Prop :=
  ∀ z, ∃ h, ∀ x, w (s x + z) = w (x + h)

theorem Representative.sub (a : Representative u w) (b : Representative v r) :
    Representative (u-v) (w-r) := by
  refine ⟨a.meas.sub b.meas,?_,?_,fun x h => by simp [a.zero x h,b.zero x h]⟩
  · obtain ⟨B,l⟩ := a.bdd
    obtain ⟨C,m⟩ := b.bdd
    exact ⟨B+C,fun x => (norm_sub_le _ _).trans (add_le_add (l x) (m x))⟩
  filter_upwards [a.eq,b.eq,Lp.coeFn_sub u v] with x hx hy he
  rw [he,Pi.sub_apply,hx,hy]
  rfl

theorem Representative.shifted (a : Representative u w) (hD : MeasurableSet D)
    (z : Space d) : Budget (volume.restrict D) (fun x => w (x+z)) ‖u‖ := by
  have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have e : (fun x => ‖w x‖^2) = D.indicator (fun x => ‖w x‖^2) := by
    funext x
    by_cases h : x ∈ D <;> simp [h,a.zero]
  have h : (fun x => ‖w x‖^2) =ᵐ[volume.restrict D] fun x => ‖u x‖^2 :=
    a.eq.mono (fun x hx => congrArg (fun y => ‖y‖^2) hx)
  have j : Integrable (fun x => ‖w x‖^2) := by
    rw [e,integrable_indicator_iff hD]
    exact i.congr h.symm
  apply Budget.of_square (a.meas.comp (measurable_id.add measurable_const))
    (norm_nonneg _) (j.comp_add_right _).integrableOn
  refine (setIntegral_le_integral (j.comp_add_right z) (Eventually.of_forall
    fun _ => sq_nonneg _)).trans_eq ?_
  rw [integral_add_right_eq_self (fun x => ‖w x‖^2) z,e,integral_indicator hD,
    integral_congr_ae h,← real_inner_self_eq_norm_sq u,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

def Shifts (D : Set (Space d)) (s w : Space d → Space d) (A : ℝ) :=
  ∀ z, Budget (volume.restrict D) (fun x => w (s x + z)) A

theorem Representative.samples (a : Representative u w) (hD : MeasurableSet D) (b : Grid s w) :
    Shifts D s w ‖u‖ := by
  intro z
  obtain ⟨h,e⟩ := b z
  simp_rw [e]
  exact a.shifted hD h

theorem Representative.all (a : Representative u w) (hD : MeasurableSet D) :
    Shifts D id w ‖u‖ := a.shifted hD

theorem Shifts.origin (b : Shifts D s w A) :
    Budget (volume.restrict D) (fun x => w (s x)) A := by simpa using b 0

theorem Shifts.shift (b : Shifts D s w A) (z : Space d) :
    Shifts D (fun x => s x + z) w A := by
  intro r
  simp_rw [add_assoc]
  exact b _

namespace Hydro

variable (k : Hydro d)

theorem stateMeas (m : Measurable w) : Measurable (k.state w) := by
  let _ := k.finite
  exact (k.stretch_meas m).stronglyMeasurable.integral_prod_right.measurable

theorem stateL2 (m : Measurable w) (p : Measurable s) (b : Shifts D s w A) :
    Budget (volume.restrict D) (fun x => k.state w (s x)) (k.mass * (A+A)) := by
  let _ := k.finite
  apply Budget.average (ν := k.μ) (fun x => k.stretch w (s x))
    ((k.stretch_meas m).comp ((p.comp measurable_fst).prodMk measurable_snd))
    (add_nonneg b.origin.nonneg b.origin.nonneg)
  intro ξ
  refine (b (k.offset ξ)).add b.origin (.of_forall fun x => ?_)
  rw [stretch,Real.norm_eq_abs,abs_mul,abs_of_nonneg (k.unit _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (k.unit _).2).trans
    ((projected _ _).trans (norm_sub_le _ _))

theorem state_sub (a : Representative u w) (b : Representative v r) (x : Space d) :
    k.state (w-r) x = k.state w x - k.state r x := by
  simp only [state,← integral_sub (k.stretch_int a.meas a.bdd x)
    (k.stretch_int b.meas b.bdd x)]
  apply integral_congr_ae
  refine .of_forall fun ξ => ?_
  simp only [stretch,Pi.sub_apply,sub_sub_sub_comm (w _) (r _),inner_sub_right,mul_sub]

theorem termMeas (m : Measurable w) : Measurable (Function.uncurry (k.term w)) := by
  have h : LipschitzWith ⟨k.Lg,k.lg⟩ k.G := LipschitzWith.of_dist_le_mul
    fun a b => by simpa only [Real.dist_eq] using! k.law a b
  have p : Measurable (@Prod.fst (Space d) (Space d)) := measurable_fst
  have z := p.add (k.offset_meas.comp measurable_snd)
  have j := h.continuous.measurable.comp (k.stateMeas m)
  exact ((k.meas.comp p).mul (k.meas.comp z) |>.mul
    ((j.comp z).add (j.comp p))).smul (unit_meas.comp measurable_snd)

theorem term_norm (x ξ : Space d) :
    ‖k.term w x ξ‖ ≤ ‖k.G (k.state w (x+k.offset ξ))‖ + ‖k.G (k.state w x)‖ := by
  rw [term,norm_smul,norm_mul,Real.norm_of_nonneg (k.product_bound _ _).1]
  exact (mul_le_of_le_one_right
    (mul_nonneg (k.product_bound _ _).1 (norm_nonneg _)) (unit_le ξ)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (k.product_bound _ _).2).trans
      (norm_add_le _ _))

theorem G_bound (a : ℝ) : ‖k.G a‖ ≤ k.Lg * ‖a‖ := by
  simpa only [Real.norm_eq_abs,k.origin,sub_zero] using k.law a 0

theorem G_budget (m : Measurable w) (p : Measurable s) (b : Shifts D s w A) :
    Budget (volume.restrict D) (fun x => k.G (k.state w (s x)))
      (k.Lg * (k.mass * (A+A))) :=
  (k.stateL2 m p b).scale k.lg (.of_forall fun _ => k.G_bound _)

def loadFactor := 4 * k.Lg * k.mass^2

theorem loadFactor_pos : 0 ≤ k.loadFactor :=
  mul_nonneg (mul_nonneg (by norm_num) k.lg) (sq_nonneg _)

theorem volumeL2 (m : Measurable w) (p : Measurable s) (b : Shifts D s w A) :
    Budget (volume.restrict D) (fun x => k.volumeForce w (s x))
      (k.loadFactor / k.ε^2 * A) := by
  let _ := k.finite
  let M := k.Lg * (k.mass * (A+A))
  have g := k.G_budget m p b
  have c : Budget (volume.restrict D) (fun x => ∫ ξ, k.term w (s x) ξ ∂k.μ)
      (k.mass * (M+M)) := by
    apply Budget.average (fun x => k.term w (s x))
      ((k.termMeas m).comp ((p.comp measurable_fst).prodMk measurable_snd))
      (add_nonneg g.nonneg g.nonneg)
    intro ξ
    exact (k.G_budget m (p.add measurable_const) (b.shift (k.offset ξ))).add g
      (.of_forall fun _ => k.term_norm _ _)
  have e : k.loadFactor / k.ε^2 * A = (k.ε^2)⁻¹ * (k.mass * (M+M)) := by
    unfold M loadFactor
    ring
  rw [e]
  refine c.scale (by positivity) (.of_forall fun x => ?_)
  rw [volumeForce,norm_smul_of_nonneg (by positivity : 0 ≤ (k.ε^2)⁻¹)]

variable [IsFiniteMeasure (volume.restrict D)]

def tensile (D : Set (Space d)) :=
  2 * k.C * k.halfMoment * Real.sqrt (volume.real D)

def hydro (D : Set (Space d)) (M : ℝ) :=
  2 * M * k.mass * Real.sqrt (volume.real D)

omit [IsFiniteMeasure (volume.restrict D)] in
theorem tensile_pos : 0 ≤ k.tensile D := by
  unfold tensile
  have := k.pos
  have := k.half_pos
  positivity

omit [IsFiniteMeasure (volume.restrict D)] in
theorem hydro_pos {M : ℝ} (p : 0 ≤ M) : 0 ≤ k.hydro D M := by
  unfold hydro
  have := k.mass_pos
  positivity

omit [IsFiniteMeasure (volume.restrict D)] in
theorem horizon (h : k.ε ≤ 1) : k.toLaw.rate D ≤ k.tensile D / k.ε^2 := by
  have r := k.radius
  have e : k.ε ≤ Real.sqrt k.ε := by
    apply (sq_le_sq₀ r.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt r.le,sq]
    exact mul_le_of_le_one_right r.le h
  exact div_le_div_of_nonneg_left k.tensile_pos (by positivity)
    (by rw [sq]; exact mul_le_mul_of_nonneg_left e r.le)

theorem tensileL2 (s w : Space d → Space d) :
    Budget (volume.restrict D) (fun x => k.toLaw.force w (s x)) (k.toLaw.rate D) := by
  let M := 2 * k.C * k.halfMoment / (k.ε * Real.sqrt k.ε)
  have r := k.radius
  have := k.pos
  have := k.half_pos
  have p : 0 ≤ M := by unfold M; positivity
  have e : k.toLaw.rate D = M * Real.sqrt ((volume.restrict D).real univ) := by
    simp only [Law.rate,Measure.real,Measure.restrict_apply_univ,M]
    ring
  rw [e]
  refine (Budget.constant p).mono (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg p]
  exact k.toLaw.force_bound _ _

theorem limited {M : ℝ} (p : 0 ≤ M) (h : ∀ r, |k.G r| ≤ M) (s w : Space d → Space d) :
    Budget (volume.restrict D) (fun x => k.volumeForce w (s x)) (k.hydro D M / k.ε^2) := by
  let _ := k.finite
  let R := (k.ε^2)⁻¹ * ((M+M)*k.mass)
  have := k.mass_pos
  have r : 0 ≤ R := by unfold R; positivity
  have e : k.hydro D M / k.ε^2 = R * Real.sqrt ((volume.restrict D).real univ) := by
    simp only [hydro,Measure.real,Measure.restrict_apply_univ,R]
    ring
  rw [e]
  refine (Budget.constant r).mono (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg r,volumeForce,norm_smul_of_nonneg (by positivity : 0 ≤ (k.ε^2)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply norm_integral_le_of_norm_le_const
  refine .of_forall fun ξ => (k.term_norm _ _).trans ?_
  simp only [Real.norm_eq_abs]
  exact add_le_add (h _) (h _)

theorem acceleration {a b : P20.Field D} {M : ℝ}
    (eq : ∀ᵐ x ∂volume.restrict D, a x - b x = k.response w (s x))
    (j : Budget (volume.restrict D) (fun x => k.volumeForce w (s x)) M) :
    ‖a-b‖ ≤ k.toLaw.rate D + M := by
  apply Budget.norm_le
  refine (k.tensileL2 s w).add j ?_
  filter_upwards [eq,Lp.coeFn_sub a b] with x hx he
  rw [he,Pi.sub_apply,hx,response]
  exact norm_add_le _ _

#print axioms acceleration
#print axioms volumeL2
#print axioms stateL2

end Hydro
end NonLocalLib.Application.P20.State
end
