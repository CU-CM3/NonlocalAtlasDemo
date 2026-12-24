module

public import NonLocalLib.Application.B7Principle
public import NonLocalLib.Application.B7Compact
public import NonLocalLib.Kernel.Lifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · The scalar inhomogeneous Dirichlet problem

A compact mass shift and the maximum principle give invertibility.
Estimate the solution directly from the weak identity to retain the
dependence in (4.8) without an inverse-operator constant.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7Fredholm
open MeasureTheory Set Filter Topology NonLocalLib.Application.B7Levels NonLocalLib.Application.B7Cancellation
open NonLocalLib.Application.C7Graph NonLocalLib.Application.C7Comparison NonLocalLib.Application.C7Forms NonLocalLib.Application.C7Lifting
open NonLocalLib.Application.B7Graph NonLocalLib.Application.B7Exterior
open NonLocalLib.Kernel.Lifting NonLocalLib.Kernel.Variational
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k a : E × E → ℝ} {α c D q : ℝ} {g : E → ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

def β (D : ℝ) := D^2 + 1/2

def constant (D : ℝ) := 68 + 128*(1+D)^2 + 32*β D

private theorem bound {x y p r F m n e : ℝ} (D : ℝ)
    (h₀ : 1/4*x^2 - β D * r^2 ≤ F*x + (1+D)*p*x)
    (h₁ : r^2 ≤ 2*m+2*n) (h₂ : p^2 ≤ 2*e)
    (h₃ : 0 ≤ y) (h₄ : y ≤ x+p) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    y^2 ≤ constant D * (F^2+m+e+n) := by
  have hp : 0 ≤ e := by nlinarith [sq_nonneg p]
  have hb : 0 ≤ β D := by unfold β; positivity
  have H : x^2 ≤ 32*F^2+32*(1+D)^2*p^2+8*β D*r^2 := by
    nlinarith only [h₀,sq_nonneg (x-8*F),sq_nonneg (x-8*(1+D)*p)]
  have hy : y^2 ≤ 2*x^2+2*p^2 :=
    (pow_le_pow_left₀ h₃ h₄ 2).trans (by nlinarith [sq_nonneg (x-p)])
  have h : y^2 ≤ 64*F^2+(4+128*(1+D)^2)*e+32*β D*(m+n) := by
    nlinarith only [hy,H,h₂,mul_le_mul_of_nonneg_left h₁ hb,
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg (1+D))]
  unfold constant
  nlinarith only [h,hp,hm,hn,sq_nonneg F,
    mul_nonneg (sq_nonneg (1+D)) (show 0 ≤ F^2+m+n by positivity),
    mul_nonneg hb (show 0 ≤ F^2+e by positivity)]

private theorem bij (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (h : Bounds Ω k a α c D q) :
    Function.Bijective (form h.comparison) := by
  let d := model Ω k a
  let M := (β D • pivotLoad d.state).comp d.state
  have hM : IsCompactOperator M := (B7Compact.compact hΩ hb h).clm_comp (β D • pivotLoad d.state)
  have hc : IsCoercive (form h.comparison + M) := by
    refine ⟨1/4,by norm_num,fun v => ?_⟩
    change 1/4 * ‖v‖ * ‖v‖ ≤ form h.comparison v v + β D * ⟪d.state v,d.state v⟫
    rw [real_inner_self_eq_norm_sq,mul_assoc,← sq]
    refine sub_le_iff_le_add.mp ?_
    simpa only [β,one_mul] using lower h.comparison v
  exact bijective_of_compact_shift _ _ hc hM (B7Principle.homogeneous hΩ h)

omit [Nontrivial E] in
private theorem load (h : Bounds Ω k a α c D q) (p : Y) (v : (model Ω k a).space) :
    |evaluate h.comparison (p,p) v| ≤ (1+D)*‖p‖*‖v‖ := by
  let d := model Ω k a
  change |(1/2:ℝ)*⟪p,d.field v⟫ + ⟪p,projection h.comparison (d.state v)⟫| ≤ _
  rw [add_mul,add_mul,one_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (field_le v) (norm_nonneg _)))
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_comm D, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((projection_bound h.comparison _).trans
    (mul_le_mul_of_nonneg_left (state_le v) h.square)) (norm_nonneg _)

omit [Nontrivial E] in
private theorem equation_iff (h : Bounds Ω k a α c D q) {p : Y}
    (hp : encoded (model Ω k a) g (p,p)) (f : StrongDual ℝ (model Ω k a).space)
    (v : (model Ω k a).space) :
    (∀ w, equation Ω k a (fun x => g x + (model Ω k a).state v x) w = f w) ↔
    form h.comparison v = f - evaluate h.comparison (p,p) := by
  have he := encoded_add hp (pair_encoded h.comparison v)
  have hr : evaluate h.comparison (pair h.comparison v) = form h.comparison v := by
    ext w
    rw [form_apply]
    rfl
  rw [eq_sub_iff_add_eq,add_comm,← hr,← map_add]
  constructor
  · intro H
    ext w
    exact (evaluate_eq h he w).trans (H w)
  intro H w
  rw [← evaluate_eq h he w, H]

omit [Nontrivial E] in
private theorem a_priori (hΩ : MeasurableSet Ω) (h : Bounds Ω k a α c D q)
    (hg : admissible Ω k g) (p : Y) (hp : encoded (model Ω k a) g (p,p))
    (hp' : ‖p‖^2 ≤ 2*localEnergy Ω k g) (f : StrongDual ℝ (model Ω k a).space)
    (v : (model Ω k a).space)
    (hv : form h.comparison v = f - evaluate h.comparison (p,p)) :
    let u := fun x => g x + (model Ω k a).state v x
    admissible Ω k u ∧ localEnergy Ω k u ≤
      constant D * (‖f‖^2 + localMass Ω g + localEnergy Ω k g + localMass Ω u) := by
  intro u
  let d := model Ω k a
  have hu : Measurable u := hg.1.add (Lp.stronglyMeasurable _).measurable
  obtain ⟨hi,h₁⟩ := state_mass hΩ hg v
  obtain ⟨hj,h₂⟩ := restrict_energy hΩ h hu (encoded_add hp (pair_encoded h.comparison v))
  refine ⟨⟨hu,hi,hj⟩,h₂.trans ?_⟩
  have h₀ : 1/4 * ‖v‖^2 - β D * ‖d.state v‖^2 ≤ ‖f‖*‖v‖ + (1+D)*‖p‖*‖v‖ := by
    have h₃ := lower h.comparison v
    rw [one_mul,hv] at h₃
    change 1/4 * ‖v‖^2 - β D * ‖d.state v‖^2 ≤ f v - evaluate h.comparison (p,p) v at h₃
    have h₄ : |f v| ≤ ‖f‖*‖v‖ := by rw [← Real.norm_eq_abs]; exact f.le_opNorm _
    exact h₃.trans (sub_le_iff_le_add.mpr (by
      linarith only [(abs_le.mp h₄).2,(abs_le.mp (load h p v)).1]))
  change ‖p+d.field v‖^2 ≤ _
  refine bound D h₀ h₁ hp' (norm_nonneg _) ?_
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add le_rfl (field_le v)).trans_eq (add_comm _ _))

-- claim: B7-t4-4@1
/-- Theorem 4.4, p. 20. The unknown is the zero-exterior correction
v to the given exterior lifting g. The estimate uses Ω×ℝᵈ energy and
retains the solution L² norm on the right, as in (4.8). -/
theorem dirichlet (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (h : Bounds Ω k a α c D q) (hg : admissible Ω k g)
    (f : StrongDual ℝ (model Ω k a).space) :
    (∃! v : (model Ω k a).space, ∀ w,
      equation Ω k a (fun x => g x + (model Ω k a).state v x) w = f w) ∧
    ∀ v : (model Ω k a).space,
      let u := fun x => g x + (model Ω k a).state v x
      (∀ w, equation Ω k a u w = f w) →
        admissible Ω k u ∧ (∀ᵐ x ∂volume, x ∉ Ω → u x = g x) ∧
        localEnergy Ω k u ≤ constant D *
          (‖f‖^2 + localMass Ω g + localEnergy Ω k g + localMass Ω u) := by
  obtain ⟨p,hp,hp'⟩ := extend hΩ h hg
  have H := bij hΩ hb h
  constructor
  · obtain ⟨v,hv⟩ := H.2 (f - evaluate h.comparison (p,p))
    refine ⟨v,(equation_iff h hp f v).mpr hv,fun w hw => ?_⟩
    exact H.1 (((equation_iff h hp f w).mp hw).trans hv.symm)
  intro v u hv
  obtain ⟨hu,hb⟩ := a_priori hΩ h hg p hp hp' f v ((equation_iff h hp f v).mp hv)
  refine ⟨hu,?_,hb⟩
  filter_upwards [(model Ω k a).outside v] with x hx
  intro he
  simp only [u,hx he,add_zero]

#print axioms dirichlet

end NonLocalLib.Application.B7Fredholm
