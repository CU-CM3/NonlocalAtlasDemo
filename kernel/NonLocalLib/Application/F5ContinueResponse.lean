module

public import NonLocalLib.Application.F5ContinueDivergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A local competitor test for classical perimeter

A smooth correction to every test field of the enlarged set gives
a bound on its perimeter. The cutoffs only have to converge on the
added set, so a level-set boundary of positive measure causes no problem.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {E A Ω : Set (Space n)} {e x : Space n}
  {V W : Space n → Space n} {f : Space n → ℝ} {P c : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

structure Response (b : OrthonormalBasis (Fin n) ℝ X) (Ω E A : Set X)
    (c : ℝ) (V : X → X) where
  w : ℕ → X → X
  cutoff : ℕ → X → ℝ
  smooth : ∀ i, ContDiff ℝ 1 (w i)
  compact : ∀ i, HasCompactSupport (w i)
  field : ∀ i, Field Ω (V + w i)
  meas : ∀ i, Measurable (cutoff i)
  bound : ∀ i y, |cutoff i y| ≤ 1
  limit : ∀ y ∈ A, Tendsto (fun i => cutoff i y) atTop (𝓝 1)
  cost : ∀ i y, y ∉ E → div b (w i) y ≤ A.indicator (fun z => cutoff i z * (c - div b V z)) y

theorem correction (he : MeasurableSet E) (hP : Bounds b Ω E P)
    (hV : Field Ω V) (hW : ContDiff ℝ 1 W) (hc : HasCompactSupport W)
    (hh : Field Ω (V+W)) :
    (∫ x in E, div b V x) ≤ P + ∫ x in Eᶜ, div b W x := by
  have h := hP _ hh
  have heq : div b (V+W) = fun x => div b V x + div b W x :=
    funext fun _ => div_sum b (hV.smooth.differentiable one_ne_zero _)
      (hW.differentiable one_ne_zero _)
  have hi := int_div b hW hc
  rw [heq,integral_add (int_div b hV.smooth hV.compact).integrableOn hi.integrableOn] at h
  have h₀ := integral_add_compl he hi
  rw [div_zero b hW hc] at h₀
  linarith

theorem cutoff_integral {u : ℕ → X → ℝ} {g : X → ℝ}
    (hm : ∀ i, Measurable (u i)) (hb : ∀ i y, |u i y| ≤ 1)
    (hl : ∀ y ∈ A, Tendsto (fun i => u i y) atTop (𝓝 1))
    (ha : MeasurableSet A) (hi : IntegrableOn g A vol) :
    Tendsto (fun i => ∫ y in A, u i y * g y) atTop (𝓝 (∫ y in A, g y)) := by
  apply tendsto_integral_of_dominated_convergence (fun y => |g y|) _ hi.abs _
  · filter_upwards [ae_restrict_mem ha] with y hy
    simpa using (hl y hy).mul_const (g y)
  · exact fun i => (hm i).aestronglyMeasurable.mul hi.aestronglyMeasurable
  intro i
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb i y)

theorem enlarging_bound (he : MeasurableSet E) (ha : MeasurableSet A) (hf : vol A ≠ ⊤)
    (has : A ⊆ Eᶜ) (hP : Bounds b Ω E P) (hV : Field Ω V)
    (h : Response b Ω E A c V) :
    (∫ x in E ∪ A, div b V x) ≤ P + (vol).real A * c := by
  have hi := int_div b hV.smooth hV.compact
  have hconst : IntegrableOn (fun _ => c) A vol := integrableOn_const hf
  have hg : IntegrableOn (fun y => c - div b V y) A vol := hconst.sub hi.integrableOn
  have hu (i : ℕ) : IntegrableOn (fun y => h.cutoff i y * (c - div b V y)) A vol := by
    refine hg.abs.mono' ((h.meas i).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (h.bound i y)
  have h₁ : (∫ x in E, div b V x) ≤ P + ∫ x in A, c - div b V x := by
    apply ge_of_tendsto ((cutoff_integral h.meas h.bound h.limit ha hg).const_add P)
    refine Eventually.of_forall fun i =>
      (correction he hP hV (h.smooth i) (h.compact i) (h.field i)).trans (add_le_add le_rfl ?_)
    have h₂ := integral_mono_ae (int_div b (h.smooth i) (h.compact i)).integrableOn
      ((hu i).integrable_indicator ha).integrableOn (μ:=(vol).restrict Eᶜ)
      ((ae_restrict_mem he.compl).mono fun y hy => h.cost i y hy)
    rwa [setIntegral_indicator ha,inter_eq_self_of_subset_right has] at h₂
  rw [integral_sub hconst hi.integrableOn,setIntegral_const,smul_eq_mul] at h₁
  rw [setIntegral_union (disjoint_left.mpr fun _ hx hy => has hy hx) ha
    hi.integrableOn hi.integrableOn]
  linarith

theorem no_response (he : MeasurableSet E) (hm : Minimal b Ω E) (ha : MeasurableSet A)
    (hA : 0 < vol A) (has : A ⊆ Eᶜ) {K : Set X} (hK : IsCompact K)
    (hsub : K ⊆ Ω) (hA' : A ⊆ K) (hc : c < 0)
    (h : ∀ V, Field Ω V → Response b Ω E A c V) : False := by
  obtain ⟨P,hP,hmin⟩ := hm
  have hf : vol A ≠ ⊤ := ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hA')
  have hh : Bounds b Ω (E ∪ A) (P + (vol).real A * c) :=
    fun V hv => enlarging_bound he ha hf has hP hv (h V hv)
  have heq (x : X) (hx : x ∉ K) : x ∈ E ∪ A ↔ x ∈ E := by
    exact ⟨fun hi => hi.resolve_right (fun h => hx (hA' h)),Or.inl⟩
  have h₁ := hmin _ (he.union ha) ⟨K,hK,hsub,heq⟩ _ hh
  have h₂ : 0 < (vol).real A := ENNReal.toReal_pos hA.ne' hf
  exact (mul_neg_of_pos_of_neg h₂ hc).not_ge (by linarith)

#print axioms no_response

end NonLocalLib.Application.F5.ClassicalArea
