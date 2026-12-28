module

public import NonLocalLib.Application.E8FifthReplacement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · Canonical positive profile on the original domain

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
Restore the original kernel at every point using the elliptic
identity. The profile is determined by its potential and is
independent of all null-set choices.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}

def canonical (μ : Measure X) (G : X → X → ℝ) (m : ℝ) (f : X → ℝ) (x : X) :=
  (potential μ G f x / (m-1))^(m⁻¹)

theorem Green.normalize (hk : Green μ G K) (hm : 1 < m) (hf : Box f M)
    (ha : 0 < ∫ y, f y ∂μ)
    (he : ∀ᵐ x ∂μ, potential μ G f x = (m-1)*f x^m) :
    PositiveProfile μ G m (canonical μ G m f) ∧ canonical μ G m f =ᵐ[μ] f := by
  have hp := sub_pos.mpr hm
  have hm₀ := zero_lt_one.trans hm
  have heq : canonical μ G m f =ᵐ[μ] f := by
    filter_upwards [he] with x hx
    rw [canonical,hx,mul_div_cancel_left₀ _ hp.ne',Real.rpow_rpow_inv (hf.val x).1 hm₀.ne']
  have hs (x : X) : 0 < canonical μ G m f x :=
    Real.rpow_pos_of_pos (div_pos (hk.strict hf ha x) hp) _
  have hme : Measurable (potential μ G f) := by
    have hj : Measurable (fun z : X × X => G z.1 z.2 * f z.2) :=
      hk.meas.mul (hf.meas.comp measurable_snd)
    exact (hj.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  refine ⟨⟨⟨(K*M/(m-1))^(m⁻¹),(hme.div_const _).pow_const _,
    fun x => ⟨(hs _).le,?_⟩⟩,hs,?_⟩,heq⟩
  · apply Real.rpow_le_rpow (div_pos (hk.strict hf ha x) hp).le _ (inv_nonneg.mpr hm₀.le)
    exact div_le_div_of_nonneg_right (hk.ceiling (hk.pair hf x)
      ((hf.val x).1.trans (hf.val x).2) (Eventually.of_forall fun y => (hf.val y).2)) hp.le
  intro x
  have hpot : potential μ G (canonical μ G m f) x = potential μ G f x := by
    apply integral_congr_ae
    filter_upwards [heq] with y hy
    simp only [hy]
  rw [hpot,canonical,Real.rpow_inv_rpow (div_pos (hk.strict hf ha x) hp).le hm₀.ne',
    mul_div_cancel₀ _ hp.ne']

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {E : Energy μ H}

theorem Strong.construct (hu : Strong E G m u) (hm : 1 < m) (hk : Green μ G K)
    (ha : Active μ u) :
    ∃ S, PositiveProfile μ G m S ∧
      ∀ ε > (0:ℝ), ∀ᶠ t in atTop, ∀ᵐ x ∂μ, |v m u t x - S x| < ε := by
  obtain ⟨R,h,ho⟩ := hu.representative hm ha
  have hk' := R.green hk
  have hb : BoundedOrbit m (limitHeight m K) (R.data u) :=
    ⟨ho,fun _ => h.bounded hm hk' ho⟩
  have he : ∀ᵐ x ∂μ, potential μ G (profile m (R.data u)) x =
      (m-1)*profile m (R.data u) x^m := by
    filter_upwards [R.same] with x hx
    have hh := h.steady hm hk' ho x
    rw [R.integral,hx] at hh
    exact hh
  obtain ⟨hp,hp'⟩ := hk.normalize hm hb.limit_box (hb.nonzero (R.active ha)) he
  refine ⟨_,hp,?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (h.uniform hm hk' ho) ε hε] with t ht
  filter_upwards [hp',R.slice u t] with x hx hy
  rw [hx,← Real.dist_eq,dist_comm]
  have hh := ht x
  unfold v at hh ⊢
  rwa [hy] at hh

#print axioms Green.normalize
#print axioms Strong.construct

end NonLocalLib.Application.E8Fifth
