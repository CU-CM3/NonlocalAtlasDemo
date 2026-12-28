module

public import NonLocalLib.Kernel.SliceUpperMean
public import NonLocalLib.Kernel.SliceUpperHits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The full one-dimensional upper estimate including an exit bond -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}


open scoped Classical

def tax (b h : ℝ) (S : Finset ℝ) := (hits S h).indicator (fun _ => b/h)

theorem tax_mass (S : Finset ℝ) (hb : 0 < b) (hh : 0 < h) :
    Integrable (tax b h S) ∧ (∫ x, tax b h S x) ≤ b*S.card := by
  have ht := hits_cost S h
  have hf := ht.trans_lt ENNReal.ofReal_lt_top
  have hq := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne ht
  rw [ENNReal.toReal_ofReal (by positivity)] at hq
  change volume.real (hits S h) ≤ _ at hq
  refine ⟨(integrableOn_const hf.ne).integrable_indicator (hits_meas S h),?_⟩
  rw [tax,integral_indicator (hits_meas S h),setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ b/h)).trans_eq ?_
  field_simp

theorem upper_by_cover {E : Set ℝ} (R : Derivative E u) (H : Potential f a b)
    (ht : ∀ t ≥ 0, f t ≤ a*t)
    (hD : IsOpen D) (hE : IsOpen E) (hd : D ⊆ Ioo A B)
    (hm : Measurable u) (hu : IntegrableOn u E) (hh : 0 < h)
    (S : Finset ℝ)
    (cover : ∀ x ∈ D, x ∉ hits S h →
      u (x+h) = u x ∨ Icc x (x+h) ⊆ smoothSet R) :
    action D f h u ≤ a * (∫ t in E, (R.g t)^2) + b*S.card := by
  let F := fun x => a/h*meanBulk (areaDensity R) h x
  have ha := H.pos
  have hb := H.cap
  have hF (x : ℝ) : 0 ≤ F x :=
    mul_nonneg (by positivity) (integral_nonneg (fun _ => density_nonneg _ _))
  have hT (x : ℝ) : 0 ≤ tax b h S x := indicator_nonneg (fun _ _ => by positivity) _
  have he : D.indicator (rate f h u) ≤ᵐ[volume] fun x => F x + tax b h S x := by
    filter_upwards [regular_rate R hE hu hh ha ht] with x hx
    by_cases h₁ : x ∈ D
    · rw [Set.indicator_of_mem h₁]
      by_cases h₂ : x ∈ hits S h
      · rw [tax,Set.indicator_of_mem h₂]
        exact (div_le_div_of_nonneg_right (H.le (by positivity)) hh.le).trans
          (le_add_of_nonneg_left (hF _))
      rcases cover x h₁ h₂ with he|hg
      · have hz : rate f h u x = 0 := by simp [rate,he,H.origin]
        exact hz.trans_le (add_nonneg (hF _) (hT _))
      exact (hx hg).trans (le_add_of_nonneg_right (hT _))
    rw [Set.indicator_of_notMem h₁]
    exact add_nonneg (hF _) (hT _)
  obtain ⟨hi,hint⟩ := bulk_mass R hE hh
  obtain ⟨hg,hg'⟩ := tax_mass S hb hh
  have hf : Integrable F := hi.const_mul (a/h)
  have hv := integral_mono_ae (H.integrable hh hD.measurableSet hd hm) (hf.add hg) he
  simp only [Pi.add_apply] at hv
  rw [integral_indicator hD.measurableSet,integral_add hf hg] at hv
  have hp : (∫ x, F x) = a * ∫ x in E, (R.g x)^2 := by
    unfold F
    rw [integral_const_mul,hint]
    field_simp
  rw [hp] at hv
  exact hv.trans (add_le_add le_rfl hg')

theorem upper_interval (R : Derivative D u) (H : Potential f a b)
    (ht : ∀ t ≥ 0, f t ≤ a*t)
    (hD : IsOpen D) (hs : D.OrdConnected) (hd : D ⊆ Ioo A B)
    (hm : Measurable u) (hu : IntegrableOn u D) (hh : 0 < h) :
    action D f h u ≤ R.cost a b + b := by
  let S := insert (sSup D) R.J
  have ht₀ : BddAbove D := ⟨B,fun _ hx => (hd hx).2.le⟩
  have hv := upper_by_cover R H ht hD hD hd hm hu hh S
    (fun _ hx hh' => Or.inr (avoid R hs ht₀ hx hh'))
  have hc : (S.card:ℝ) ≤ R.J.card + (1:ℝ) := by exact_mod_cast Finset.card_insert_le (s := R.J) (sSup D)
  unfold Derivative.cost
  linarith only [hv,mul_le_mul_of_nonneg_left hc H.cap.le]

theorem upper_on_larger {E : Set ℝ} (R : Derivative E u) (H : Potential f a b)
    (ht : ∀ t ≥ 0, f t ≤ a*t)
    (hD : IsOpen D) (hE : IsOpen E) (hd : D ⊆ Ioo A B)
    (hm : Measurable u) (hu : IntegrableOn u E) (hh : 0 < h)
    (h₀ : ∀ x ∈ D, u (x+h) = u x ∨ Icc x (x+h) ⊆ E) :
    action D f h u ≤ R.cost a b := by
  apply upper_by_cover R H ht hD hE hd hm hu hh R.J
  intro x hx hx'
  refine (h₀ x hx).imp_right fun hsub t ht' => ⟨hsub ht',?_⟩
  intro hj
  exact hx' (mem_iUnion₂.mpr ⟨t,hj,sub_le_iff_le_add.mpr ht'.2,ht'.1⟩)

#print axioms tax_mass
#print axioms upper_by_cover
#print axioms upper_interval
#print axioms upper_on_larger
end NonLocalLib.Kernel.SliceLimit
