module

public import NonLocalLib.Application.N3EnergyVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · A descending contact forces an integrable first moment

Tao, Tian and Du (2017), pp. 289–290, Lemma 3.7. If a
continuous candidate exceeds its value at the right endpoint,
it has a supporting affine function of negative slope over
a short right-hand interval. Absolute integrability of the
physical row at that contact controls the first moment at zero.
The given second moment suffices away from zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {a r δ x q : ℝ} {w : ℝ → ℝ} {k : ℝ → ℝ≥0}

theorem descending (hc : ContinuousOn w (Icc 0 1)) (hx : x ∈ J)
    (gap : w 1 < w x) :
    ∃ q ∈ J, ∃ a : ℝ, 0 < a ∧ ∀ s ∈ Icc 0 (1-q), a*s ≤ w q - w (q+s) := by
  let a := (w x - w 1)/2
  have ha : 0 < a := by unfold a; linarith
  let v := fun t => w t + a*t
  have hv : ContinuousOn v (Icc x 1) :=
    (hc.mono (Icc_subset_Icc hx.1.le le_rfl)).add (by fun_prop)
  obtain ⟨q,hq,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx.2.le) hv
  have h1 : q < 1 := by
    apply lt_of_le_of_ne hq.2
    rintro rfl
    have h := m (show x ∈ Icc x 1 from ⟨le_rfl,hx.2.le⟩)
    change w x + a*x ≤ w 1 + a*1 at h
    have hax := mul_pos ha hx.1
    unfold a at *
    linarith
  refine ⟨q,⟨hx.1.trans_le hq.1,h1⟩,a,ha,fun s hs => ?_⟩
  have h := m (show q+s ∈ Icc x 1 from ⟨by linarith [hq.1,hs.1],by linarith [hs.2]⟩)
  change w (q+s) + a*(q+s) ≤ w q + a*q at h
  linarith

theorem moment_near (hd : 0 < δ) (hq : q ∈ J) (ha : 0 < a)
    (contact : ∀ s ∈ Icc 0 (1-q), a*s ≤ w q - w (q+s))
    (k : ℝ → ℝ≥0) (s : ℝ) (hs : |s| ≤ 1-q) :
    (k |s| : ℝ) * |s| ≤
      (|spatial δ k w q (q+s)| + |spatial δ k w q (q-s)|) / (2*a) := by
  have hi : q+|s| ∈ Icc 0 (1+δ) :=
    ⟨add_nonneg hq.1.le (abs_nonneg _), by linarith⟩
  have h : (k |s| : ℝ) * |s| * (2*a) ≤ spatial δ k w q (q+|s|) := by
    rw [spatial,indicator_of_mem hi,add_sub_cancel_left,abs_abs]
    have h1 := contact |s| ⟨abs_nonneg _,hs⟩
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*(k |s| : ℝ) by positivity)
    linarith
  apply (le_div_iff₀ (by positivity : 0 < 2*a)).mpr
  refine h.trans ((le_abs_self _).trans ?_)
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [abs_of_nonpos h,← sub_eq_add_neg]
    exact le_add_of_nonneg_left (abs_nonneg _)

theorem contact_moment (p : Radial k δ) (hd : 0 < δ)
    (hc : ContinuousOn w (Icc 0 1)) (hx : x ∈ J)
    (gap : w 1 < w x) (rows : ∀ z ∈ J, Integrable (spatial δ k w z)) : MomentOne k := by
  obtain ⟨q,hq,a,ha,contact⟩ := descending hc hx gap
  have hi := rows q hq
  have h := ((hi.comp_add_left q).abs.add (hi.comp_sub_left q).abs).div_const (2*a)
  have hp : 0 < 1-q := sub_pos.mpr hq.2
  have hk := p.measurable
  apply (h.add (p.finite.div_const (1-q))).mono'
    (show Measurable (fun s : ℝ => (k |s| : ℝ) * |s|) by fun_prop).aestronglyMeasurable
  filter_upwards with s
  change ‖(k |s| : ℝ)*|s|‖ ≤
    (|spatial δ k w q (q+s)| + |spatial δ k w q (q-s)|) / (2*a) + moment k s/(1-q)
  rw [Real.norm_of_nonneg (by positivity), moment]
  rcases le_total |s| (1-q) with h | h
  · exact (moment_near hd hq ha contact k s h).trans (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ hp, mul_assoc, ← sq_abs]
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (by positivity)

#print axioms contact_moment

end NonLocalLib.Application.N3.Mixed
