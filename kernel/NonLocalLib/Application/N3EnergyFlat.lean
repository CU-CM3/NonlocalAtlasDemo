module

public import NonLocalLib.Application.N3EnergySpatial
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Ordinary rows of a nonconstant field on the open bar

Tao, Tian and Du (2017), §3.2, (24). At any interior
descending segment there is an upper supporting affine
function with negative slope over a shorter segment.
Absolute integrability of a single row there gives a
finite first moment. This requires no endpoint values.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {δ x y q a : ℝ} {w : ℝ → ℝ} {k : ℝ → ℝ≥0}

theorem open_contact (hc : ContinuousOn w J) (hx : x ∈ J) (hy : y ∈ J)
    (hxy : x < y) (gap : w y < w x) :
    ∃ q ∈ J, q < y ∧ ∃ a : ℝ, 0 < a ∧ ∀ s ∈ Icc 0 (y-q), a*s ≤ w q - w (q+s) := by
  let a := (w x - w y)/2
  have ha : 0 < a := by unfold a; linarith
  let v := fun t => w t + a*t
  have sub : Icc x y ⊆ J := Icc_subset_Ioo hx.1 hy.2
  have hv : ContinuousOn v (Icc x y) := (hc.mono sub).add (by fun_prop)
  obtain ⟨q,hq,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy.le) hv
  have hq' : q < y := by
    apply lt_of_le_of_ne hq.2
    intro h
    have he := m (show x ∈ Icc x y from ⟨le_rfl,hxy.le⟩)
    change w x + a*x ≤ w q + a*q at he
    rw [h] at he
    have hax := mul_pos ha hx.1
    have hay := mul_lt_mul_of_pos_left hy.2 ha
    unfold a at *
    linarith
  refine ⟨q,sub hq,hq',a,ha,fun s hs => ?_⟩
  have h := m (show q+s ∈ Icc x y from ⟨by linarith [hq.1,hs.1],by linarith [hs.2]⟩)
  change w (q+s) + a*(q+s) ≤ w q + a*q at h
  linarith

theorem local_moment (p : Radial k δ) (hd : 0 < δ)
    (hc : ContinuousOn w J) (hr : FiniteRows δ k w) (hx : x ∈ J) (hy : y ∈ J)
    (hxy : x < y) (gap : w y < w x) : MomentOne k := by
  obtain ⟨q,hq,hq',a,ha,contact⟩ := open_contact hc hx hy hxy gap
  have hi := hr q hq
  have h := ((hi.comp_add_left q).abs.add (hi.comp_sub_left q).abs).div_const (2*a)
  have hp := sub_pos.mpr hq'
  have hk := p.measurable
  apply (h.add (p.finite.div_const (y-q))).mono'
    (show Measurable (fun s : ℝ => (k |s| : ℝ) * |s|) by fun_prop).aestronglyMeasurable
  filter_upwards with s
  change ‖(k |s| : ℝ)*|s|‖ ≤
    (|spatial δ k w q (q+s)| + |spatial δ k w q (q-s)|) / (2*a) + moment k s/(y-q)
  rw [Real.norm_of_nonneg (by positivity), moment]
  rcases le_total |s| (y-q) with hs | hs
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply (le_div_iff₀ (by positivity : 0 < 2*a)).mpr
    have h1 := contact |s| ⟨abs_nonneg _,hs⟩
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*(k |s| : ℝ) by positivity)
    have h3 : (k |s| : ℝ)*|s| * (2*a) ≤ spatial δ k w q (q+|s|) := by
      have hm : q+|s| ∈ Icc 0 (1+δ) :=
        ⟨add_nonneg hq.1.le (abs_nonneg _), by linarith [hy.2]⟩
      rw [spatial,indicator_of_mem hm,add_sub_cancel_left,abs_abs]
      linarith only [h2]
    refine h3.trans ((le_abs_self _).trans ?_)
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [abs_of_nonpos h,← sub_eq_add_neg]
      exact le_add_of_nonneg_left (abs_nonneg _)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ hp,mul_assoc,← sq_abs,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) (by positivity)

theorem flat_of_infinite (p : Radial k δ) (hd : 0 < δ) (hi : ¬ MomentOne k)
    (hc : ContinuousOn w J) (hr : FiniteRows δ k w) :
    ∀ x ∈ J, ∀ y ∈ J, w x = w y := by
  have h (x : ℝ) (hx : x ∈ J) (y : ℝ) (hy : y ∈ J) (hxy : x < y) : w x = w y := by
    refine le_antisymm (le_of_not_gt fun e => hi (local_moment p hd hc hr hx hy hxy e)) ?_
    apply le_of_not_gt
    intro l
    have neg : FiniteRows δ k (fun z => -w z) := by
      intro z hz
      simpa only [neg_one_mul,zero_mul,zero_add,add_zero] using
        (combine_row (-1) 0 (hr z hz) (hr z hz)).1
    exact hi (local_moment p hd hc.neg neg hx hy hxy (neg_lt_neg l))
  intro x hx y hy
  rcases lt_trichotomy x y with h'|e|h'
  · exact h x hx y hy h'
  · rw [e]
  · exact (h y hy x hx h').symm

#print axioms flat_of_infinite

end NonLocalLib.Application.N3.Mixed
