module

public import NonLocalLib.Application.N3EnergyRunning
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Comparing an interior peak to the opposite tail

Tao, Tian and Du (2017), pp. 289–291. The open interval
may have two distinct sequences approaching the supremum.
The second moment controls the contribution from a remote
part of the interval by the gap to that supremum, without
any endpoint trace assumption.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {a b c M d r δ x q : ℝ} {w m : ℝ → ℝ} {k : ℝ → ℝ≥0}

theorem far_cost (hc : 0 < c) (hr : 0 < r) (hq : q ≤ d)
    {y : ℝ} (hy : d+r ≤ y) (gap : w y - w q ≤ c*r^2/4) (k : ℝ → ℝ≥0) :
    0 ≤ 2*(k |y-q| : ℝ)*(w q-w y) + c/2 * moment k (y-q) := by
  have h : c*r^2 ≤ c*(y-q)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (by linarith) 2) hc.le
  unfold moment
  have e : 0 ≤ 2*(w q-w y)+c/2*(y-q)^2 := by linarith only [gap,h]
  linarith only [mul_nonneg (show 0 ≤ (k |y-q| : ℝ) by positivity) e]

theorem Envelope.restricted (hm : Envelope a w m) (ha : a ∈ J)
    (hx : x ∈ Ioc 0 a) (hq : q ∈ Icc x a) (he : w q = m x)
    (mono : AntitoneOn k (Ioi 0)) (hc : 0 < c) (hr : 0 < r)
    (had : a ≤ d) (tail : ∀ y ∈ J, a ≤ y → y < d+r → w y ≤ w a)
    (gap : ∀ y ∈ J, w y - w a ≤ c*r^2/4) (y : ℝ) :
    block k m a (x,y) ≤ insideRow k w q y + c/2 * moment k (y-q) := by
  have hq' : w a ≤ w q := by
    rw [he]
    exact (hm.above a ⟨ha.1,le_rfl⟩).trans (hm.anti hx.2)
  have hn : 0 ≤ c/2 * moment k (y-q) := by unfold moment; positivity
  by_cases h : y ∈ Ioc 0 a
  · have h' : y ∈ J := ⟨h.1,h.2.trans_lt ha.2⟩
    rw [block,ite_eq_left (And.intro hx h),insideRow,indicator_of_mem h']
    exact (hm.compare hx hq he mono h).trans (le_add_of_nonneg_right hn)
  rw [block,ite_eq_right (fun h₁ => h h₁.2),insideRow]
  by_cases h' : y ∈ J
  · rw [indicator_of_mem h']
    rcases lt_or_ge y (d+r) with near | far
    · have ay : a ≤ y := le_of_not_ge (fun hy => h ⟨h'.1,hy⟩)
      exact add_nonneg (mul_nonneg (by positivity)
        (sub_nonneg.mpr ((tail y h' ay near).trans hq'))) hn
    · exact far_cost (w := w) hc hr (hq.2.trans had) far (by linarith [gap y h']) k
  · rw [indicator_of_notMem h',zero_add]
    exact hn

theorem exclude_left (p : Radial k δ) (hi : MomentOne k) (mono : AntitoneOn k (Ioi 0))
    (hc : ContinuousOn w J) (up : ∀ y ∈ J, w y ≤ M)
    (hs : Internal k w b c) (pos : 0 < c) (hr : 0 < r)
    (hd : d ∈ J) (hx : x ∈ J) (left : x ≤ d)
    (large : b < w x) (close : M - w x ≤ c*r^2/4)
    (dip : ∀ y ∈ J, |y-d| < r → w y ≤ w x) : False := by
  have sub : Icc x d ⊆ J := fun _ hz => ⟨hx.1.trans_le hz.1,hz.2.trans_lt hd.2⟩
  obtain ⟨a,haa,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr left) (hc.mono sub)
  have ha := sub haa
  have lo : w x ≤ w a := top ⟨le_rfl,left⟩
  have tail (y : ℝ) (hy : y ∈ J) (hay : a ≤ y) (hy' : y < d+r) : w y ≤ w a := by
    rcases le_total y d with h|h
    · exact top ⟨haa.1.trans hay,h⟩
    · exact (dip y hy (by rw [abs_of_nonneg (sub_nonneg.mpr h)];linarith)).trans lo
  have gap (y : ℝ) (hy : y ∈ J) : w y - w a ≤ c*r^2/4 := by
    linarith only [up y hy,lo,close]
  obtain ⟨m,B,env,hm⟩ := open_envelope ha hc up
  have hi' := block_integrable p.measurable hi hm ha.1.le
  have hbound : (∫ z in Ioc 0 a, ∫ y, block k m a (z,y)) ≤
      ∫ _z in Ioc 0 a, -(c/2) := by
    apply integral_mono_ae hi'.integral_prod_left.integrableOn (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hi'.prod_right_ae] with z hz hzi
    obtain ⟨q,hq,he⟩ := env.attained z hz
    have qJ : q ∈ J := ⟨hz.1.trans_le hq.1,hq.2.trans_lt ha.2⟩
    have bq : b < w q := by
      rw [he]
      exact large.trans_le (lo.trans ((env.above a ⟨ha.1,le_rfl⟩).trans (env.anti hz.2)))
    obtain ⟨iq,lq⟩ := hs q qJ bq
    have im := (p.finite.comp_sub_right q).const_mul (c/2)
    refine le_trans (integral_mono hzi (iq.add im)
      (env.restricted ha hz hq he mono pos hr haa.2 tail gap)) ?_
    rw [integral_add' iq im,integral_const_mul,integral_sub_right_eq_self,p.unit]
    linarith
  rw [block_total p.measurable hi hm ha.1.le, setIntegral_const, Real.volume_real_Ioc,
    sub_zero,max_eq_left ha.1.le,smul_eq_mul] at hbound
  exact (mul_neg_of_pos_of_neg ha.1 (neg_lt_zero.mpr (by positivity : 0 < c/2))).not_ge hbound

#print axioms exclude_left

end NonLocalLib.Application.N3.Mixed
