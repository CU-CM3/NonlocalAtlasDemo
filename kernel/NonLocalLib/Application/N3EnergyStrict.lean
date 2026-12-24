module

public import NonLocalLib.Application.N3EnergyEnvelope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Strict comparison without an endpoint equation

Tao, Tian and Du (2017), Lemma 3.7, pp. 289–290. The
monotone envelope has an absolutely integrable interaction
over the whole square. Its integral vanishes by symmetry,
whereas the row comparison would give a strictly negative
integral if an interior value exceeded the collar values.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {a δ x q B c : ℝ} {m w : ℝ → ℝ} {k : ℝ → ℝ≥0}

theorem block_skew (k : ℝ → ℝ≥0) (m : ℝ → ℝ) (a x y : ℝ) :
    block k m a (x,y) = -block k m a (y,x) := by
  unfold block
  simp only [abs_sub_comm y x, and_comm]
  split <;> ring

theorem block_total (hk : Measurable k) (hi : MomentOne k) (h : Decreasing m B)
    (ha : 0 ≤ a) :
    (∫ x in Ioc 0 a, ∫ y, block k m a (x,y)) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by simp [block,hx])]
  have he : (∫ x, ∫ y, block k m a (x,y)) = ∫ y, ∫ x, block k m a (x,y) :=
    integral_integral_swap (block_integrable hk hi h ha)
  conv_rhs at he =>
    enter [2,y,2,x]
    rw [block_skew]
  simp only [integral_neg] at he
  linarith

theorem Envelope.block_le (hm : Envelope a w m) (ha : a ∈ J)
    (hx : x ∈ Ioc 0 a) (hq : q ∈ Icc x a) (he : w q = m x)
    (hd : 0 < δ) (mono : AntitoneOn k (Ioi 0))
    (tail : ∀ y ∈ Icc a (1+δ), w y ≤ w a) :
    ∀ᵐ y, block k m a (x,y) ≤ spatial δ k w q y := by
  have hq' : w a ≤ w q := by
    rw [he]
    exact (hm.above a ⟨ha.1,le_rfl⟩).trans (hm.anti hx.2)
  have hz : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with y hy
  by_cases h : y ∈ Ioc 0 a
  · have h' : y ∈ Icc 0 (1+δ) :=
      ⟨h.1.le,h.2.trans (ha.2.le.trans (le_add_of_nonneg_right hd.le))⟩
    rw [block,ite_eq_left (And.intro hx h),spatial,indicator_of_mem h']
    exact hm.compare hx hq he mono h
  · rw [block,ite_eq_right (fun ha => h ha.2),spatial]
    by_cases h' : y ∈ Icc 0 (1+δ)
    · rw [indicator_of_mem h']
      have ham : a ≤ y := le_of_not_ge (fun e => h ⟨lt_of_le_of_ne h'.1 hy.symm,e⟩)
      exact mul_nonneg (by positivity) (sub_nonneg.mpr ((tail y ⟨ham,h'.2⟩).trans hq'))
    · rw [indicator_of_notMem h']

/-- No strict subsolution can exceed all collar values. The
equation is only imposed for 0 < x < 1. -/
theorem strict_comparison (hk : Measurable k) (hi : MomentOne k)
    (mono : AntitoneOn k (Ioi 0)) (hd : 0 < δ)
    (hc : ContinuousOn w (Icc 0 (1+δ))) (pos : 0 < c)
    (rows : ∀ x ∈ J, Integrable (spatial δ k w x) ∧ (∫ y, spatial δ k w x y) ≤ -c)
    (hx : x ∈ J) (hb : ∀ y ∈ Icc 1 (1+δ), w y < w x) : False := by
  obtain ⟨a,ha,tail⟩ := apex hd hc hx hb
  obtain ⟨m,B,env,hm⟩ := envelope_exists ha.1
    (hc.mono (Icc_subset_Icc le_rfl (ha.2.le.trans (le_add_of_nonneg_right hd.le))))
  have hi' := block_integrable hk hi hm ha.1.le
  have hbound : (∫ x in Ioc 0 a, ∫ y, block k m a (x,y)) ≤ ∫ _x in Ioc 0 a, -c := by
    apply integral_mono_ae hi'.integral_prod_left.integrableOn (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hi'.prod_right_ae] with z hz hzi
    obtain ⟨q,hq,he⟩ := env.attained z hz
    have qJ : q ∈ J := ⟨hz.1.trans_le hq.1,hq.2.trans_lt ha.2⟩
    exact (integral_mono_ae hzi (rows q qJ).1
      (env.block_le ha hz hq he hd mono tail)).trans (rows q qJ).2
  rw [block_total hk hi hm ha.1.le, setIntegral_const, Real.volume_real_Ioc,
    sub_zero, max_eq_left ha.1.le, smul_eq_mul] at hbound
  exact (mul_neg_of_pos_of_neg ha.1 (neg_lt_zero.mpr pos)).not_ge hbound

#print axioms strict_comparison

end NonLocalLib.Application.N3.Mixed
