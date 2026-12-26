module

public import NonLocalLib.Application.E6ContinueObservations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Interpolation at finite sets of times

One row has constant velocity on a half-open time interval. Its
squared space-time norm is bounded by the decrease of the energy
control over the same interval.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a s t : ℝ}
    {Z : ℝ → X → ℝ} {D : ℝ → ℝ} {V : X × ℝ → ℝ}

/-- The cost of motion between two times uses only the decrease of D. -/
structure Control (μ : Measure X) (a : ℝ) (Z : ℝ → X → ℝ) (D : ℝ → ℝ) : Prop where
  positive : ∀ t ≥ a, 0 ≤ D t
  meas : ∀ t ≥ a, Measurable (Z t)
  square : ∀ t ≥ a, Integrable (fun x => (Z t x)^2) μ
  step : ∀ s ≥ a, ∀ t > s, (∫ x, (Z t x-Z s x)^2 ∂μ) ≤ (t-s)*(D s-D t)

theorem Control.difference (h : Control μ a Z D) (hs : a ≤ s) (ht : a ≤ t) :
    MemLp (fun x => Z t x-Z s x) 2 μ := by
  have hp (r : ℝ) (hr : a ≤ r) := (memLp_two_iff_integrable_sq
    (h.meas r hr).aestronglyMeasurable).mpr (h.square r hr)
  exact (hp t ht).sub (hp s hs)

def row (Z : ℝ → X → ℝ) (s t : ℝ) (z : X × ℝ) :=
  (Z t z.1 - Z s z.1) / (t-s) * (Ioc s t).indicator (fun _ => (1:ℝ)) z.2

omit [MeasurableSpace X] in
theorem row_zero (Z : ℝ → X → ℝ) {r : ℝ} (hr : r ∉ Ioc s t) (x : X) :
    row Z s t (x,r) = 0 := by
  simp only [row,indicator_of_notMem hr,mul_zero]

omit [MeasurableSpace X] in
theorem row_int (Z : ℝ → X → ℝ) (x : X) (s t : ℝ) :
    Integrable (fun r => row Z s t (x,r)) volume :=
  ((integrableOn_const (C := (1:ℝ)) (μ := volume) (s := Ioc s t)).integrable_indicator
    measurableSet_Ioc).const_mul ((Z t x-Z s x)/(t-s))

omit [MeasurableSpace X] in
theorem row_integral (Z : ℝ → X → ℝ) (x : X) (hs : a ≤ s) (ht : s < t) :
    (∫ r in Ioc a t, row Z s t (x,r)) = Z t x - Z s x := by
  simp only [row]
  rw [integral_const_mul,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left hs),
    setIntegral_const,Real.volume_real_Ioc_of_le ht.le,smul_eq_mul,mul_one,
    div_mul_cancel₀ _ (sub_pos.mpr ht).ne']

theorem row_cost [SFinite μ] (h : Control μ a Z D) (hs : a ≤ s) (ht : s < t) :
    Integrable (fun z => (row Z s t z)^2) (μ.prod volume) ∧
    (∫ z, (row Z s t z)^2 ∂μ.prod volume) ≤ D s-D t := by
  have hi := h.difference hs (hs.trans ht.le)
  have hj := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  let A := fun x => ((Z t x-Z s x)/(t-s))^2
  let B := (Ioc s t).indicator fun _ => (1:ℝ)
  have he : (fun z => (row Z s t z)^2) = (fun z : X × ℝ => A z.1 * B z.2) := by
    funext z
    by_cases hz : z.2 ∈ Ioc s t
    · simp only [row,A,B,indicator_of_mem hz,mul_one]
    simp only [row,A,B,indicator_of_notMem hz,mul_zero,zero_pow (by decide : 2 ≠ 0)]
  have hA : Integrable A μ := by
    simp only [A,div_pow]
    exact hj.div_const _
  have hB : Integrable B volume := (integrableOn_const).integrable_indicator measurableSet_Ioc
  rw [he,integral_prod_mul]
  refine ⟨hA.mul_prod hB,?_⟩
  simp only [A,div_pow,B]
  rw [integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc_of_le ht.le,
    smul_eq_mul,mul_one,integral_div]
  have hz := sub_pos.mpr ht
  have he' (x : ℝ) : x/(t-s)^2*(t-s) = x/(t-s) := by field_simp
  rw [he',div_le_iff₀ hz,mul_comm (D s-D t)]
  exact h.step s hs t ht

/-- The interpolant is zero outside the chosen time intervals. -/
structure History (μ : Measure X) (a t : ℝ) (Z : ℝ → X → ℝ) (D : ℝ → ℝ)
    (V : X × ℝ → ℝ) : Prop where
  start : a ≤ t
  meas : Measurable V
  finite : Integrable (fun z => (V z)^2) (μ.prod volume)
  budget : (∫ z, (V z)^2 ∂μ.prod volume) ≤ D a-D t
  slice : ∀ x, Integrable (fun r => V (x,r)) volume
  stop : ∀ x r, t < r → V (x,r) = 0
  endpt : ∀ x, (∫ r in Ioc a t, V (x,r)) = Z t x-Z a x

theorem initial (μ : Measure X) (Z : ℝ → X → ℝ) (D : ℝ → ℝ) (a : ℝ) :
    History μ a a Z D 0 := by
  refine ⟨le_rfl,measurable_zero,?_,?_,?_,?_,?_⟩ <;> simp

theorem History.advance [SFinite μ] (h : History μ a s Z D V)
    (hc : Control μ a Z D) (ht : s < t) :
    History μ a t Z D (V+row Z s t) := by
  have ha := h.start
  obtain ⟨hi,hj⟩ := row_cost hc ha ht
  have he : (fun z => ((V+row Z s t) z)^2) =
      (fun z => (V z)^2+(row Z s t z)^2) := by
    funext z
    rcases le_or_gt z.2 s with hz|hz
    · have hr : z.2 ∉ Ioc s t := fun hw => hz.not_gt hw.1
      simp only [Pi.add_apply,row,indicator_of_notMem hr,mul_zero,add_zero,
        zero_pow (by decide : 2 ≠ 0)]
    have hw : V z = 0 := h.stop z.1 z.2 hz
    simp [hw]
  have hm : Measurable (row Z s t) :=
    ((((hc.meas _ (ha.trans ht.le)).comp measurable_fst).sub
      ((hc.meas _ ha).comp measurable_fst)).div_const _).mul
        ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd)
  refine ⟨ha.trans ht.le,h.meas.add hm,?_,?_,?_,?_,?_⟩
  · rw [he]
    exact h.finite.add hi
  · rw [he,integral_add h.finite hi]
    linarith only [h.budget,hj]
  · exact fun x => (h.slice x).add (row_int _ _ _ _)
  · intro x r hr
    rw [Pi.add_apply,h.stop x r (ht.trans hr),row_zero _ (fun h => hr.not_ge h.2),add_zero]
  intro x
  have he' : (∫ r in Ioc a t, V (x,r)) = ∫ r in Ioc a s, V (x,r) := by
    rw [← Ioc_union_Ioc_eq_Ioc ha ht.le,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (h.slice x).integrableOn (h.slice x).integrableOn]
    have h₀ : (∫ r in Ioc s t, V (x,r)) = 0 := integral_eq_zero_of_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => h.stop x r hr.1)
    rw [h₀,add_zero]
  simp only [Pi.add_apply]
  rw [integral_add (h.slice x).integrableOn (row_int Z x s t).integrableOn,
    he',h.endpt x,row_integral Z x ha ht]
  ring

theorem nodes [SFinite μ] (h : Control μ a Z D)
    (A : Finset ℝ) (hA : ∀ t ∈ A, a < t) :
    ∃ s V, (s = a ∨ s ∈ A) ∧ (∀ r ∈ A, r ≤ s) ∧ History μ a s Z D V ∧
      ∀ r ∈ A, ∀ x, (∫ t in Ioc a r, V (x,t)) = Z r x-Z a x := by
  classical
  induction A using Finset.induction_on_max with
  | empty => exact ⟨a,0,Or.inl rfl,by simp,initial _ _ _ _,by simp⟩
  | insert t A ht ih =>
    obtain ⟨s,V,hs,hmax,hv,he⟩ := ih (fun r hr => hA r (Finset.mem_insert_of_mem hr))
    have hst : s < t := hs.elim (fun heq => heq.symm ▸ hA t (Finset.mem_insert_self _ _)) (ht s)
    refine ⟨t,V+row Z s t,Or.inr (Finset.mem_insert_self _ _),?_,hv.advance h hst,?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with heq|hr'
      · exact heq.le
      exact (ht r hr').le
    intro r hr x
    rcases Finset.mem_insert.mp hr with heq|hr'
    · rw [heq]
      exact (hv.advance h hst).endpt _
    refine Eq.trans ?_ (he r hr' x)
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have hz : y ∉ Ioc s t := fun h => (hy.2.trans (hmax r hr')).not_gt h.1
    simp only [Pi.add_apply,row_zero _ hz,add_zero]

#print axioms nodes

end NonLocalLib.Application.E6Continue
