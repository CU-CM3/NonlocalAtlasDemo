module

public import NonLocalLib.Application.E8FifthSegment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · Recovering monotonicity from positive-time comparison

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
Compare two trajectories issued at the same positive time and
run at different speeds. Moving this starting time to zero avoids
any order comparison involving singular H* initial data.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℝ} {W V : ℝ → X → ℝ}

variable {E : Energy μ H}

def segment (u : ℝ → X → ℝ) (a b : ℝ) (r : ℝ) := u (a+(b-a)*r)

structure RegularAt (μ : Measure X) (G : X → X → ℝ) (m : ℝ)
    (u : ℝ → X → ℝ) (x : X) : Prop where
  positive : ∀ t > 0, 0 ≤ u t x
  cont : ContinuousOn (fun t => u t x) (Ioi 0)
  row : ∀ t > 0, Integrable (fun y => G x y * u t y) μ
  identity : ∀ a b, 0 < a → a < b →
    (∫ t in Icc a b, u t x ^ m) =
      potential μ G (u a) x - potential μ G (u b) x

structure Strong (E : Energy μ H) (G : X → X → ℝ) (m : ℝ)
    (u : ℝ → X → ℝ) : Prop where
  meas : ∀ t > 0, Measurable (u t)
  int : ∀ t > 0, Integrable (u t) μ
  good : ∀ᵐ x ∂μ, RegularAt μ G m u x
  curves : ∀ a b, 0 < a → a < b → ∃ P, Segment E m (b-a) (segment u a b) P

theorem ratio_facts (hm : 1 < m) (ha : 0 < a) (hb : a ≤ b) :
    1 ≤ b^(exponent m)/a^(exponent m) ∧
    (b^(exponent m)/a^(exponent m))*b = a*(b^(exponent m)/a^(exponent m))^m := by
  have hb' := ha.trans_le hb
  have hp := sub_pos.mpr hm
  have hd : 0 < b^(exponent m)/a^(exponent m) := by positivity
  refine ⟨(one_le_div (by positivity)).mpr (Real.rpow_le_rpow ha.le hb
    (exponent_pos hm).le),?_⟩
  let d := b^(exponent m)/a^(exponent m)
  have hv : d^(m-1) = b/a := by
    unfold d exponent
    rw [Real.div_rpow (by positivity) (by positivity),Real.rpow_inv_rpow hb'.le hp.ne',
      Real.rpow_inv_rpow ha.le hp.ne']
  have he : d^m = d*(b/a) := by
    rw [← hv, Real.rpow_sub_one hd.ne',mul_div_cancel₀ _ hd.ne']
  change d*b = a*d^m
  rw [he]
  field_simp

theorem Strong.at_start [IsFiniteMeasure μ] (hu : Strong E G m u) (hm : 1 < m)
    (hr : 0 < r) (ha : r < a) (hb : a ≤ b) :
    ∀ᵐ x ∂μ, (a-r)^(exponent m) * u a x ≤ (b-r)^(exponent m) * u b x := by
  obtain ⟨P,hp⟩ := hu.curves r a hr ha
  obtain ⟨Q,hq⟩ := hu.curves r b hr (ha.trans_le hb)
  obtain ⟨hd,hd'⟩ := ratio_facts hm (sub_pos.mpr ha) (sub_le_sub hb (le_refl r))
  have h₀ (x : X) : segment u r a 0 x ≤
      (b-r)^(exponent m)/(a-r)^(exponent m) * segment u r b 0 x := by
    have hx := hp.pos 0 ⟨le_rfl,zero_le_one⟩ x
    simp only [segment,mul_zero,add_zero] at hx ⊢
    exact le_mul_of_one_le_left hx hd
  have he := hp.compare hq hm (sub_pos.mpr ha) (zero_lt_one.trans_le hd) hd' h₀
  filter_upwards [he] with x hx
  simp only [segment,mul_one] at hx
  have he₁ : r+(a-r) = a := by ring
  have he₂ : r+(b-r) = b := by ring
  simp only [he₁,he₂] at hx
  rw [div_mul_eq_mul_div] at hx
  rw [mul_comm]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr ha) _)).mp hx

theorem Strong.ae_order [IsFiniteMeasure μ] (hu : Strong E G m u) (hm : 1 < m)
    (ha : 0 < a) (hb : a ≤ b) : ∀ᵐ x ∂μ, v m u a x ≤ v m u b x := by
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  have he : ∀ᵐ x ∂μ, ∀ n : ℕ, r n < a →
      (a-r n)^(exponent m)*u a x ≤ (b-r n)^(exponent m)*u b x := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : r n < a
    · exact (hu.at_start hm (hp n) hn hb).mono (fun _ h _ => h)
    exact Eventually.of_forall fun _ h => (hn h).elim
  have hv (t : ℝ) (ht : 0 < t) (x : X) : Tendsto
      (fun n => (t-r n)^(exponent m)*u t x) atTop (𝓝 (v m u t x)) := by
    have hh := hr.const_sub t
    rw [sub_zero] at hh
    exact (hh.rpow_const (Or.inl ht.ne')).mul_const _
  filter_upwards [he] with x hx
  apply le_of_tendsto_of_tendsto (hv _ ha x) (hv _ (ha.trans_le hb) x)
  filter_upwards [hr.eventually (gt_mem_nhds ha)] with n hn
  exact hx n hn

#print axioms Strong.ae_order

end NonLocalLib.Application.E8Fifth
