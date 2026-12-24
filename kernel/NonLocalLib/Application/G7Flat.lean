module

public import NonLocalLib.Application.G7ConsistencyEvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G7 · Consistency in the full bandwidth range

At bandwidth at least one quarter, deterministic estimates suffice.
Below one quarter the density is used in a single injective chart.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7Flat

open MeasureTheory Set Metric NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Radial
open NonLocalLib.Application.G7Taylor NonLocalLib.Application.G7ConsistencyEvent

variable {d n : ℕ} {E : Type} [MeasurableSpace E] {μ : Measure E}
    {h B F δ β : ℝ} {Φ : ℝ → ℝ}

private theorem sum_bound {g : Fin n → ℝ} {R : ℝ} (_hr : 0 ≤ R)
    (hg : ∀ j, |g j| ≤ R) : |∑ j, g j| ≤ (n:ℝ)*R := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hg j)

private theorem normalized {g : Fin n → ℝ} {R : ℝ}
    (hr : 0 ≤ R) (hg : ∀ j, |g j| ≤ R) (i : Fin n) (k : ℕ) (hs : 1/4 ≤ h) :
    |(∑ j, g j)/((n:ℝ)*h^k)| ≤ R*4^k := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Fin.pos i
  have hh : 0 < h := by linarith
  rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)*h^k),div_le_iff₀ (by positivity)]
  refine (sum_bound hr hg).trans ?_
  have he : 1 ≤ (4*h)^k := one_le_pow₀ (by linarith)
  rw [mul_pow] at he
  exact (le_mul_of_one_le_right (by positivity : 0 ≤ (n:ℝ)*R) he).trans_eq (by ring)

private theorem target_bound (L : Flat d μ F) (hh : 0 < h) (hf : 0 < F)
    (Φ : ℝ → ℝ) (o : Fin d) (x : E) {u : Vec d → ℝ} (hu : Cubic u h β) :
    |limit L o Φ x u| ≤ |moment Φ o| * (3*(d:ℝ)*F) * β := by
  have hb := hu.nonneg
  have H := L.density x h hh
  have h0 : (0 : Vec d) ∈ ball 0 (2*h) := mem_ball_self (by positivity)
  have he (i : Fin d) : ‖e i‖ = 1 := by simp [e,EuclideanSpace.single]
  have g (i : Fin d) : |grad (L.f x) i * grad u i| ≤ F*β := by
    have hx := (D (L.f x) 0).le_opNorm (e i)
    have hy := (D u 0).le_opNorm (e i)
    rw [he,mul_one] at hx hy
    rw [abs_mul]
    exact mul_le_mul (hx.trans (H.first _ h0)) (hy.trans hu.first)
      (abs_nonneg _) hf.le
  have a (i : Fin d) : |hess u i i| ≤ β := by
    have hx := (G7Taylor.H u 0).le_opNorm (e i)
    have hy := (G7Taylor.H u 0 (e i)).le_opNorm (e i)
    rw [he,mul_one] at hx hy
    exact hy.trans (hx.trans hu.second)
  rw [limit,abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ := sum_bound (by positivity) g
  have h₂ := mul_le_mul (H.val _ h0) (sum_bound hb a) (abs_nonneg _) hf.le
  linarith only [h₁,h₂]

def firstBound (d : ℕ) (Φ : ℝ → ℝ) (B F : ℝ) :=
  B*4^d+|mass d Φ| *F

def secondBound (o : Fin d) (Φ : ℝ → ℝ) (B F : ℝ) :=
  2*B*4^(d+2)+|moment Φ o| *(3*(d:ℝ)*F)

theorem coarse (L : Flat d μ F) (hs : 1/4 ≤ h) (hf : 0 < F)
    (R : Radial Φ B) (o : Fin d) (hle : h ≤ δ) {K : ℝ}
    (hk : 16*firstBound d Φ B F ≤ K) (hk' : 4*secondBound o Φ B F ≤ K)
    (z : Fin n → E) : Conclusion L o Φ z h δ K := by
  have hh : 0 < h := by linarith
  have hδ := hh.trans_le hle
  have hb := R.pos
  intro i O ho
  let x := z i
  let w (y : E) := Φ (‖L.v x y‖/h)
  have hw (y : E) : w y ∈ Icc 0 B := R.bound _ (div_nonneg (norm_nonneg _) hh.le)
  have hw' (y : E) (hy : y ∈ O) : w y = 0 :=
    R.cutoff _ ((le_div_iff₀ hh).mpr (ho y hy).le)
  have h0 : (0 : Vec d) ∈ ball 0 (2*h) := mem_ball_self (by positivity)
  constructor
  · have hsum : |degree L h Φ O z i| ≤ B*4^d := by
      change |((∑ j, w (z j)) + ∑ y ∈ O, w y) / _| ≤ _
      rw [Finset.sum_eq_zero hw', add_zero]
      exact normalized hb.le (fun j => by rw [abs_of_nonneg (hw _).1]; exact (hw _).2) i d hs
    have hbase : |mass d Φ * L.f (z i) 0| ≤ |mass d Φ| *F := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((L.density _ h hh).val _ h0) (abs_nonneg _)
    have hp : 0 ≤ firstBound d Φ B F := by unfold firstBound; positivity
    have h₁ : 1 ≤ 16*δ*h := by nlinarith
    refine (abs_sub _ _).trans ((add_le_add hsum hbase).trans ?_)
    change firstBound d Φ B F ≤ _
    exact (le_mul_of_one_le_right hp h₁).trans (by
      linarith only [mul_le_mul_of_nonneg_right hk (mul_pos hδ hh).le])
  intro u b hu hv
  have hp := hu.nonneg
  let a (y : E) := w y * (u (L.v x y)-u 0)
  have ha (y : E) : |a y| ≤ B*(2*b) := by
    by_cases hwy : w y = 0
    · simp only [a,hwy,zero_mul,abs_zero]; positivity
    have hn : ‖L.v x y‖ < 2*h := lt_of_not_ge fun e =>
      hwy (R.cutoff _ ((le_div_iff₀ hh).mpr e))
    have hu' := hv (L.v x y) (by simpa using hn)
    unfold a
    rw [abs_mul,abs_of_nonneg (hw y).1]
    exact mul_le_mul (hw _).2 ((abs_sub _ _).trans
      (by linarith [hv _ h0])) (abs_nonneg _) hb.le
  have ht : |lap L h Φ O z i u| ≤ B*(2*b)*4^(d+2) := by
    have hz : (∑ y ∈ O, a y) = 0 := Finset.sum_eq_zero (fun y hy => by simp [a,hw' y hy])
    change |((∑ j, a (z j)) + ∑ y ∈ O, a y) / _| ≤ _
    rw [hz,add_zero]
    exact normalized (by positivity) (fun j => ha (z j)) i _ hs
  have h₂ : 0 ≤ secondBound o Φ B F := by unfold secondBound; positivity
  have H : secondBound o Φ B F * b ≤ K*b*δ := by
    have hb' : 1 ≤ 4*δ := by linarith
    refine (le_mul_of_one_le_right (mul_nonneg h₂ hp) hb').trans ?_
    linarith only [mul_le_mul_of_nonneg_right hk' (mul_nonneg hp hδ.le)]
  refine (abs_sub _ _).trans ((add_le_add ht (target_bound L hh hf Φ o _ hu)).trans ?_)
  unfold secondBound at H
  linarith only [H]

def constant (o : Fin d) (Φ : ℝ → ℝ) (B F : ℝ) :=
  1 + (Fintype.card (Index d) : ℝ)*2*Real.exp 2 +
  4*|coefficient d Φ B F| + 16*firstBound d Φ B F + 4*secondBound o Φ B F

/-- Calder (2018), Theorem 5 and (35)–(37), pp. 13–14.
The actual sample size N is n+1. The Euclidean test is written
in the chart around the sample, with center at the origin. The
pointwise target is the expanded weighted divergence. -/
theorem enumerated [IsProbabilityMeasure μ] (L : Flat d μ F)
    (hf : 0 < F) (R : Radial Φ B) (o : Fin d) :
    let K := constant o Φ B F
    0 < K ∧ ∀ n : ℕ, ∀ h δ : ℝ, 0 < h → h ≤ δ → δ*h ≤ 1 →
      let N := (n:ℝ)+1
      ∃ S : Set (Fin (n+1) → E), MeasurableSet S ∧
        1 - K * Real.exp (-(δ^2*N*h^(d+2)) + Real.log N) ≤
          (G7Sampling.sample μ (n+1)).real S ∧
        ∀ z ∈ S, Conclusion L o Φ z h δ K := by
  intro K
  have hb := R.pos
  have h₁ : 0 ≤ firstBound d Φ B F := by unfold firstBound; positivity
  have h₂ : 0 ≤ secondBound o Φ B F := by unfold secondBound; positivity
  have h₃ : 0 ≤ (Fintype.card (Index d) : ℝ)*2*Real.exp 2 := by positivity
  have h₄ := abs_nonneg (coefficient d Φ B F)
  have hk : 0 < K := by unfold K constant; positivity
  refine ⟨hk,?_⟩
  intro n h δ hh hle hd N
  have hN : 0 < N := by unfold N; positivity
  by_cases hs : h ≤ 1/4
  · obtain ⟨S,hm,hp,hS⟩ := small L hh hs hf R o hle hd n (K := K)
      (by unfold K constant; linarith)
    refine ⟨S,hm,le_trans ?_ hp,hS⟩
    apply sub_le_sub le_rfl
    have he : (Fintype.card (Index d) : ℝ)*(N*(2*Real.exp (2-N*h^d*(δ*h)^2))) =
        ((Fintype.card (Index d) : ℝ)*2*Real.exp 2) *
          Real.exp (-(δ^2*N*h^(d+2))+Real.log N) := by
      rw [Real.exp_add,Real.exp_log hN,pow_add,show 2-N*h^d*(δ*h)^2 =
        2 + -(δ^2*N*(h^d*h^2)) by ring,Real.exp_add]
      ring
    exact he.le.trans (mul_le_mul_of_nonneg_right (by unfold K constant; linarith) (Real.exp_pos _).le)
  refine ⟨univ,MeasurableSet.univ,?_,fun z _ => coarse L (le_of_not_ge hs) hf R o hle
    (by unfold K constant; linarith) (by unfold K constant; linarith) z⟩
  rw [probReal_univ]
  exact sub_le_self _ (by positivity)




open NonLocalLib.Application.G7Sampling

theorem single_zero [NeZero d] [IsProbabilityMeasure μ] (L : Flat d μ F) (x : E) :
    μ {y | L.v x y = 0} = 0 := by
  let q := ({0} : Set (Vec d)).indicator (fun _ => (1:ℝ))
  have hm : Measurable q := measurable_const.indicator (measurableSet_singleton _)
  have e := L.law x q hm (fun z hz => indicator_of_notMem
    (show z ∉ ({0} : Set (Vec d)) by
      intro hh
      rw [show z = 0 from hh, norm_zero] at hz
      norm_num at hz) _)
  have he : (∫ z, q z * L.f x z) = 0 := by
    rw [← integral_zero (α := Vec d) (G := ℝ)]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ z : Vec d ∂volume, z ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with z hz
    simp [q,hz]
  have heq : (fun y => q (L.v x y)) = {y | L.v x y = 0}.indicator (fun _ => (1:ℝ)) := by
    ext y
    by_cases hy : L.v x y = 0 <;> simp [q,hy]
  have hv : Measurable (L.v x) := L.meas.comp (measurable_const.prodMk measurable_id)
  have hs : MeasurableSet {y | L.v x y = 0} := measurableSet_eq_fun hv measurable_const
  rw [heq,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,he] at e
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp e

def separated (L : Flat d μ F) (n : ℕ) :=
  {z : Fin (n+1) → E | ∀ i j, i ≠ j → L.v (z i) (z j) ≠ 0}

theorem sep_meas (L : Flat d μ F) (n : ℕ) : MeasurableSet (separated L n) := by
  simp only [separated,ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases e : i = j
  · simp [e]
  have h : Measurable (fun z : Fin (n+1) → E => L.v (z i) (z j)) := by
    have hp : Measurable (fun z : Fin (n+1) → E => (z i,z j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact L.meas.comp hp
  have hm : MeasurableSet {z : Fin (n+1) → E | L.v (z i) (z j) = 0} :=
    measurableSet_eq_fun h measurable_const
  simp only [ne_eq,e,not_false_eq_true,iInter_true]
  exact hm.compl

theorem sep_ae [NeZero d] [IsProbabilityMeasure μ] (L : Flat d μ F) (n : ℕ) :
    ∀ᵐ z ∂sample μ (n+1), z ∈ separated L n := by
  simp only [separated,mem_ofPred_eq,ae_all_iff]
  intro i j hij
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => E) i
  let T := {p : E × (Fin n → E) | L.v p.1 (p.2 k) = 0}
  have hm : Measurable (fun p : E × (Fin n → E) => L.v p.1 (p.2 k)) := by
    have hp : Measurable (fun p : E × (Fin n → E) => (p.1,p.2 k)) :=
      measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
    exact L.meas.comp hp
  have ht : MeasurableSet T := measurableSet_eq_fun hm measurable_const
  have he : MeasurePreserving e (sample μ (n+1)) (μ.prod (sample μ n)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) i
  have hg (x : E) : sample μ n (Prod.mk x ⁻¹' T) = 0 := by
    have hx : Measurable (L.v x) := L.meas.comp (measurable_const.prodMk measurable_id)
    have hset : MeasurableSet {y | L.v x y = 0} := measurableSet_eq_fun hx measurable_const
    exact ((measurePreserving_eval (fun _ => μ) k).measure_preimage
      hset.nullMeasurableSet).trans (single_zero L x)
  have hz : sample μ (n+1) (e ⁻¹' T) = 0 := by
    rw [he.measure_preimage ht.nullMeasurableSet,Measure.prod_apply ht]
    simp [hg]
  rw [ae_iff]
  apply measure_mono_null _ hz
  intro z h
  have h' : ¬(L.v (z i) (z (i.succAbove k)) ≠ 0) := h
  exact not_ne_iff.mp h'

-- claim: G7-t5@2
/-- Equations (35)–(37) hold simultaneously over the sample vertices
and the full local test class. The event excludes repeated vertices. -/
theorem consistency [IsProbabilityMeasure μ] (L : Flat d μ F)
    (hf : 0 < F) (R : Radial Φ B) (o : Fin d) :
    let K := constant o Φ B F
    0 < K ∧ ∀ n : ℕ, ∀ h δ : ℝ, 0 < h → h ≤ δ → δ*h ≤ 1 →
      let N := (n:ℝ)+1
      ∃ S : Set (Fin (n+1) → E), MeasurableSet S ∧
        1 - K * Real.exp (-(δ^2*N*h^(d+2)) + Real.log N) ≤
          (sample μ (n+1)).real S ∧
        ∀ z ∈ S, Function.Injective z ∧ Conclusion L o Φ z h δ K := by
  intro K
  let _ : NeZero d := ⟨(Fin.pos o).ne'⟩
  obtain ⟨hk,hk'⟩ := enumerated L hf R o
  refine ⟨hk,fun n h δ hh hle hd => ?_⟩
  obtain ⟨S,hm,hp,hS⟩ := hk' n h δ hh hle hd
  refine ⟨S ∩ separated L n,hm.inter (sep_meas L n),?_,fun z hz => ⟨?_,hS z hz.1⟩⟩
  · refine hp.trans_eq (measureReal_congr ?_)
    filter_upwards [sep_ae L n] with z hz
    simp [hz]
  intro i j he
  exact of_not_not fun h => hz.2 i j h (by rw [he,L.diagonal])

#print axioms consistency

end NonLocalLib.Application.G7Flat
