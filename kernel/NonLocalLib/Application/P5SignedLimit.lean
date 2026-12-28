module

public import NonLocalLib.Application.P5SignedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Truncating the signed scalar convolution

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Theorem 3.4. The perturbing kernel may be signed and unbounded. A
finite amplitude cutoff produces a bounded matrix average. Its error
in the mixed pairing is controlled uniformly by an L¹ tail.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory

variable {d : ℕ} {ρ : ℝ → ℝ} {Ω : Set (V d)}

open BoundedAverage
variable {a : ℝ → ℝ} {M N : ℝ}

def clip (a : ℝ → ℝ) (n : ℕ) (r : ℝ) : ℝ := if |a r| ≤ n then a r else 0

def tailProfile (a : ℝ → ℝ) (n : ℕ) (r : ℝ) : ℝ := a r - clip a n r

theorem clip_meas (hm : Measurable a) (n : ℕ) : Measurable (clip a n) :=
  Measurable.ite (measurableSet_le hm.norm measurable_const) hm measurable_const

theorem tail_meas (hm : Measurable a) (n : ℕ) : Measurable (tailProfile a n) :=
  hm.sub (clip_meas hm n)

theorem tail_le (a : ℝ → ℝ) (n : ℕ) (r : ℝ) :
    |tailProfile a n r| ≤ |a r| := by
  unfold tailProfile clip
  split <;> simp

theorem tail_integrable (hm : Measurable a) (hi : Integrable (profile (d:=d) a) volume)
    (n : ℕ) : Integrable (profile (d:=d) (tailProfile a n)) volume :=
  hi.mono ((tail_meas hm n).comp measurable_id.norm).aestronglyMeasurable
    (ae_of_all _ fun z => tail_le a n ‖z‖)

theorem tail_vanish (hm : Measurable a) (hi : Integrable (profile (d:=d) a) volume) :
    Tendsto (fun n => total d (tailProfile a n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => total d (tailProfile a n)) atTop
      (𝓝 (∫ _ : V d, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun z => |a ‖z‖|)
      (fun n => (tail_integrable hm hi n).abs.1) hi.abs
    · intro n
      filter_upwards with z
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact tail_le a n ‖z‖
    filter_upwards with z
    obtain ⟨N,hN⟩ := exists_nat_ge |a ‖z‖|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    change 0 = |tailProfile a n ‖z‖|
    simp [tailProfile,clip,hN.trans (Nat.cast_le.mpr hn)]
  simpa using ht

def scalarRow (a : ℝ → ℝ) (p : V d × V d) (v : V d) : V d := a ‖p.2-p.1‖ • v

theorem scalar_clip (hm : Measurable a) (n : ℕ) :
    Rows (scalarRow (d:=d) (clip a n)) n := by
  refine ⟨Nat.cast_nonneg n,?_,?_,?_⟩
  · exact ((clip_meas hm n).comp (measurable_fst.snd.sub measurable_fst.fst).norm).smul
      measurable_snd
  · intro p v
    rw [scalarRow,norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold clip
    split
    · assumption
    simp
  intro p v u
  rw [scalarRow,scalarRow,real_inner_smul_right,real_inner_smul_right,real_inner_comm]

theorem clipped_limit [IsFiniteMeasure (fieldMeasure Ω)]
    (hm : Measurable a) {u v : ℕ → H Ω}
    (hu : ∀ n, ‖u n‖ ≤ M) (hw : WeakZero u) (hv : ∀ n, ‖v n‖ ≤ N) (j : ℕ) :
    Tendsto (fun n => ∫ p, mixedDensity (clip a j) (v n) (u n) p ∂both Ω) atTop (𝓝 0) := by
  have h := (scalar_clip hm j).mixed_limit hu hw hv
  simpa only [mixed,scalarRow,real_inner_smul_right,mixedDensity,both] using h

theorem signed_limit [IsFiniteMeasure (fieldMeasure Ω)]
    (hm : Measurable a) (hi : Integrable (profile (d:=d) a) volume) {u v : ℕ → H Ω}
    (hu : ∀ n, ‖u n‖ ≤ M) (hw : WeakZero u) (hv : ∀ n, ‖v n‖ ≤ N) :
    Tendsto (fun n => ∫ p, mixedDensity a (v n) (u n) p ∂both Ω) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (tail_vanish hm hi).mul_const (N^2 + M^2)
  rw [zero_mul] at ht
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  have he := Metric.tendsto_nhds.mp (clipped_limit hm hu hw hv j) (ε/2) (half_pos hε)
  filter_upwards [he] with n hn
  have hsplit : mixedDensity a (v n) (u n) =
      mixedDensity (tailProfile a j) (v n) (u n) + mixedDensity (clip a j) (v n) (u n) := by
    ext p
    simp only [Pi.add_apply,mixedDensity,tailProfile]
    ring
  obtain ⟨h1,h2⟩ := mixed_control (tail_meas hm j) (tail_integrable hm hi j) (v n) (u n)
  have hc : Integrable (mixedDensity (clip a j) (v n) (u n)) (both Ω) := by
    refine ((scalar_clip hm j).mixed_integrable (v n) (u n)).congr ?_
    filter_upwards with p
    rw [mixed,scalarRow,real_inner_smul_right,mixedDensity]
  have hne : 0 ≤ total d (tailProfile a j) := integral_nonneg fun _ => abs_nonneg _
  have h3 := h2.trans_lt ((mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hv n) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hu n) 2)) hne).trans_lt hj)
  rw [Real.dist_eq,sub_zero] at hn
  rw [Real.dist_eq,sub_zero,hsplit,integral_add' h1 hc]
  exact (abs_add_le _ _).trans_lt ((add_lt_add h3 hn).trans_eq (add_halves _))

#print axioms signed_limit

end NonLocalLib.Application.P5
