module

public import NonLocalLib.Application.E6ContinueMollify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Removing spatial cutoffs from bounded L² tests

The cutoff is one on a ball and linear in the distance across the
next unit shell. Its increments are bounded by the minimum of the
jump length and one. This is integrable after squaring against the
jump density at each fixed endpoint.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Density

open E6TimePairing E6Conservation E12Energy Module Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c K B : ℝ} {f w : E → ℝ}
    {G H : Energy (jumps μ σ c)}

def roof (n : ℕ) (r : ℝ) := max 0 (min 1 (n+1-r))

theorem roof_bound (n : ℕ) (r : ℝ) : 0 ≤ roof n r ∧ roof n r ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem roof_lip (n : ℕ) (r s : ℝ) : |roof n r-roof n s| ≤ |r-s| := by
  have h₀ := le_abs_self (r-s)
  have h₁ := neg_le_abs (r-s)
  unfold roof
  rw [abs_le]
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith

theorem crossing {a b x y d : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : |a-b| ≤ d) :
    (a*x-b*y)^2 ≤ 2*(x-y)^2 + 2*d^2*(x^2+y^2) := by
  have h₀ : a^2 ≤ 1 := pow_le_one₀ ha ha'
  have h₁ : (a-b)^2 ≤ d^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (x-y)),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg y),mul_nonneg (sq_nonneg d) (sq_nonneg x),
    sq_nonneg (a*(x-y)-(a-b)*y)]

theorem edge_majorant (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (hw : Measurable w) (hi : Integrable (fun x => (w x)^2) μ) :
    Integrable (fun z => (min ‖z.1-z.2‖ 1)^2*((w z.1)^2+(w z.2)^2)) (jumps μ σ c) := by
  let a := exponent E σ
  have hg : Integrable (gain 2 a) μ :=
    gain_int μ (lt_add_of_pos_right _ hσ.1) (add_lt_add_right hσ.2 _)
  have hg' := pair_int (hw.pow_const _) hi hg
  let D := fun z : E × E => ENNReal.ofReal (c*radial a (z.1-z.2))
  have hD : Measurable D := by unfold D radial; fun_prop
  have hD' : ∀ᵐ z ∂μ.prod μ, D z < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  change Integrable _ ((μ.prod μ).withDensity D)
  apply (integrable_withDensity_iff_integrable_smul' hD hD').mpr
  apply (hg'.const_mul c).congr
  refine Eventually.of_forall fun z => ?_
  simp only [D,smul_eq_mul,ENNReal.toReal_ofReal (mul_nonneg hc.le (rad_nn _ _)),gain,rpow_two]
  ring

theorem spatial (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (h : SmoothIdentity μ (jumps μ σ c) f H)
    (hf : Integrable f μ) (hw : Lift (jumps μ σ c) w G)
    (hb : ∀ x, |w x| ≤ B) (hi : Integrable (fun x => (w x)^2) μ) :
    E5Tests.dual μ f w = ⟪H,G⟫ := by
  let g := fun n : ℕ => fun x : E => roof n ‖x‖*w x
  have hg (n : ℕ) : Measurable (g n) := by
    have hm := hw.meas
    unfold g roof
    fun_prop
  have hK (n : ℕ) (x : E) : |g n x| ≤ B := by
    unfold g
    rw [abs_mul,abs_of_nonneg (roof_bound _ _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (roof_bound _ _).2).trans (hb x)
  have hs (n : ℕ) : HasCompactSupport (g n) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) (n+1))
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    apply le_of_not_gt
    intro h'
    apply hx
    change roof n ‖x‖ * w x = 0
    rw [roof,max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h'.le)),zero_mul]
  let C := fun z : E × E => 2*(inc w z)^2 + 2*((min ‖z.1-z.2‖ 1)^2*((w z.1)^2+(w z.2)^2))
  have hC : Integrable C (jumps μ σ c) :=
    ((square hw).1.const_mul 2).add ((edge_majorant hσ hc hw.meas hi).const_mul 2)
  have h₁ (n : ℕ) (z : E × E) : (inc (g n) z)^2 ≤ C z := by
    have hr : |roof n ‖z.1‖-roof n ‖z.2‖| ≤ min ‖z.1-z.2‖ 1 := by
      refine le_min ((roof_lip _ _ _).trans (abs_norm_sub_norm_le _ _)) ?_
      rw [abs_le]
      constructor <;> linarith [(roof_bound n ‖z.1‖).1,(roof_bound n ‖z.1‖).2,
        (roof_bound n ‖z.2‖).1,(roof_bound n ‖z.2‖).2]
    unfold C
    rw [← mul_assoc (2:ℝ)]
    exact crossing (roof_bound _ _).1 (roof_bound _ _).2 hr
  have h₂ (n : ℕ) : ∃ P, Lift (jumps μ σ c) (g n) P ∧ ‖P‖^2 ≤ ∫ z, C z ∂jumps μ σ c := by
    have hm : Measurable (inc (g n)) :=
      ((hg n).comp measurable_fst).sub ((hg n).comp measurable_snd)
    have hj : Integrable (fun z => inc (g n) z ^ 2) (jumps μ σ c) :=
      hC.mono' (hm.pow_const _).aestronglyMeasurable (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact h₁ n z)
    have hp := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hj
    have hl : Lift (jumps μ σ c) (g n) (hp.toLp _) := ⟨hg n,hp.coeFn_toLp⟩
    exact ⟨_,hl,(square hl).2.symm.trans_le (integral_mono hj hC (h₁ n))⟩
  choose P hp he using h₂
  apply pass (withDensity_absolutelyContinuous _ _) hf hw hp hK he _
    (fun n => compact h hf (hp n) (hK n) (hs n))
  refine Eventually.of_forall fun x => ?_
  apply tendsto_const_nhds.congr'
  obtain ⟨N,hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hx : 1 ≤ (n:ℝ)+1-‖x‖ := by linarith [hN.trans (Nat.cast_le.mpr hn)]
  change w x = roof n ‖x‖*w x
  rw [roof,min_eq_left hx,max_eq_right zero_le_one,one_mul]

#print axioms spatial

end Density

end NonLocalLib.Application.E6Continue
