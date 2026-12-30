module

public import NonLocalLib.Application.E7TailCovariance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Vanishing short-bond energy and gradient bounds
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

def washedSlope (n : ℕ) (u : E → ℝ) (x : E) := ∫ z, u z • tip n (x-z)

omit [Nontrivial E] in
theorem washed_int (hu : Integrable u) (n : ℕ) (x : E) :
    Integrable (fun z => u z • tip n (x-z)) := by
  have h := tip_probe (E:=E) n
  exact (h.localG.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hu.locallyIntegrable
    h.grad x)

omit [Nontrivial E] in
theorem washed_field (hu : Integrable u) (n : ℕ) : SlopeField (wash n u) (washedSlope n u) := by
  have h := tip_probe (E:=E) n
  refine ⟨wash_cont n hu.locallyIntegrable,?_,?_⟩
  · exact h.localG.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hu.locallyIntegrable h.grad
  intro x y
  have he : wash n u = fun a => ∫ z, u z * moll n (a-z) := by
    funext a; simp only [wash,smul_eq_mul,mul_comm]
  rw [he,washedSlope,real_inner_comm y,← integral_inner (washed_int hu n x)]
  simp_rw [real_inner_comm _ y]
  simp only [real_inner_smul_left]
  exact h.slope_integral hu x y

omit [Nontrivial E] in
theorem tip_zero (n : ℕ) (e : E) : (∫ z, ⟪tip n z,e⟫) = 0 := by
  have ht := (tip_probe n).pairing (V:=fun _ => 0) (p:=fun _ => 1) e continuous_const
    continuous_const (fun x => by simp [HasLineDerivAt,hasDerivAt_const])
  simpa using ht.symm

omit [Nontrivial E] in
theorem washed_direction (hu : Integrable u) (n : ℕ) (x e : E) :
    ⟪washedSlope n u x,e⟫ = ∫ y, ⟪tip n (-y),e⟫ * (u (x+y)-u x) := by
  have hh := tip_probe (E:=E) n
  have hp : Integrable (fun z => ⟪tip n z,e⟫) :=
    (hh.grad.inner continuous_const).integrable_of_hasCompactSupport (pair_small hh.localG e)
  have hv := washed_int hu n x
  have hg : Integrable (fun z => ⟪u z • tip n (x-z),e⟫) := by
    simpa only [real_inner_comm] using hv.const_inner (𝕜:=ℝ) e
  have he := ((hp.comp_sub_left x).mul_const (u x))
  rw [washedSlope,real_inner_comm e,← integral_inner hv]
  conv_lhs => arg 2; ext z; rw [real_inner_comm]
  rw [← sub_zero (∫ z, ⟪u z • tip n (x-z),e⟫)]
  have hc : (∫ z, ⟪tip n (x-z),e⟫*u x) = 0 := by
    rw [integral_mul_const,integral_sub_left_eq_self (fun z => ⟪tip n z,e⟫),tip_zero,zero_mul]
  rw [← hc,← integral_sub hg he,
    ← integral_add_left_eq_self (fun z => ⟪u z • tip n (x-z),e⟫-⟪tip n (x-z),e⟫*u x) x]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [real_inner_smul_left,show x-(x+y) = -y by abel]
  ring

#print axioms washed_int
#print axioms washed_field
#print axioms tip_zero
#print axioms washed_direction

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

def shortJump (α r : ℝ) (u : E → ℝ) (x : E) :=
  ∫ y in closedBall (0:E) r, atCenter α u x y

def stepBill (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (α r B : ℝ) :=
  (B / (r*r^finrank ℝ E)) / √(r^(-α))

omit [Nontrivial E] in
theorem tip_rail (n : ℕ) (hB : ∀ z : E, ‖tip 0 z‖ ≤ B) (he : ‖e‖ ≤ 1)
    (ha : 0 < α) (u : E → ℝ) (x : E) (hy : y ≠ 0) :
    |⟪tip n (-y),e⟫ * (u (x+y)-u x)| ≤
      stepBill E α (scale n) B * (√((closedBall (0:E) (scale n)).indicator (fun _ => (1:ℝ)) y) *
        √((closedBall (0:E) (scale n)).indicator (atCenter α u x) y)) := by
  have hr := scale_pos n
  have h₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  by_cases h : y ∈ closedBall (0:E) (scale n)
  · rw [indicator_of_mem h,indicator_of_mem h,Real.sqrt_one,one_mul,atCenter,jumpSquare,
      Real.sqrt_mul (by unfold radial; positivity),Real.sqrt_sq_eq_abs,abs_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (tip_bound n hB (-y) he).trans
    rw [mem_closedBall,dist_zero_right] at h
    have ht := Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_nonpos
      (norm_pos_iff.mpr hy) h (neg_nonpos.mpr ha.le))
    unfold stepBill radial
    exact le_trans (le_of_eq (div_mul_cancel₀ _ (by positivity :
      √((scale n)^(-α)) ≠ 0)).symm) (mul_le_mul_of_nonneg_left ht (by positivity))
  · rw [mem_closedBall,dist_zero_right,not_le] at h
    rw [tip_out n (by simpa using h : scale n < ‖-y‖),inner_zero_left,zero_mul,abs_zero]
    unfold stepBill; positivity

theorem short_bound (n : ℕ) (hB : ∀ z : E, ‖tip 0 z‖ ≤ B)
    (ha : 0 < α) (hu : Integrable u) (hj : Integrable (atCenter α u x)) :
    ‖washedSlope n u x‖ ≤ stepBill E α (scale n) B *
      (√(volume.real (closedBall (0:E) (scale n))) * √(shortJump α (scale n) u x)) := by
  have hr := scale_pos n
  have h₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let S := closedBall (0:E) (scale n)
  have hs : MeasurableSet S := measurableSet_closedBall
  have hf : Integrable (S.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const measure_closedBall_lt_top.ne)
  have hp := hj.indicator hs
  have hn (y) : 0 ≤ S.indicator (fun _ => (1:ℝ)) y :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hq (y) : 0 ≤ S.indicator (atCenter α u x) y :=
    indicator_nonneg (fun _ _ => jump_pos ..) _
  obtain ⟨e,he,hv⟩ := norm_direction (washedSlope n u x)
  rw [← hv,washed_direction hu]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  have hout : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  have he' := integral_rail (v:=fun y => ⟪tip n (-y),e⟫ * (u (x+y)-u x)) hf hp hn hq
    (by unfold stepBill; positivity : 0 ≤ stepBill E α (scale n) B)
    (hout.mono fun y hy => tip_rail n hB he ha u x hy)
  rw [integral_indicator hs,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at he'
  exact he'

#print axioms tip_rail
#print axioms short_bound

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

def shortTotal (α r : ℝ) (u : E → ℝ) :=
  ∫ y in closedBall (0:E) r, jumpCost α u y

omit [Nontrivial E] in
theorem shortTotal_nn (α r : ℝ) (u : E → ℝ) :
    0 ≤ shortTotal α r u := integral_nonneg (jump_nonneg _ _)

omit [Nontrivial E] in
theorem shortTotal_le (h : BondEnergy α u) (r : ℝ) :
    shortTotal α r u ≤ jumpTotal α u :=
  setIntegral_le_integral h.integrable (Eventually.of_forall (jump_nonneg α u))

omit [Nontrivial E] in
theorem shortTotal_meas (hu : Measurable (Function.uncurry U)) (α r : ℝ) :
    Measurable (fun t => shortTotal α r (U t)) := by
  have hm : Measurable (fun p : (ℝ × E) × E => jumpSquare α (U p.1.1) p.1.2 p.2) := by
    have h₁ : Measurable (fun p : (ℝ × E) × E => U p.1.1 (p.2+p.1.2)) :=
      hu.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.add (measurable_snd.comp measurable_fst)))
    have h₂ : Measurable (fun p : (ℝ × E) × E => U p.1.1 p.2) :=
      hu.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    unfold jumpSquare radial
    fun_prop
  have ht : Measurable (fun p : ℝ × E => jumpCost α (U p.1) p.2) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  exact ht.stronglyMeasurable.integral_prod_right'.measurable

theorem decay_radius (h : BondEnergy α u) :
    Tendsto (fun n => shortTotal α (scale n) u) atTop (𝓝 0) := by
  have he (n : ℕ) : shortTotal α (scale n) u =
      ∫ y, (closedBall (0:E) (scale n)).indicator (jumpCost α u) y :=
    (integral_indicator measurableSet_closedBall).symm
  simp_rw [he]
  rw [← integral_zero E ℝ]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (h.integrable.indicator measurableSet_closedBall).aestronglyMeasurable)
    h.integrable.norm (fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _) ?_
  have hout : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hout] with y hy
  apply tendsto_const_nhds.congr'
  filter_upwards [scale_zero.eventually (gt_mem_nhds (norm_pos_iff.mpr hy))] with n hn
  exact (indicator_of_notMem (by rw [mem_closedBall,dist_zero_right]; exact not_le.mpr hn)
    (jumpCost α u)).symm

theorem JumpStrip.drop (h : JumpStrip α T U) (hu : Measurable (Function.uncurry U)) :
    Tendsto (fun n => ∫ t, shortTotal α (scale n) (U t) ∂during T) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ:=during T)]
  apply tendsto_integral_of_dominated_convergence _ (fun n =>
    (shortTotal_meas hu _ _).aestronglyMeasurable) h.int
  · intro n
    filter_upwards [h.finite] with t ht
    rw [Real.norm_of_nonneg (shortTotal_nn ..)]
    exact shortTotal_le ht _
  · exact h.finite.mono fun _ ht => decay_radius ht

#print axioms shortTotal_nn
#print axioms shortTotal_le
#print axioms shortTotal_meas
#print axioms decay_radius
#print axioms JumpStrip.drop

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

def slopeFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (B : ℝ) :=
  B^2 * volume.real (ball (0:E) 1)

omit [Nontrivial E] in
theorem slopeFactor_nonneg (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (B : ℝ) :
    0 ≤ slopeFactor E B := by unfold slopeFactor; positivity

omit [Nontrivial E] in
theorem factor_quotient (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (hr : 0 < r) (α B : ℝ) :
    (stepBill E α r B)^2 * volume.real (closedBall (0:E) r) =
      slopeFactor E B / lengthCost E α r := by
  rw [stepBill,div_pow,Real.sq_sqrt (by positivity),Measure.addHaar_real_closedBall volume _ hr.le,
    lengthCost,slopeFactor]
  field_simp

omit [Nontrivial E] in
theorem short_jump_int (hj : BondEnergy α u) (r : ℝ) :
    Integrable (shortJump α r u) ∧ (∫ x, shortJump α r u x) = shortTotal α r u := by
  let S := closedBall (0:E) r
  have hi : Integrable (Function.uncurry (jumpSquare α u)) ((volume.restrict S).prod volume) :=
    hj.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  exact ⟨hi.integral_prod_right,integral_integral_swap hi.swap⟩

theorem slope_budget (hB : ∀ z : E, ‖tip 0 z‖ ≤ B)
    (ha : 0 < α) (hu : Integrable u) (hj : BondEnergy α u) (n : ℕ) :
    Integrable (fun x => ‖washedSlope n u x‖^2) ∧
    (∫ x, ‖washedSlope n u x‖^2) ≤
      slopeFactor E B / lengthCost E α (scale n) * shortTotal α (scale n) u := by
  obtain ⟨hi,he⟩ := short_jump_int hj (scale n)
  let C := slopeFactor E B / lengthCost E α (scale n)
  have hm : Continuous (fun x => ‖washedSlope n u x‖^2) := (washed_field hu n).grad.norm.pow 2
  have hb : ∀ᵐ x ∂volume, ‖washedSlope n u x‖^2 ≤ C*shortJump α (scale n) u x := by
    filter_upwards [hj.center.2.2] with x hx
    apply (pow_le_pow_left₀ (norm_nonneg _) (short_bound n hB ha hu hx) 2).trans_eq
    have hn : 0 ≤ shortJump α (scale n) u x := integral_nonneg fun y => jump_pos α u y x
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hn,← mul_assoc,
      factor_quotient E (scale_pos n)]
  have hh : Integrable (fun x => ‖washedSlope n u x‖^2) := by
    apply (hi.const_mul C).mono' hm.aestronglyMeasurable
    exact hb.mono fun x hx => by rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hh,(integral_mono_ae hh (hi.const_mul C) hb).trans_eq ?_⟩
  rw [integral_const_mul,he]

#print axioms slopeFactor_nonneg
#print axioms factor_quotient
#print axioms short_jump_int
#print axioms slope_budget

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

def gradientAt (n : ℕ) (U : ℝ → E → ℝ) (t : ℝ) := washedSlope n (U t)

def gradientBill (n : ℕ) (U : ℝ → E → ℝ) (x : ℝ × E) :=
  ‖gradientAt n U x.1 x.2‖^2

omit [Nontrivial E] in
theorem gradient_meas (hm : Measurable (Function.uncurry U)) (n : ℕ) :
    Measurable (Function.uncurry (gradientAt n U)) := by
  have hv : Measurable (fun p : (ℝ × E) × E => U p.1.1 p.2) :=
    hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hh : Measurable (fun p : (ℝ × E) × E => tip n (p.1.2-p.2)) :=
    (tip_probe n).grad.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  exact (hv.smul hh).stronglyMeasurable.integral_prod_right'.measurable

omit [Nontrivial E] in
theorem JumpStrip.short (h : JumpStrip α T U) (hu : Measurable (Function.uncurry U)) (r : ℝ) :
    Integrable (fun t => shortTotal α r (U t)) (during T) := by
  apply h.int.mono' (shortTotal_meas hu α r).aestronglyMeasurable
  filter_upwards [h.finite] with t ht
  rw [Real.norm_of_nonneg (shortTotal_nn ..)]
  exact shortTotal_le ht _

theorem gradient_cost (hB : ∀ z : E, ‖tip 0 z‖ ≤ B)
    (hu : Data L M T U Zw) (ha : 0 < α) (hj : JumpStrip α T U) (n : ℕ) :
    Integrable (gradientBill n U) (strip T E) ∧
    (∫ q, gradientBill n U q ∂strip T E) ≤
      slopeFactor E B / lengthCost E α (scale n) *
        ∫ t, shortTotal α (scale n) (U t) ∂during T := by
  have hh := (hj.short hu.meas (scale n)).const_mul (slopeFactor E B / lengthCost E α (scale n))
  have hm : Measurable (gradientBill n U) := (gradient_meas hu.meas n).norm.pow_const _
  have h₁ : ∀ᵐ t ∂during T, Integrable (fun x => gradientBill n U (t,x)) ∧
      (∫ x, gradientBill n U (t,x)) ≤
        slopeFactor E B / lengthCost E α (scale n) * shortTotal α (scale n) (U t) := by
    filter_upwards [hj.finite,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht hs
    exact slope_budget hB ha (hu.raw t (Ioc_subset_Icc_self hs)).int ht n
  have hi : Integrable (gradientBill n U) (strip T E) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨h₁.mono fun _ h => h.1,?_⟩
    apply hh.mono' hm.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards [h₁] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hn : ∀ x, 0 ≤ gradientBill n U (t,x) := fun _ => sq_nonneg _
    simp_rw [Real.norm_of_nonneg (hn _)]
    exact ht.2
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi,← integral_const_mul]
  exact integral_mono_ae hi.integral_prod_left hh (h₁.mono fun _ h => h.2)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem length_eq (hr : 0 < r) (s : ℝ) :
    lengthCost E (order E s) r = r^(2*s) := by
  unfold lengthCost order
  rw [← Real.rpow_two,← Real.rpow_natCast,← Real.rpow_add hr,← Real.rpow_add hr]
  ring_nf

#print axioms gradient_meas
#print axioms JumpStrip.short
#print axioms gradient_cost
#print axioms length_eq

end NonLocalLib.Application.E7Fifth.Viscous
