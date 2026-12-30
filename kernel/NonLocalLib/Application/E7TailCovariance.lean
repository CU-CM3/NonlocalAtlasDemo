module

public import NonLocalLib.Application.E7TailMotion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The cost of spatial covariance at small scales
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

def centered (n : ℕ) (u : E → ℝ) (Z : E → E) (x y : E) :=
  moll n (x-y) • (u y-wash n u x) • (Z y-Z x)

omit [Nontrivial E] in
theorem centered_integral (hu : Raw L M u) (hz : MemLp Z 2 volume) (n : ℕ) (x : E) :
    Integrable (centered n u Z x) ∧
    (∫ y, centered n u Z x y) = error (wash n u) (wash n Z) (wash n (carried u Z)) x := by
  let w := wash n u x
  let m := fun y => (moll n (x-y))
  let f := fun y => m y • carried u Z y - w • m y • Z y
  let g := fun y => (m y • u y - w * m y) • Z x
  have ha := wash_section n ((hu.carried_two hz).locallyIntegrable (by norm_num)) x
  have hb : Integrable (fun y => w • moll n (x-y) • Z y) := (wash_section n (hz.locallyIntegrable (by norm_num)) x).smul w
  have hc := wash_section n hu.int.locallyIntegrable x
  have hd := (moll_mass n x).1.const_mul w
  have hf : Integrable f := ha.sub hb
  have hg : Integrable g := (hc.sub hd).smul_const _
  have he : centered n u Z x = fun y => f y - g y := by
    funext y
    dsimp only [f,g,w,m,centered,carried]
    simp only [smul_sub,sub_smul,smul_smul,smul_eq_mul,mul_comm (wash n u x)]
  have h₁ : (∫ y, f y) = error (wash n u) (wash n Z) (wash n (carried u Z)) x := by
    unfold f m
    rw [integral_sub ha hb,integral_smul w]
    rfl
  have h₂ : (∫ y, g y) = 0 := by
    unfold g m
    rw [integral_smul_const,integral_sub hc hd,integral_const_mul,(moll_mass n x).2,mul_one]
    change (w-w) • Z x = 0
    simp
  rw [he,integral_sub hf hg,h₁,h₂,sub_zero]
  exact ⟨hf.sub hg,rfl⟩

omit [Nontrivial E] in
theorem centered_bound (hu : Raw L M u) (hz : MemLp Z 2 volume)
    (n : ℕ) (x : E) (hf : LocallyIntegrable f)
    (h : ∀ᵐ y ∂volume, ‖y-x‖ ≤ scale n → ‖Z y-Z x‖ ≤ B * (f y+f x)) :
    ‖error (wash n u) (wash n Z) (wash n (carried u Z)) x‖ ≤
      (L*B) * (wash n f x + f x) := by
  obtain ⟨hi,he⟩ := centered_integral hu hz n x
  have hw := (hu.average n).bounds x
  have hf' := wash_section n hf x
  have hc := (moll_mass n x).1.mul_const (f x)
  rw [← he]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae hi.norm ((hf'.add hc).const_mul (L*B)) ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hf' hc,integral_mul_const,(moll_mass n x).2,one_mul]
    rfl
  filter_upwards [hu.bounds,h] with y hy ht
  simp only [centered,Pi.add_apply,norm_smul,smul_eq_mul]
  by_cases hn : moll n (x-y) = 0
  · simp [hn]
  have hs : x-y ∈ Function.support (moll n) := hn
  rw [moll,ContDiffBump.support_normed_eq,mem_ball,dist_zero_right,norm_sub_rev] at hs
  have hp : 0 ≤ moll n (x-y) := (bump E n).nonneg_normed _
  have he' : ‖u y-wash n u x‖ ≤ L := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hy.1,hy.2,hw.1,hw.2]
  rw [Real.norm_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul he' (ht hs.le)
    (norm_nonneg _) (hw.1.trans hw.2)) hp).trans_eq (by ring)

#print axioms centered_integral
#print axioms centered_bound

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

omit [Nontrivial E] in
theorem wash_scalar_square (hz : MemLp p 2 volume) (n : ℕ) (x : E) :
    ‖wash n p x‖^2 ≤ wash n (fun y => ‖p y‖^2) x := by
  let w := wash n p x
  have hZ := (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  have hu := wash_section n (hz.locallyIntegrable (by norm_num)) x
  have hv := wash_section n hZ.locallyIntegrable x
  have hf := (moll_mass n x).1.mul_const (‖w‖^2)
  have ht : (∫ y, 2*⟪w,moll n (x-y) • p y⟫) ≤
      ∫ y, moll n (x-y) * ‖w‖^2 + moll n (x-y) • ‖p y‖^2 := by
    refine integral_mono ((hu.const_inner w).const_mul 2) (hf.add hv) ?_
    intro y
    dsimp only
    rw [real_inner_smul_right,smul_eq_mul]
    have hnn : 0 ≤ moll n (x-y) := (bump E n).nonneg_normed _
    have h := norm_sub_sq_real w (p y)
    linarith only [mul_nonneg hnn (show 0 ≤ ‖w‖^2-2*⟪w,p y⟫+‖p y‖^2 from
      h ▸ sq_nonneg (‖w-p y‖))]
  rw [integral_const_mul,integral_inner hu,integral_add hf hv,integral_mul_const,
    (moll_mass n x).2] at ht
  change 2*⟪w,w⟫ ≤ 1 * ‖w‖^2 + wash n (fun y => ‖p y‖^2) x at ht
  rw [real_inner_self_eq_norm_sq] at ht
  change ‖w‖^2 ≤ _
  linarith only [ht]

omit [Nontrivial E] in
theorem mismatch_budget (h : Raw L M u) (hz : MemLp Z 2 volume)
    (hf : MemLp f 2 volume) (n : ℕ)
    (hb : ∀ᵐ x ∂volume, ‖error (wash n u) (wash n Z) (wash n (carried u Z)) x‖ ≤
      B * (wash n f x + f x)) :
    (∫ x, mismatch n u Z x) ≤ (4 * B^2) * ∫ x, ‖f x‖^2 := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hw := wash_integrable n hi
  apply (integral_mono_ae (h.mismatch_int hz n) ((hw.add hi).const_mul (2*B^2)) ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hw hi,wash_integral n hi]
    ring
  filter_upwards [hb] with x hx
  apply (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans
  rw [mul_pow,Pi.add_apply]
  have h₁ := wash_scalar_square hf n x
  rw [Real.norm_eq_abs,sq_abs] at h₁
  rw [Real.norm_eq_abs,sq_abs]
  have h₂ : (wash n f x + f x)^2 ≤ 2 * (wash n (fun x => ‖f x‖^2) x+f x ^ 2) := by
    linarith only [h₁,sq_nonneg (wash n f x-f x)]
  exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg B)).trans_eq (by ring)

#print axioms wash_scalar_square
#print axioms mismatch_budget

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

def covarianceFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (L α c : ℝ) :=
  4 * (L*movement α c)^2 * ∫ y : E, gain 2 α y

omit [Nontrivial E] in
theorem charge_integral (hi : Integrable (gain 2 α : E → ℝ)) (h : BondEnergy α u)
    (hr : 0 < r) :
    (∫ x, ‖chargeAt α r u x‖^2) =
      (lengthCost E α r * ∫ y : E, gain 2 α y) * jumpTotal α u := by
  have hn : 0 ≤ ∫ y : E, rent α r y :=
    integral_nonneg (fun y => by unfold rent radial; positivity)
  simp only [chargeAt,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt (localJump_nn ..)]
  rw [integral_const_mul,(rent_scale hr hi).2,h.center.2.1]

theorem mismatch_bill (hu : Raw L M u) (hs : subcritical E s) (hD : 0 < D)
    (hp : WeakGradient (potentialAt (Dissipation.order E s) D u) Z)
    (hz : MemLp Z 2 volume) (hj : BondEnergy (order E s) u) (n : ℕ) :
    (∫ x, mismatch n u Z x) ≤ covarianceFactor E L (order E s) (transportFactor E s D) *
      lengthCost E (order E s) (scale n) * jumpTotal (order E s) u := by
  have hr : 0 < scale n := by unfold scale; positivity
  have hi := hs.weights.1
  rw [show order E s = Dissipation.order E s + 2 by unfold order Dissipation.order; ring] at hi hj ⊢
  have hl := motion_ae hi (sub_pos.mpr hs.2) hu.int hu.meas hp (hz.locallyIntegrable (by norm_num))
    hj hr hD
  have hm := charge_two hj (scale n)
  have ha := mismatch_budget hu hz hm n (hl.mono fun x hx =>
    centered_bound hu hz n x (hm.locallyIntegrable (by norm_num)) hx)
  rw [charge_integral hi hj hr] at ha
  exact ha.trans_eq (by unfold covarianceFactor transportFactor; ring)

theorem covariance_bill (hu : Data L M T U Zw)
    (hs : subcritical E s) (hD : 0 < D)
    (hp : ∀ᵐ t ∂during T, WeakGradient (potentialAt (Dissipation.order E s) D (U t)) (Zw t))
    (hj : JumpStrip (order E s) T U) (n : ℕ) :
    (∫ q, costError U Zw n q ∂strip T E) ≤
      covarianceFactor E L (order E s) (transportFactor E s D) *
        lengthCost E (order E s) (scale n) * ∫ t, jumpTotal (order E s) (U t) ∂during T := by
  rw [integral_prod _ (hu.finite n),← integral_const_mul]
  apply integral_mono_ae (hu.finite n).integral_prod_left (hj.int.const_mul _)
  filter_upwards [hp,hj.finite,hu.square,ae_restrict_mem (μ:=volume) measurableSet_Ioc]
    with t hv hb hz ht
  exact mismatch_bill (hu.raw t (Ioc_subset_Icc_self ht)) hs hD hv hz hb n

#print axioms charge_integral
#print axioms mismatch_bill
#print axioms covariance_bill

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

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem bump_scale (n : ℕ) (x : E) :
    bump E n x = bump E 0 ((scale n)⁻¹ • x) := by
  rw [ContDiffBump.apply,ContDiffBump.apply]
  have hp := scale_pos n
  simp only [bump,show scale 0 = 1 by simp [scale],sub_zero,smul_smul]
  have hl : scale n / (scale n/2) = (1:ℝ)/(1/2) := by field_simp
  have hq : (scale n/2)⁻¹ = ((1:ℝ)/2)⁻¹ * (scale n)⁻¹ := by field_simp
  rw [hl,hq]

omit [Nontrivial E] in
theorem moll_scale (n : ℕ) (x : E) :
    moll n x = ((scale n)^(finrank ℝ E))⁻¹ * moll 0 ((scale n)⁻¹ • x) := by
  have hp := scale_pos n
  rw [moll,moll,ContDiffBump.normed_def,ContDiffBump.normed_def]
  simp_rw [bump_scale n]
  rw [Measure.integral_comp_smul (μ:=volume) (fun z : E => bump E 0 z),smul_eq_mul,
    inv_pow,inv_inv,abs_of_pos (by positivity)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

omit [Nontrivial E] in
theorem tip_scale (n : ℕ) (x e : E) :
    ⟪tip n x,e⟫ = ((scale n)^(finrank ℝ E))⁻¹ *
      ((scale n)⁻¹ * ⟪tip 0 ((scale n)⁻¹ • x),e⟫) := by
  apply ((tip_probe n).line x e).unique
  have ht := (tip_probe 0).line ((scale n)⁻¹ • x) ((scale n)⁻¹ • e)
  rw [real_inner_smul_right] at ht
  unfold HasLineDerivAt at ht ⊢
  apply (ht.const_mul _).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [moll_scale n,smul_add,smul_comm ((scale n)⁻¹) t]

omit [Nontrivial E] in
theorem tip_out (n : ℕ) (hx : scale n < ‖x‖) : tip n x = 0 := by
  have ho : x ∉ tsupport (moll n) := by
    rw [moll,ContDiffBump.tsupport_normed_eq,mem_closedBall,dist_zero_right]
    exact not_le.mpr hx
  rw [tip,fderiv_of_notMem_tsupport ℝ ho,map_zero]

omit [Nontrivial E] in
theorem tip_bound (n : ℕ) (hB : ∀ z : E, ‖tip 0 z‖ ≤ B) (x : E) (he : ‖e‖ ≤ 1) :
    |⟪tip n x,e⟫| ≤ B / (scale n*(scale n)^finrank ℝ E) := by
  have hp := scale_pos n
  rw [tip_scale,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < ((scale n)^finrank ℝ E)⁻¹),
    abs_of_pos (by positivity : 0 < (scale n)⁻¹)]
  have h := ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) he)).trans (hB ((scale n)⁻¹ • x))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ (scale n)⁻¹)) (by positivity : 0 ≤ ((scale n)^finrank ℝ E)⁻¹)).trans_eq
      (by field_simp)

#print axioms scale_pos
#print axioms bump_scale
#print axioms moll_scale
#print axioms tip_scale
#print axioms tip_out
#print axioms tip_bound

end NonLocalLib.Application.E7Fifth.Viscous
