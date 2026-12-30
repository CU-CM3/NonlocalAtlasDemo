module

public import NonLocalLib.Application.E7TailCut
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Local and remote contributions to velocity increments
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

def atCenter (α : ℝ) (u : E → ℝ) (x y : E) := jumpSquare α u y x

def localJump (α : ℝ) (u : E → ℝ) (x : E) := ∫ y, atCenter α u x y

def chargeAt (α r : ℝ) (u : E → ℝ) (x : E) :=
  √(∫ y : E, rent α r y)*√(localJump α u x)

omit [Nontrivial E] in
theorem BondEnergy.center (h : BondEnergy α u) :
    Integrable (localJump α u) ∧ (∫ x, localJump α u x) = jumpTotal α u ∧
      ∀ᵐ x ∂volume, Integrable (atCenter α u x) :=
  ⟨h.integral_prod_right,integral_integral_swap h.swap,h.prod_left_ae⟩

omit [Nontrivial E] in
theorem localJump_nn (α : ℝ) (u : E → ℝ) (x : E) : 0 ≤ localJump α u x :=
  integral_nonneg fun y => jump_pos α u y x

omit [Nontrivial E] in
theorem chargeAt_nn (α r : ℝ) (u : E → ℝ) (x : E) : 0 ≤ chargeAt α r u x := by
  unfold chargeAt; positivity

theorem increment_bound (hr : 0 < r) (hi : Integrable (gain 2 α : E → ℝ))
    (hu : Integrable (atCenter α u x)) (hM : 0 ≤ M)
    (h : ∀ y, y ≠ 0 → |p y| ≤ M*cushion α r y) :
    |∫ y, p y * (u (x+y)-u x)| ≤ M * chargeAt α r u x := by
  rw [← Real.norm_eq_abs]
  have hn (y : E) : 0 ≤ rent α r y := by unfold rent radial; positivity
  apply integral_rail (rent_scale hr hi).1 hu hn (fun y => jump_pos α u y x) hM
  have hout : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hout] with y hy
  rw [Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul_of_nonneg_right (h y hy) (abs_nonneg _)).trans_eq
  have h₁ : 0 ≤ radial α y := by unfold radial; positivity
  have h₂ : 0 ≤ min ‖y‖ r := le_min (norm_nonneg _) hr.le
  rw [rent,atCenter,jumpSquare,Real.sqrt_mul h₁,Real.sqrt_mul h₁,Real.sqrt_sq h₂,
    Real.sqrt_sq_eq_abs,cushion]
  linarith only [congrArg (fun q => M*q*min ‖y‖ r*|u (x+y)-u x|) (Real.sq_sqrt h₁)]

#print axioms BondEnergy.center
#print axioms localJump_nn
#print axioms chargeAt_nn
#print axioms increment_bound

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

def patch (α a b : ℝ) (e y : E) := capped α a e y - capped α b e y

def across (κ : E → ℝ) (u : E → ℝ) (x : E) := ∫ y, κ y * u (x+y)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem capped_cont (hr : 0 < r) (α : ℝ) (e : E) :
    Continuous (capped α r e) :=
  (continuous_const.inner continuous_id).mul
    ((continuous_const.max continuous_norm).rpow_const (fun _ =>
      Or.inl (ne_of_gt (hr.trans_le (le_max_left ..)))))

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem patch_ready (ha : 0 < a) (hb : 0 < b) (α : ℝ) (e : E) :
    Continuous (patch α a b e) ∧ HasCompactSupport (patch α a b e) := by
  refine ⟨(capped_cont ha α e).sub (capped_cont hb α e),?_⟩
  apply HasCompactSupport.intro (isCompact_closedBall (0:E) (max a b))
  intro x hx
  rw [mem_closedBall,dist_zero_right,not_le,max_lt_iff] at hx
  rw [patch,capped,capped,max_eq_right hx.1.le,max_eq_right hx.2.le,sub_self]

omit [Nontrivial E] in
theorem patch_mass (α a b : ℝ) (e : E) : (∫ y, patch α a b e y) = 0 := by
  have h (y : E) : patch α a b e (-y) = -patch α a b e y := by
    simp only [patch,capped,norm_neg,inner_neg_right]; ring
  have hi := integral_neg_eq_self (patch α a b e) (μ:=volume)
  simp_rw [h,integral_neg] at hi
  linarith

omit [Nontrivial E] in
theorem across_int (hu : Integrable u) (hc : Continuous p) (hh : HasCompactSupport p)
    (x : E) : Integrable (fun y => p y * u (x+y)) := by
  exact cut_pair hc hh (hu.comp_add_left x)

omit [Nontrivial E] in
theorem across_zero (hu : Integrable u) (hc : Continuous p) (hh : HasCompactSupport p)
    (h0 : (∫ y, p y) = 0) (x : E) :
    across p u x = ∫ y, p y * (u (x+y)-u x) := by
  simp only [mul_sub]
  rw [integral_sub (across_int hu hc hh x)
    ((hc.integrable_of_hasCompactSupport hh).mul_const (u x)),integral_mul_const,h0,zero_mul,sub_zero]
  rfl

omit [Nontrivial E] in
theorem across_sub (hu : Integrable u) (hc : Continuous p) (hh : HasCompactSupport p)
    (x h : E) :
    across p u (x+h) - across p u x = across (fun y => p (y-h)-p y) u x := by
  have he : across p u (x+h) = ∫ y, p (y-h) * u (x+y) := by
    rw [← integral_add_right_eq_self (fun y => p (y-h)*u (x+y)) h]
    simp only [add_comm _ h,add_sub_cancel_left,← add_assoc]
    rfl
  have hg : HasCompactSupport (fun y => p (y-h)) := hh.comp_homeomorph (Homeomorph.subRight h)
  have hct : Continuous (fun y => p (y-h)) := hc.comp (continuous_id.sub continuous_const)
  rw [he]
  unfold across
  simp only [sub_mul]
  exact (integral_sub (across_int hu hct hg x) (across_int hu hc hh x)).symm

#print axioms capped_cont
#print axioms patch_ready
#print axioms patch_mass
#print axioms across_int
#print axioms across_zero
#print axioms across_sub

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

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem patch_bound (ha : 1 ≤ α) (he : ‖e‖ ≤ 1) (hy : y ≠ 0)
    (hb0 : 0 < b) (h : a ≤ b) :
    |patch α a b e y| ≤ cushion α b y := by
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hh : 0 < max a ‖y‖ := hp.trans_le (le_max_right ..)
  have hv : 0 < max b ‖y‖ := hp.trans_le (le_max_right ..)
  rcases le_total b ‖y‖ with hb | hb
  · rw [patch,capped,capped,max_eq_right hb,max_eq_right (h.trans hb),sub_self,abs_zero,cushion,
      min_eq_right hb]
    exact mul_nonneg (by unfold radial; positivity) (by positivity)
  rw [patch,capped,capped,← mul_sub,abs_mul,abs_of_nonneg
    (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hh (max_le_max h le_rfl) (by linarith))),
    cushion,min_eq_left hb,mul_comm (radial α y)]
  have he' := (abs_real_inner_le_norm e y).trans (mul_le_of_le_one_left hp.le he)
  have h₁ := Real.rpow_le_rpow_of_nonpos hp (le_max_right a ‖y‖) (show -α ≤ 0 by linarith)
  exact mul_le_mul he' ((sub_le_self _ (Real.rpow_nonneg hv.le _)).trans h₁)
    (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hh (max_le_max h le_rfl) (by linarith))) hp.le

theorem patch_inner (ha : 1 ≤ α) (he : ‖e‖ ≤ 1) (hr : 0 < r) (hε : ε ∈ Ioc 0 r)
    (hi : Integrable (gain 2 α : E → ℝ)) (hu : Integrable u)
    (hj : Integrable (atCenter α u x)) :
    |across (patch α ε r e) u x| ≤ chargeAt α r u x := by
  obtain ⟨hc,hh⟩ := patch_ready hε.1 hr α e
  rw [across_zero hu hc hh (patch_mass ..)]
  exact (increment_bound hr hi hj zero_le_one
    (fun y hy => (patch_bound ha he hy hr hε.2).trans_eq (one_mul _).symm)).trans_eq (one_mul _)

theorem patch_outer (ha : 1 ≤ α) (he : ‖e‖ ≤ 1) (hr : 0 < r) (hR : r ≤ R)
    (hi : Integrable (gain 2 α : E → ℝ)) (hu : Integrable u)
    (hj : Integrable (atCenter α u x)) (hh : ‖h₀‖ ≤ r) :
    |across (patch α r R e) u (x+h₀) - across (patch α r R e) u x| ≤
      2*factor α*chargeAt α r u x := by
  obtain ⟨hc,hk⟩ := patch_ready hr (hr.trans_le hR) α e
  let p := patch α r R e
  have ht : Continuous (fun y => p (y-h₀)) := hc.comp (continuous_id.sub continuous_const)
  have hs : HasCompactSupport (fun y => p (y-h₀)) := hk.comp_homeomorph (Homeomorph.subRight h₀)
  have hz : (∫ y, p (y-h₀)-p y) = 0 := by
    rw [integral_sub (ht.integrable_of_hasCompactSupport hs)
      (hc.integrable_of_hasCompactSupport hk),integral_sub_right_eq_self,sub_self]
  have hp := factor_ge ha
  rw [across_sub hu hc hk,across_zero (p:=fun y => patch α r R e (y-h₀) - patch α r R e y) hu (ht.sub hc) (hs.sub hk) hz]
  apply increment_bound hr hi hj (by linarith)
  intro y hy
  dsimp only [p,patch]
  rw [sub_sub_sub_comm]
  exact ((abs_sub _ _).trans (add_le_add (capped_limit ha hr le_rfl he hy hh)
    (capped_limit ha hr hR he hy hh))).trans_eq (by ring)

omit [Nontrivial E] in
theorem across_split (hε : 0 < ε) (hr : 0 < r) (hR : 0 < R) (hu : Integrable u)
    (α : ℝ) (e x : E) :
    across (patch α ε R e) u x = across (patch α ε r e) u x + across (patch α r R e) u x := by
  obtain ⟨hc,hh⟩ := patch_ready hε hr α e
  obtain ⟨hv,hk⟩ := patch_ready hr hR α e
  unfold across
  rw [← integral_add (across_int hu hc hh x) (across_int hu hv hk x)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by unfold patch; ring

theorem patch_shift (ha : 1 ≤ α) (he : ‖e‖ ≤ 1) (hr : 0 < r) (hR : r ≤ R)
    (hε : ε ∈ Ioc 0 r) (hi : Integrable (gain 2 α : E → ℝ)) (hu : Integrable u)
    (hj : Integrable (atCenter α u x)) (hy : Integrable (atCenter α u z)) (hh : ‖z-x‖ ≤ r) :
    |across (patch α ε R e) u z - across (patch α ε R e) u x| ≤
      (1+2*factor α)*(chargeAt α r u z + chargeAt α r u x) := by
  have ht := patch_outer ha he hr hR hi hu hj hh
  rw [add_sub_cancel] at ht
  rw [across_split hε.1 hr (hr.trans_le hR) hu α e z,
    across_split hε.1 hr (hr.trans_le hR) hu α e x,add_sub_add_comm]
  apply (abs_add_le ..).trans
  have h₁ := (abs_sub ..).trans (add_le_add
    (patch_inner ha he hr hε hi hu hy) (patch_inner ha he hr hε hi hu hj))
  have hf : 0 ≤ factor α := zero_le_one.trans (factor_ge ha)
  linarith only [h₁,ht,mul_nonneg hf (chargeAt_nn α r u z)]

#print axioms patch_bound
#print axioms patch_inner
#print axioms patch_outer
#print axioms across_split
#print axioms patch_shift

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
theorem across_fubini (hu : Integrable u) (hm : Measurable u) (hf : Continuous f)
    (hh : HasCompactSupport f) (hp : Continuous p) (hs : HasCompactSupport p) :
    Integrable (fun x => f x * across p u x) ∧
    (∫ x, f x * across p u x) = ∫ y, p y * ∫ z, u z * f (z-y) := by
  let g := fun v : E × E => p v.1 * (u (v.2+v.1) * f v.2)
  obtain ⟨B,hB⟩ := hh.exists_bound_of_continuous hf
  have hp' := hp.integrable_of_hasCompactSupport hs (μ:=volume)
  have hg : Measurable g := by unfold g; fun_prop
  have h₁ (y) : Integrable (fun x => g (y,x)) := by
    exact Integrable.const_mul ((hu.comp_add_right y).mul_bdd hf.aestronglyMeasurable
      (Eventually.of_forall hB)) (p y)
  have h₂ : Integrable g (volume.prod volume) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall h₁,?_⟩
    apply (hp'.norm.mul_const ((∫ z, ‖u z‖)*B)).mono'
      hg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    have hq := (((hu.comp_add_right y).norm.mul_const B).const_mul ‖p y‖)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    apply (integral_mono (h₁ y).norm hq ?_).trans_eq
    · rw [integral_const_mul,integral_mul_const,integral_add_right_eq_self (fun z => ‖u z‖)]
    intro x
    simp only [g,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)) (norm_nonneg _)
  have he (x) : f x * across p u x = ∫ y, g (y,x) := by
    rw [across,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by unfold g; ring
  have ha (y) : p y * (∫ z, u z * f (z-y)) = ∫ x, g (y,x) := by
    rw [← integral_add_right_eq_self (fun z => u z * f (z-y)) y,← integral_const_mul]
    simp only [g,add_sub_cancel_right]
  simp_rw [he,ha]
  exact ⟨h₂.integral_prod_right,integral_integral_swap h₂.swap⟩

omit [Nontrivial E] in
theorem patch_dual (hu : Integrable u) (hm : Measurable u) (hf : Continuous f)
    (hh : HasCompactSupport f) (ha : 0 < a) (hb : 0 < b) (α : ℝ) (e : E) :
    2*(∫ x, f x * across (patch α a b e) u x) =
      ∫ y, patch α a b e y * ∫ z, u z * (f (z-y)-f (z+y)) := by
  let p := patch α a b e
  obtain ⟨hc,hk⟩ := patch_ready ha hb α e
  rw [(across_fubini hu hm hf hh hc hk).2]
  have hq (y : E) : Integrable (fun z => u z * f (z-y)) := by
    obtain ⟨B,hB⟩ := hh.exists_bound_of_continuous hf
    exact hu.mul_bdd (hf.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun z => hB _)
  let v := fun y => p y * ∫ z, u z * f (z-y)
  obtain ⟨B,hB⟩ := hh.exists_bound_of_continuous hf
  have hi : Integrable v := by
    have ht : Measurable (fun q : E × E => u q.2 * f (q.2-q.1)) := by fun_prop
    have hv : Measurable v := hc.measurable.mul
      ht.stronglyMeasurable.integral_prod_right'.measurable
    apply ((hc.integrable_of_hasCompactSupport hk).norm.mul_const ((∫ z, ‖u z‖)*B)).mono'
      hv.aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    dsimp only [v]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_mul_const]
    apply integral_mono (hq y).norm (hu.norm.mul_const B)
    intro x
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  change 2*(∫ y, v y) = _
  rw [two_mul,← integral_neg_eq_self v]
  have he : (∫ y, v (-y)) = ∫ y, v y := integral_neg_eq_self v volume
  conv_lhs => lhs; rw [he]
  rw [← integral_add hi hi.comp_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have hr := hq (-y)
  simp only [sub_neg_eq_add] at hr
  simp only [v,p,mul_sub (u _),integral_sub (hq y) hr,patch,capped,norm_neg,inner_neg_right,
    sub_neg_eq_add]
  ring

#print axioms across_fubini
#print axioms patch_dual

end NonLocalLib.Application.E7Fifth.Viscous
