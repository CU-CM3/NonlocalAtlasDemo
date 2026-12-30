module

public import NonLocalLib.Application.E7TailProducts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Smoothing of compact tests and differentiation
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

variable {Y Z₀ G₀ : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z₀] [NormedAddCommGroup G₀]
    {F₀ : E × E → ℝ} {r₀ : E → G₀} {f₀ : E → Y} {g₀ : E → Z₀}

omit [Nontrivial E] in
theorem packet_int (hf : Continuous f₀) (hs : HasCompactSupport f₀)
    (hr : Continuous r₀) (hk : HasCompactSupport r₀)
    (hg : LocallyIntegrable g₀) (hm : Measurable F₀)
    (hb : ∀ x y, ‖F₀ (x,y)‖ ≤ ‖f₀ x‖*‖r₀ (x-y)‖*‖g₀ y‖) :
    Integrable F₀ (volume.prod volume) := by
  let K := (fun p : E × E => p.1-p.2) '' (tsupport f₀ ×ˢ tsupport r₀)
  have hK : IsCompact K :=
    (IsCompact.prod hs hk).image (continuous_fst.sub continuous_snd)
  have hv : Integrable (K.indicator (fun y => ‖g₀ y‖)) :=
    (integrable_indicator_iff hK.measurableSet).mpr (hg.integrableOn_isCompact hK).norm
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hr
  refine (((hf.integrable_of_hasCompactSupport hs (μ:=volume)).norm.mul_const B).mul_prod hv).mono'
    hm.aestronglyMeasurable (Eventually.of_forall ?_)
  rintro ⟨x,y⟩
  apply (hb x y).trans
  dsimp only
  by_cases h : y ∈ K
  · rw [indicator_of_mem h]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)) (norm_nonneg _)
  rw [indicator_of_notMem h,mul_zero]
  by_cases hx : f₀ x = 0
  · simp [hx]
  have hh : r₀ (x-y) = 0 := by
    by_contra hn
    apply h
    refine ⟨(x,x-y),⟨subset_closure hx,subset_closure hn⟩,?_⟩
    exact sub_sub_cancel x y
  simp [hh]

variable [NormedSpace ℝ Y]

omit [Nontrivial E] in
theorem wash_small (n : ℕ) (hf : HasCompactSupport f₀) :
    HasCompactSupport (wash n f₀) := by
  rw [wash_eq]
  exact HasCompactSupport.convolution _ (bump E n).hasCompactSupport_normed hf

omit [Nontrivial E] in
theorem moll_flip (n : ℕ) (x y : E) : moll n (x-y) = moll n (y-x) := by
  rw [← neg_sub y x]
  exact (bump E n).normed_neg _

#print axioms packet_int
#print axioms wash_small
#print axioms moll_flip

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

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {v b₀ : E → Y} {f p : E → ℝ} {G Z V : E → E}

omit [Nontrivial E] in
theorem wash_dual (n : ℕ) (hf : Continuous v) (hh : HasCompactSupport v)
    (hb : LocallyIntegrable b₀) (hm : Measurable b₀) :
    (∫ x, ⟪v x,wash n b₀ x⟫) = ∫ z, ⟪wash n v z,b₀ z⟫ := by
  have hp : Continuous (moll n : E → ℝ) := (bump E n).continuous_normed
  have hv := (hf.integrable_of_hasCompactSupport hh (μ:=volume)).locallyIntegrable
  let f := fun p : E × E => ⟪v p.1, moll n (p.1-p.2) • b₀ p.2⟫
  have hm' : Measurable f := by unfold f; fun_prop
  have hi : Integrable f (volume.prod volume) := by
    apply packet_int hf hh hp (bump E n).hasCompactSupport_normed hb hm'
    intro x y
    dsimp only [f]
    apply (abs_real_inner_le_norm _ _).trans
    rw [norm_smul,mul_assoc]
  have heq : (∫ x, ⟪v x,wash n b₀ x⟫) = ∫ p, f p ∂volume.prod volume := by
    rw [integral_prod _ hi]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (integral_inner (𝕜:=ℝ) (wash_section n hb x) (v x)).symm)
  rw [heq,integral_prod_symm _ hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [real_inner_comm, wash, ← integral_inner (wash_section n hv y)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only [f]
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm,moll_flip n x y]

omit [Nontrivial E] in
theorem wash_scalar (n : ℕ) (hf : Continuous f) (hh : HasCompactSupport f)
    (hb : Integrable p) (hm : Measurable p) :
    (∫ x, f x * wash n p x) = ∫ z, wash n f z * p z := by
  simpa only [Real.inner_apply,mul_comm] using wash_dual n hf hh hb.locallyIntegrable hm

omit [Nontrivial E] in
theorem wash_move (n : ℕ) (u : E → ℝ) (y x : E) :
    wash n (fun z => u (z+y)) x = wash n u (x+y) := by
  unfold wash
  rw [← integral_add_right_eq_self (fun z => moll n (x+y-z) • u z) y]
  simp only [add_sub_add_right_eq_sub]

#print axioms wash_dual
#print axioms wash_scalar
#print axioms wash_move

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

variable {G V Z J : E → E} {f p : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem SlopeField.line_at (h : SlopeField f G) (x z y : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • y - z)) ⟪G (x+t • y-z),y⟫ t := by
  have hh := h.line (x+t • y-z) y
  unfold HasLineDerivAt at hh
  have hg : HasDerivAt (fun r : ℝ => r-t) 1 t := (hasDerivAt_id' _).sub_const _
  let Φ := fun r : ℝ => r-t
  have hx : Φ t = 0 := sub_self _
  conv at hh => enter [3]; rw [← hx]
  have ht := hh.comp t hg
  rw [mul_one] at ht
  apply ht.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro r
  dsimp only [Function.comp_apply,Φ]
  rw [sub_smul]
  congr 1
  abel

omit [Nontrivial E] in
theorem Probe.slope_integral (h : Probe f G) (hu : Integrable u) (x y : E) :
    HasLineDerivAt ℝ (fun a => ∫ z, u z * f (a-z))
      (∫ z, u z * ⟪G (x-z),y⟫) x y := by
  obtain ⟨B,hB⟩ := h.localG.exists_bound_of_continuous h.grad
  obtain ⟨C,hC⟩ := h.small.exists_bound_of_continuous h.cont
  let F := fun t : ℝ => fun z => u z * f (x+t • y-z)
  let R := fun t : ℝ => fun z => u z * ⟪G (x+t • y-z),y⟫
  have hf : ∀ t, Integrable (F t) := by
    intro t
    apply (hu.norm.mul_const C).mono'
      (hu.aestronglyMeasurable.mul ((h.cont.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable))
    exact Eventually.of_forall fun z => by
      change ‖u z * f (x + t • y - z)‖ ≤ _; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have hr : AEStronglyMeasurable (R 0) volume :=
    hu.aestronglyMeasurable.mul
      (((h.grad.comp (continuous_const.sub continuous_id)).inner
        continuous_const).aestronglyMeasurable)
  have hb : ∀ᵐ z ∂volume, ∀ t ∈ (univ : Set ℝ), ‖R t z‖ ≤ ‖u z‖ * (B*‖y‖) := by
    refine Eventually.of_forall fun z t _ => ?_
    unfold R
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))) (norm_nonneg _)
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=R) univ_mem (Eventually.of_forall fun t => (hf t).aestronglyMeasurable)
    (hf 0) hr hb (hu.norm.mul_const (B*‖y‖))
    (Eventually.of_forall fun z t _ => (h.toSlopeField.line_at x z y t).const_mul (u z))).2
  simp only [R,zero_smul,add_zero] at hh
  exact hh

#print axioms SlopeField.line_at
#print axioms Probe.slope_integral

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

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {v b₀ : E → Y} {f p : E → ℝ} {G Z V : E → E}

omit [Nontrivial E] in
theorem wash_right {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] (n : ℕ) (g : E → Z₀) (x : E) :
    wash n g x = ∫ z, moll n z • g (x-z) := by
  rw [wash_eq]
  rfl

omit [Nontrivial E] in
theorem wash_pair (n : ℕ) (hg : LocallyIntegrable G) (x y : E) :
    ⟪wash n G x,y⟫ = ∫ z, moll n (x-z) * ⟪G z,y⟫ := by
  rw [real_inner_comm, wash,← integral_inner (wash_section n hg x)]
  simp_rw [real_inner_smul_right,real_inner_comm y]

omit [Nontrivial E] in
theorem Probe.average (h : Probe f G) (n : ℕ) : Probe (wash n f) (wash n G) := by
  have hf := (h.cont.integrable_of_hasCompactSupport h.small (μ:=volume)).locallyIntegrable
  have hg := (h.grad.integrable_of_hasCompactSupport h.localG (μ:=volume)).locallyIntegrable
  refine ⟨⟨wash_cont n hf,wash_cont n hg,?_⟩,wash_small n h.small,wash_small n h.localG⟩
  intro x y
  have he : wash n f = fun a => ∫ z, moll n z * f (a-z) :=
    funext (wash_right n f)
  rw [he,wash_pair n hg]
  have hq : (∫ z, moll n (x-z) * ⟪G z,y⟫) = ∫ z, moll n z * ⟪G (x-z),y⟫ := by
    rw [← integral_sub_left_eq_self (fun z => moll n (x-z) * ⟪G z,y⟫) volume x]
    simp only [sub_sub_cancel]
  rw [hq]
  exact h.slope_integral (bump E n).integrable_normed x y

omit [Nontrivial E] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem wash_sub (n : ℕ) (hf : LocallyIntegrable v) (hg : LocallyIntegrable b₀) :
    wash n (fun z => v z-b₀ z) = fun x => wash n v x - wash n b₀ x := by
  funext x
  simp only [wash,smul_sub,integral_sub (wash_section n hf x) (wash_section n hg x)]

#print axioms wash_right
#print axioms wash_pair
#print axioms Probe.average
#print axioms wash_sub

end NonLocalLib.Application.E7Fifth.Viscous
