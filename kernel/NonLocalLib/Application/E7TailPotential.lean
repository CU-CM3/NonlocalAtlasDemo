module

public import NonLocalLib.Application.E7TailTransfer
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The pressure potential and its softened kernel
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

def softened (ε b : ℝ) (x : E) := (‖x‖^2+ε)^(-b/2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem soft_derivative (hε : 0 < ε) (b : ℝ) (x e : E) :
    HasLineDerivAt ℝ (softened ε b) (-b * ⟪x,e⟫ * softened ε (b+2) x) x e := by
  have hd : HasDerivAt (fun t : ℝ => x+t • e) e 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x)
  have h := (hd.norm_sq.add_const ε).rpow_const (p:=-b/2)
    (Or.inl (by dsimp; positivity))
  simp only [zero_smul,add_zero] at h
  unfold HasLineDerivAt softened
  convert h using 1
  rw [show -(b+2)/2 = -b/2-1 by ring]
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
omit [InnerProductSpace ℝ E] in
theorem soft_cont (hε : 0 < ε) (b : ℝ) : Continuous (softened ε b : E → ℝ) := by
  apply Continuous.rpow_const (by fun_prop : Continuous (fun x : E => ‖x‖^2+ε))
  intro x
  exact Or.inl (by positivity)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
omit [InnerProductSpace ℝ E] in
theorem soft_zero (b : ℝ) (x : E) : softened 0 b x = radial b x := by
  rw [softened,add_zero,← Real.rpow_two,← Real.rpow_mul (norm_nonneg _),
    show 2*(-b/2) = -b by ring,radial]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
omit [InnerProductSpace ℝ E] in
theorem soft_bound (hb : 0 < b) (hε : 0 < ε) (hx : x ≠ 0) :
    softened ε b x ≤ radial b x := by
  rw [← soft_zero]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
omit [InnerProductSpace ℝ E] in
theorem soft_limit (b : ℝ) (hx : x ≠ 0) :
    Tendsto (fun n => softened (scale n) b x) atTop (𝓝 (radial b x)) := by
  rw [← soft_zero]
  exact ((Real.continuousAt_rpow_const _ _ (Or.inl (by positivity :
    ‖x‖^2+(0:ℝ) ≠ 0))).tendsto).comp (scale_zero.const_add _)

#print axioms soft_derivative
#print axioms soft_cont
#print axioms soft_zero
#print axioms soft_bound
#print axioms soft_limit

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

/-- z is the density variable. The coordinate in the kernel is y = z−x. -/
def swing (V : E → E) (z y : E) := ⟪V (z-y) - V (z+y),y⟫
def echo (f : E → ℝ) (z y : E) := f (z+y)+f (z-y)-2*f z

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
omit [InnerProductSpace ℝ E] in
theorem radial_inner (hb : 0 < b) (hy : ‖y‖ ≤ 1) :
    radial b y = gain 2 (b+2) y := by
  by_cases h : y = 0
  · subst y; simp [radial,gain,Real.zero_rpow (neg_ne_zero.mpr hb.ne')]
  have hp := norm_pos_iff.mpr h
  rw [gain,min_eq_left hy,radial,radial,← Real.rpow_add hp,show -(b+2)+2 = -b by ring]

omit [Nontrivial E] in
theorem soft_parts (h : Probe f G) (b : ℝ) (hε : 0 < ε) (z e : E) :
    -(∫ y, softened ε b y * ⟪G (z-y),e⟫) =
      b/2 * ∫ y, softened ε (b+2) y * (⟪e,y⟫ * (f (z-y) - f (z+y))) := by
  have ht : Continuous (fun y => softened ε (b+2) y * ⟪e,y⟫) :=
    (soft_cont hε (b+2)).mul (continuous_const.inner continuous_id)
  have hi := (h.backward z).mul_int ht
  have hj : Integrable (fun y => f (z+y) * (softened ε (b+2) y * ⟪e,y⟫)) :=
    (h.cont.comp (continuous_const.add continuous_id) |>.mul ht).integrable_of_hasCompactSupport
      (h.small.comp_homeomorph (Homeomorph.addLeft z)).mul_right
  have hn : (∫ y, f (z+y)*(softened ε (b+2) y*⟪e,y⟫)) =
      -(∫ y, f (z-y)*(softened ε (b+2) y*⟪e,y⟫)) := by
    rw [← integral_neg_eq_self (fun y => f (z-y)*(softened ε (b+2) y*⟪e,y⟫)) volume,
      ← integral_neg]
    simp [softened]
  let v := fun y : E => (-b * softened ε (b+2) y) • y
  have hv : Continuous v := (continuous_const.mul (soft_cont hε (b+2))).smul continuous_id
  have hx := (h.backward z).pairing (V:=v) e (soft_cont hε b) (hv.inner continuous_const)
    (by intro y; dsimp only [v]; rw [real_inner_smul_left,mul_right_comm]; exact soft_derivative hε b y e)
  have he : (∫ y, f (z-y)*⟪v y,e⟫) =
      -b * ∫ y, f (z-y)*(softened ε (b+2) y*⟪e,y⟫) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    dsimp only [v]
    rw [real_inner_smul_left,real_inner_comm y e]
    ring
  rw [he] at hx
  simp only [inner_neg_left,neg_mul,integral_neg,neg_neg] at hx
  have hw : (∫ y, softened ε (b+2) y * (⟪e,y⟫ * (f (z-y) - f (z+y)))) =
      (∫ y, f (z-y)*(softened ε (b+2) y*⟪e,y⟫)) -
      (∫ y, f (z+y)*(softened ε (b+2) y*⟪e,y⟫)) := by
    rw [← integral_sub hi hj]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [hw,hn]
  simp_rw [mul_comm (softened ε b _) ⟪_,e⟫]
  linarith only [hx]

#print axioms radial_inner
#print axioms soft_parts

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

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {v₀ : E → Y}

omit [Nontrivial E] in
theorem wash_c1 (hv : LocallyIntegrable v₀) (n : ℕ) : ContDiff ℝ 1 (wash n v₀) := by
  rw [wash_eq]
  exact (bump E n).hasCompactSupport_normed.contDiff_convolution_left
    (n:=1) _ (bump E n).contDiff_normed hv

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem probe_of_c1 (hf : ContDiff ℝ 1 f) (hh : HasCompactSupport f) :
    ∃ G, Probe f G := by
  let G := fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)
  refine ⟨G,⟨hf.continuous,?_,?_⟩,hh,?_⟩
  · exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  · intro x y
    have ht := ((hf.differentiable one_ne_zero x).hasFDerivAt.hasGradientAt.hasFDerivAt).hasLineDerivAt y
    rw [InnerProductSpace.toDual_apply_apply] at ht
    exact ht
  · exact limited (hh.fderiv ℝ) (by intro x hx; simp [G,hx])

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem c1_bound (hv : ContDiff ℝ 1 v₀) (hh : HasCompactSupport v₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, ‖v₀ x - v₀ y‖ ≤ B*‖x-y‖ := by
  obtain ⟨B,hB⟩ := (hh.fderiv ℝ).exists_bound_of_continuous (hv.continuous_fderiv one_ne_zero)
  refine ⟨B,(norm_nonneg _).trans (hB 0),?_⟩
  intro x y
  exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hv.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    (fun z _ => hB z) (mem_univ y) (mem_univ x)

#print axioms wash_c1
#print axioms probe_of_c1
#print axioms c1_bound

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

/-- z is held fixed in the inner integral. -/
def kPair (b : ℝ) (φ : E → E → ℝ) (z y : E) := radial b y * φ z y

structure Fits (b : ℝ) (φ : E → E → ℝ) : Prop where
  cont : Continuous (Function.uncurry φ)
  bound : ∃ B : ℝ, ∀ z, Integrable (kPair b φ z) ∧ (∫ y, ‖kPair b φ z y‖) ≤ B

omit [Nontrivial E] in
theorem Fits.int (h : Fits b φ) (z : E) : Integrable (kPair b φ z) :=
  (h.bound.choose_spec z).1

omit [Nontrivial E] in
theorem kPair_meas (b : ℝ) (h : Continuous (Function.uncurry φ)) :
    Measurable (Function.uncurry (kPair b φ)) :=
  (measurable_snd.norm.pow_const (-b)).mul h.measurable

omit [Nontrivial E] in
theorem Fits.prod (h : Fits b φ) (hu : Integrable u) (hm : Measurable u) :
    Integrable (fun p : E × E => u p.1 * kPair b φ p.1 p.2) (volume.prod volume) := by
  have hf : Measurable (fun p : E × E => u p.1 * kPair b φ p.1 p.2) := (hm.comp measurable_fst).mul (kPair_meas b h.cont)
  obtain ⟨B,hB⟩ := h.bound
  refine (integrable_prod_iff hf.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun z => (h.int z).const_mul (u z),?_⟩
  apply (hu.norm.mul_const B).mono' hf.norm.aestronglyMeasurable.integral_prod_right'
  apply Eventually.of_forall
  intro z
  change ‖∫ y, ‖u z * kPair b φ z y‖‖ ≤ ‖u z‖*B
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [norm_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hB z).2 (norm_nonneg _)

theorem Fits.soften (h : Fits b φ) (hb : 0 < b) (z : E) :
    Tendsto (fun n => ∫ y, softened (scale n) b y * φ z y) atTop (𝓝 (∫ y, kPair b φ z y)) := by
  have hc : Continuous (φ z) := h.cont.comp (continuous_const.prodMk continuous_id)
  have hout : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  refine tendsto_integral_of_dominated_convergence (fun y => ‖kPair b φ z y‖)
    (fun n => ((soft_cont (by unfold scale; positivity : 0 < scale n) b).mul hc).aestronglyMeasurable)
    (h.int z).norm ?_ ?_
  · intro n
    filter_upwards [hout] with y hy
    rw [kPair,norm_mul,norm_mul,Real.norm_of_nonneg (by unfold softened scale; positivity : 0 ≤ softened (scale n) b y),
      Real.norm_of_nonneg (by unfold radial; positivity : 0 ≤ radial b y)]
    exact mul_le_mul_of_nonneg_right (soft_bound hb (by unfold scale; positivity : 0 < scale n) hy) (norm_nonneg _)
  · filter_upwards [hout] with y hy
    exact (soft_limit b hy).mul_const _

#print axioms Fits.int
#print axioms kPair_meas
#print axioms Fits.prod
#print axioms Fits.soften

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

omit [Nontrivial E] in
theorem Fits.of_bound (hi : Integrable (gain 2 α : E → ℝ)) (hf : Integrable f)
    (hc : Continuous (Function.uncurry φ))
    (hm : ∀ z y, ‖kPair b φ z y‖ ≤ B * gain 2 α y + (f (z-y)+f (z+y))) :
    Fits b φ := by
  refine ⟨hc,B*(∫ y : E, gain 2 α y) + ((∫ y, f y)+(∫ y, f y)),?_⟩
  intro z
  have hv : Integrable (fun y => f (z-y)+f (z+y)) := (hf.comp_sub_left z).add (hf.comp_add_left z)
  have hh : Integrable (fun y => B * gain 2 α y + (f (z-y)+f (z+y))) :=
    (hi.const_mul B).add hv
  have hp : Measurable (kPair b φ z) :=
    (kPair_meas b hc).comp (measurable_const.prodMk measurable_id)
  have hu := hh.mono' hp.aestronglyMeasurable (Eventually.of_forall (hm z))
  refine ⟨hu,(integral_mono hu.norm hh (hm z)).trans_eq ?_⟩
  rw [integral_add (hi.const_mul B) hv,integral_const_mul,
    integral_add (hf.comp_sub_left z) (hf.comp_add_left z),
    integral_sub_left_eq_self,integral_add_left_eq_self]

omit [Nontrivial E] in
theorem fits_potential (hi : Integrable (gain 2 (b+2) : E → ℝ)) (hb : 0 < b)
    (hf : Continuous f) (hh : HasCompactSupport f) :
    Fits b (fun z y => f (z-y)) := by
  obtain ⟨B,hB⟩ := hh.exists_bound_of_continuous hf
  have hb' := (norm_nonneg _).trans (hB 0)
  refine Fits.of_bound (B:=B) hi (hf.integrable_of_hasCompactSupport hh).norm
    (hf.comp (continuous_fst.sub continuous_snd)) ?_
  intro z y
  rw [kPair,norm_mul,Real.norm_of_nonneg (by unfold radial; positivity : 0 ≤ radial b y)]
  rcases le_total ‖y‖ 1 with hy|hy
  · rw [radial_inner hb hy,mul_comm]
    exact (mul_le_mul_of_nonneg_right (hB _) (gain_pos _ _ _)).trans
      (le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  · have h : radial b y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans ((le_add_of_nonneg_right
      (norm_nonneg _)).trans (le_add_of_nonneg_left (mul_nonneg hb' (gain_pos _ _ _))))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
omit [InnerProductSpace ℝ E] in
theorem exterior_one (ha : 1 ≤ α) (hy : 1 ≤ ‖y‖) : radial α y * ‖y‖ ≤ 1 := by
  rw [radial,← Real.rpow_add_one (ne_of_gt (zero_lt_one.trans_le hy))]
  exact Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)

#print axioms Fits.of_bound
#print axioms fits_potential
#print axioms exterior_one

end NonLocalLib.Application.E7Fifth.Viscous
