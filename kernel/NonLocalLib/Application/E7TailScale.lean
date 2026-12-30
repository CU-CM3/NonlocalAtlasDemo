module

public import NonLocalLib.Application.E7TailPotential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Reflected tests and scaling of the potential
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

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem swing_small (hB : 0 ≤ B)
    (hb : ∀ x y, ‖V x - V y‖ ≤ B*‖x-y‖) (z y : E) :
    |swing V z y| ≤ 2*B*‖y‖^2 := by
  have ht : ‖z-y-(z+y)‖ ≤ 2*‖y‖ := by
    rw [show z-y-(z+y)= -y-y by abel]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_neg,two_mul])
  have h₁ := (hb (z-y) (z+y)).trans (mul_le_mul_of_nonneg_left ht hB)
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right h₁
    (norm_nonneg y)).trans_eq (by ring))

omit [Nontrivial E] in
theorem fits_swing (hi : Integrable (gain 2 α : E → ℝ)) (hα : 1 ≤ α)
    (hv : ContDiff ℝ 1 V) (hh : HasCompactSupport V) : Fits α (swing V) := by
  obtain ⟨B,hB,hv'⟩ := c1_bound hv hh
  have hc := hv.continuous
  refine Fits.of_bound (B:=2*B) hi (hc.integrable_of_hasCompactSupport hh).norm ?_ ?_
  · unfold Function.uncurry swing; fun_prop
  intro z y
  have ht : 0 ≤ radial α y := by unfold radial; positivity
  rw [kPair,norm_mul,Real.norm_of_nonneg ht,Real.norm_eq_abs]
  rcases le_total ‖y‖ 1 with hy|hy
  · apply le_add_of_le_of_nonneg _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [gain,min_eq_left hy,Real.rpow_two]
    exact (mul_le_mul_of_nonneg_left (swing_small hB hv' z y) ht).trans_eq (by ring)
  · apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (gain_pos _ _ _))
    apply (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) ht).trans
    rw [mul_left_comm]
    exact (mul_le_of_le_one_right (norm_nonneg _) (exterior_one hα hy)).trans (norm_sub_le _ _)

omit [Nontrivial E] in
theorem fits_component (hi : Integrable (gain 2 α : E → ℝ)) (hα : 1 ≤ α)
    (hf : ContDiff ℝ 1 f) (hh : HasCompactSupport f) (e : E) :
    Fits α (fun z y => ⟪e,y⟫*(f (z-y)-f (z+y))) := by
  have he : (fun z y => ⟪e,y⟫*(f (z-y)-f (z+y))) =
      swing (fun x => f x • e) := by
    ext z y
    rw [swing,← sub_smul,real_inner_smul_left,mul_comm]
  rw [he]
  exact fits_swing hi hα (hf.smul contDiff_const) hh.smul_right

theorem physical_coordinate (hi : Integrable (gain 2 (b+2) : E → ℝ)) (hb : 0 < b)
    (h : Probe f G) (hf : ContDiff ℝ 1 f) (z e : E) :
    -(∫ y, radial b y * ⟪G (z-y),e⟫) =
      b/2 * ∫ y, radial (b+2) y * (⟪e,y⟫*(f (z-y)-f (z+y))) := by
  have hv := fits_potential hi hb (h.grad.inner (continuous_const (y:=e))) (pair_small h.localG e)
  have he := fits_component hi (by linarith) hf h.small e
  exact tendsto_nhds_unique (hv.soften hb z).neg
    (((he.soften (by linarith) z).const_mul (b/2)).congr'
      (Eventually.of_forall fun n => (soft_parts h b (by unfold scale; positivity : 0 < scale n) z e).symm))

#print axioms swing_small
#print axioms fits_swing
#print axioms fits_component
#print axioms physical_coordinate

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

def potentialAt (b D : ℝ) (u : E → ℝ) (x : E) :=
  D * ∫ z, radial b (z-x) * u z

def volumeBill (b : ℝ) (u : E → ℝ) (φ : E → E → ℝ) :=
  ∫ p : E × E, u p.1 * kPair b φ p.1 p.2 ∂volume.prod volume

omit [Nontrivial E] in
theorem potential_fubini (hi : Integrable (gain 2 (b+2) : E → ℝ)) (hb : 0 < b)
    (hu : Integrable u) (hm : Measurable u) (hf : Continuous f) (hh : HasCompactSupport f)
    (D : ℝ) :
    (∫ x, potentialAt b D u x * f x) =
      D * ∫ z, u z * ∫ y, radial b y * f (z-y) := by
  let a := fun z x => u z * (radial b (z-x) * f x)
  let g := fun z y => u z * (radial b y * f (z-y))
  have hp := fits_potential hi hb hf hh
  have hg : Integrable (Function.uncurry g) (volume.prod volume) := hp.prod hu hm
  have heq (z : E) : a z = fun x => g z (z-x) := by
    funext x; simp [a,g]
  have ha : Measurable (Function.uncurry a) := by unfold Function.uncurry a radial; fun_prop
  have hprod : Integrable (Function.uncurry a) (volume.prod volume) := by
    refine (integrable_prod_iff ha.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · apply Eventually.of_forall
      intro z
      change Integrable (a z)
      rw [heq z]
      exact ((hp.int z).const_mul (u z)).comp_sub_left z
    · apply ((integrable_prod_iff hg.aestronglyMeasurable).mp hg).2.congr
      apply Eventually.of_forall
      intro z
      change (∫ y, ‖g z y‖) = ∫ x, ‖a z x‖
      rw [heq z,integral_sub_left_eq_self (fun y => ‖g z y‖)]
  have hv : (∫ x, potentialAt b D u x * f x) =
      D * ∫ p : E × E, Function.uncurry a p ∂volume.prod volume := by
    rw [integral_prod_symm _ hprod,← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only
    rw [potentialAt,mul_assoc,← integral_mul_const]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by dsimp only [Function.uncurry,a]; ring
  rw [hv,integral_prod _ hprod]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change (∫ x, a z x) = u z * ∫ y, radial b y * f (z-y)
  rw [heq z,integral_sub_left_eq_self (g z),← integral_const_mul]

theorem coordinate_value (hi : Integrable (gain 2 (b+2) : E → ℝ)) (hb : 0 < b)
    (hu : Integrable u) (hm : Measurable u) (hp : WeakGradient (potentialAt b D u) Z)
    (hf : ContDiff ℝ 1 f) (hh : HasCompactSupport f) (e : E) :
    (∫ x, f x * ⟪Z x,e⟫) =
      (D*(b/2))*volumeBill (b+2) u (fun z y => ⟪e,y⟫*(f (z-y)-f (z+y))) := by
  obtain ⟨G,hG⟩ := probe_of_c1 hf hh
  have ht := fits_component hi (by linarith) hf hh e
  rw [hp _ _ hG e,potential_fubini hi hb hu hm (hG.grad.inner continuous_const)
    (pair_small hG.localG e),volumeBill,integral_prod _ (ht.prod hu hm)]
  rw [← mul_neg,← integral_neg,mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only [kPair]
  rw [← mul_neg,physical_coordinate hi hb hG hf z e,integral_const_mul,mul_left_comm]

#print axioms potential_fubini
#print axioms coordinate_value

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
theorem compact_coordinate (hz : LocallyIntegrable Z) (hf : Continuous f)
    (hh : HasCompactSupport f) (e : E) : Integrable (fun x => f x * ⟪Z x,e⟫) := by
  have h := (hz.integrable_smul_left_of_hasCompactSupport hf hh).const_inner (𝕜:=ℝ) e
  simpa only [real_inner_smul_right,real_inner_comm] using h

theorem velocity_pair (hi : Integrable (gain 2 (b+2) : E → ℝ)) (hb : 0 < b)
    (hu : Integrable u) (hm : Measurable u) (hp : WeakGradient (potentialAt b D u) Z)
    (hz : LocallyIntegrable Z) (hf : ContDiff ℝ 1 V) (hh : HasCompactSupport V) :
    (∫ x, ⟪V x,Z x⟫) = (D*(b/2))*volumeBill (b+2) u (swing V) := by
  let B := stdOrthonormalBasis ℝ E
  let v := fun i x => ⟪V x,B i⟫
  let g := fun i (z y : E) => ⟪B i,y⟫ * (v i (z-y) - v i (z+y))
  have hc (i) : ContDiff ℝ 1 (v i) := hf.inner ℝ contDiff_const
  have hs (i) : HasCompactSupport (v i) := pair_small hh _
  have ha (i) := compact_coordinate hz (hc i).continuous (hs i) (B i)
  have hw (i) : Fits (b+2) (g i) := fits_component hi (by linarith) (hc i) (hs i) (B i)
  have heq (x : E) : ⟪V x,Z x⟫ = ∑ i, v i x * ⟪Z x,B i⟫ := by
    conv_lhs => rw [← B.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (Z x) (B i)]
  have he (z y : E) : swing V z y = ∑ i, g i z y := by
    rw [swing,← B.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sub_left,mul_comm]
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ => ha i)]
  calc
    _ = ∑ i, (D*(b/2))*volumeBill (b+2) u (g i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact coordinate_value hi hb hu hm hp (hc i) (hs i) (B i)
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      unfold volumeBill
      rw [← integral_finsetSum _ (fun i _ => (hw i).prod hu hm)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro q
      simp only [kPair,he,Finset.mul_sum]

#print axioms compact_coordinate
#print axioms velocity_pair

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

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem echo_deriv (h : Probe f G) (z y : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => echo f z (r • y))
      ⟪G (z+t • y)-G (z-t • y),y⟫ t := by
  have hp := h.toSlopeField.line_at z 0 y t
  have hn := h.toSlopeField.line_at z 0 (-y) t
  simp only [sub_zero,smul_neg,← sub_eq_add_neg,inner_neg_right] at hp hn
  unfold echo
  rw [inner_sub_left,sub_eq_add_neg (⟪_,_⟫ : ℝ)]
  exact (hp.add hn).sub_const _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem echo_slope (hB : 0 ≤ B) (h : ∀ x y, ‖G x-G y‖ ≤ B*‖x-y‖)
    (z y : E) (ht : t ∈ Icc (0:ℝ) 2) :
    ‖⟪G (z+t • y)-G (z-t • y),y⟫‖ ≤ 4*B*‖y‖^2 := by
  have h₁ : ‖z+t • y-(z-t • y)‖ ≤ 4*‖y‖ := by
    rw [show z+t • y-(z-t • y)=t • y+t • y by abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    linarith only [mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y)]
  rw [Real.norm_eq_abs]
  apply (abs_real_inner_le_norm _ _).trans
  have h₂ := (h _ _).trans (mul_le_mul_of_nonneg_left h₁ hB)
  exact (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans_eq (by ring)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem echo_small (hf : Probe f G) (hB : 0 ≤ B)
    (h : ∀ x y, ‖G x-G y‖ ≤ B*‖x-y‖) (z y : E) : ‖echo f z y‖ ≤ 4*B*‖y‖^2 := by
  have h₁ := (convex_Icc (0:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (echo_deriv hf z y t).hasDerivWithinAt)
    (fun t ht => echo_slope hB h z y ht)
    (by constructor <;> norm_num : (0:ℝ) ∈ Icc (0:ℝ) 2)
    (by constructor <;> norm_num : (1:ℝ) ∈ Icc (0:ℝ) 2)
  have hz : echo f z 0 = 0 := by simp [echo,two_mul]
  simpa only [one_smul,zero_smul,hz,sub_zero,norm_one,mul_one] using h₁

#print axioms echo_deriv
#print axioms echo_slope
#print axioms echo_small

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
theorem fits_echo (hi : Integrable (gain 2 α : E → ℝ))
    (hf : Probe f G) (hg : ContDiff ℝ 1 G) : Fits α (echo f) := by
  obtain ⟨B,hB,hg'⟩ := c1_bound hg hf.localG
  obtain ⟨A,hA⟩ := hf.small.exists_bound_of_continuous hf.cont
  have ha := (norm_nonneg _).trans (hA 0)
  refine Fits.of_bound (B:=4*B+4*A) hi (integrable_zero E ℝ volume) ?_ ?_
  · have := hf.cont
    unfold Function.uncurry echo; fun_prop
  intro z y
  have ht : 0 ≤ radial α y := by unfold radial; positivity
  rw [kPair,norm_mul,Real.norm_of_nonneg ht]
  simp only [Pi.zero_apply,add_zero]
  rw [gain,Real.rpow_two,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ht
  rcases le_total ‖y‖ 1 with hy|hy
  · rw [min_eq_left hy]
    exact (echo_small hf hB hg' z y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  · rw [min_eq_right hy,one_pow,mul_one,echo]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [norm_add_le (f (z+y)) (f (z-y)),hA (z+y),hA (z-y),hA z,hB]

def echoRate (G : E → E) (z y : E) (t : ℝ) :=
  ⟪G (z+t • y)-G (z-t • y),y⟫

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem echo_remote (hc : Continuous G) (hh : HasCompactSupport G) (z : E) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y t, 1/2 ≤ t → ‖echoRate G z y t‖ ≤ A := by
  let g := fun x => G (z+x)-G (z-x)
  have h : HasCompactSupport g :=
    (hh.comp_homeomorph (Homeomorph.addLeft z)).sub (hh.comp_homeomorph (Homeomorph.subLeft z))
  have hi : HasCompactSupport (fun x => ⟪g x,x⟫) :=
    limited h (by intro x hx; simp [hx])
  obtain ⟨B,hB⟩ := hi.exists_bound_of_continuous (by unfold g; fun_prop)
  refine ⟨2*B,mul_nonneg (by norm_num) ((norm_nonneg _).trans (hB 0)),?_⟩
  intro y t ht
  have he := hB (t • y)
  rw [real_inner_smul_right,norm_mul,Real.norm_of_nonneg (by linarith : 0 ≤ t)] at he
  have he' : t * ‖echoRate G z y t‖ ≤ B := he
  linarith only [he',mul_le_mul_of_nonneg_right ht (norm_nonneg (echoRate G z y t))]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem echo_budget (hf : Probe f G) (hg : ContDiff ℝ 1 G) (z : E) :
    ∃ B, ∀ y t, t ∈ Ioo (1/2:ℝ) 2 → ‖echoRate G z y t‖ ≤ B * min ‖y‖ 1 ^ (2:ℝ) := by
  obtain ⟨a,ha,hw⟩ := c1_bound hg hf.localG
  obtain ⟨d,hd,hq⟩ := echo_remote hf.grad hf.localG z
  refine ⟨4*a+d,?_⟩
  intro y t ht
  rcases le_total ‖y‖ 1 with hy|hy
  · rw [min_eq_left hy,Real.rpow_two]
    exact (echo_slope ha hw z y (t:=t) ⟨by linarith only [ht.1],ht.2.le⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) (sq_nonneg _))
  · rw [min_eq_right hy,one_rpow,mul_one]
    exact (hq y t ht.1.le).trans (le_add_of_nonneg_left (by positivity))

#print axioms fits_echo
#print axioms echo_remote
#print axioms echo_budget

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
theorem echo_scale (ht : 0 < t) (α : ℝ) (f : E → ℝ) (z : E) :
    (∫ y, radial α y * echo f z (t • y)) =
      t^(α-(finrank ℝ E : ℝ)) * ∫ y, kPair α (echo f) z y := by
  have he : (fun y => radial α y * echo f z (t • y)) =
      fun y => t^α * kPair α (echo f) z (t • y) := by
    ext y
    rw [kPair,radial,radial,norm_smul,Real.norm_of_nonneg ht.le,
      Real.mul_rpow ht.le (norm_nonneg y),← mul_assoc,← mul_assoc,
      ← Real.rpow_add ht,add_neg_cancel,Real.rpow_zero,one_mul]
  rw [he,integral_const_mul,Measure.integral_comp_smul,smul_eq_mul,
    abs_of_pos (by positivity),← Real.rpow_natCast,← Real.rpow_neg ht.le,
    ← mul_assoc,← Real.rpow_add ht,sub_eq_add_neg]

omit [Nontrivial E] in
theorem echo_homogeneous (α : ℝ) (f : E → ℝ) (z : E) :
    HasDerivAt (fun t : ℝ => ∫ y, radial α y * echo f z (t • y))
      ((α-(finrank ℝ E : ℝ)) * ∫ y, kPair α (echo f) z y) 1 := by
  have hp := ((hasDerivAt_id' (1:ℝ)).rpow_const (p:=α-(finrank ℝ E : ℝ))
    (Or.inl one_ne_zero)).mul_const (∫ y, kPair α (echo f) z y)
  simp only [one_mul,one_rpow,mul_one] at hp
  apply hp.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with t ht
  exact echo_scale ht α f z

#print axioms echo_scale
#print axioms echo_homogeneous

end NonLocalLib.Application.E7Fifth.Viscous
