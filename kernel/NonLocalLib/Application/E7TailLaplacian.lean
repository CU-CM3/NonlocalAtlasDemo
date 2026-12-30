module

public import NonLocalLib.Application.E7TailScale
public import NonLocalLib.Application.E7TailVelocity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Identification of the Riesz distributions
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

omit [Nontrivial E] in
theorem echo_parts (hi : Integrable (gain 2 α : E → ℝ))
    (hf : Probe f G) (hg : ContDiff ℝ 1 G) (z : E) :
    -(∫ y, kPair α (swing G) z y) =
      (α-(finrank ℝ E : ℝ)) * ∫ y, kPair α (echo f) z y := by
  let w := fun (t : ℝ) y => radial α y * echo f z (t • y)
  let dw := fun (t : ℝ) y => radial α y * echoRate G z y t
  obtain ⟨B,hB⟩ := echo_budget hf hg z
  have hm : ∀ t, Measurable (w t) := by
    have := hf.cont
    intro t; unfold w radial echo; fun_prop
  have hm' : Measurable (dw 1) := by
    have := hf.grad
    unfold dw radial echoRate; fun_prop
  have hw : Integrable (w 1) := by
    simp only [w,one_smul]
    exact (fits_echo hi hf hg).int z
  have hq : Ioo (1/2:ℝ) 2 ∈ 𝓝 (1:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hc : ∀ᵐ y ∂volume, ∀ t ∈ Ioo (1/2:ℝ) 2, ‖dw t y‖ ≤ B*gain 2 α y := by
    apply Eventually.of_forall
    intro y t ht
    have ha : 0 ≤ radial α y := by unfold radial; positivity
    unfold dw
    rw [norm_mul,Real.norm_of_nonneg ha,gain,mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hB y t ht) ha
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=w) (F':=dw) hq
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable) hw hm'.aestronglyMeasurable
    hc (hi.const_mul B) (Eventually.of_forall fun y t _ =>
      (echo_deriv hf z y t).const_mul (radial α y))).2
  have heq := hd.unique (echo_homogeneous α f z)
  rw [← heq,← integral_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [dw,echoRate,one_smul,kPair,swing,inner_sub_left]
  ring

theorem divergence_pair (hi : Integrable (gain 2 (b+2) : E → ℝ)) (hb : 0 < b)
    (hu : Integrable u) (hm : Measurable u) (hp : WeakGradient (potentialAt b D u) Z)
    (hz : LocallyIntegrable Z) (hf : Probe f G) (hg : ContDiff ℝ 1 G) :
    -(∫ x, ⟪G x,Z x⟫) =
      (D*(b/2))*((b+2)-(finrank ℝ E : ℝ))*volumeBill (b+2) u (echo f) := by
  rw [velocity_pair hi hb hu hm hp hz hg hf.localG,volumeBill,volumeBill,
    integral_prod _ ((fits_swing hi (by linarith) hg hf.localG).prod hu hm),
    integral_prod _ ((fits_echo hi hf hg).prod hu hm),
    ← mul_neg,mul_assoc (D*(b/2)) ((b+2)-(finrank ℝ E : ℝ))]
  congr 1
  rw [← integral_neg,← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [integral_const_mul,integral_const_mul,← mul_neg,echo_parts hi hf hg z,
    mul_left_comm]

#print axioms echo_parts
#print axioms divergence_pair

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
theorem plus_test (f u : E → ℝ) (y : E) :
    (∫ x, f x * u (x+y)) = ∫ z, u z * f (z-y) := by
  rw [← integral_add_right_eq_self (fun z => u z * f (z-y)) y]
  simp only [add_sub_cancel_right,mul_comm]

omit [Nontrivial E] in
theorem minus_test (f u : E → ℝ) (y : E) :
    (∫ x, f x * u (x-y)) = ∫ z, u z * f (z+y) := by
  rw [← integral_sub_right_eq_self (fun z => u z * f (z+y)) y]
  simp only [sub_add_cancel,mul_comm]

omit [Nontrivial E] in
theorem translate_int (hu : Integrable u) (hf : Continuous f) (hh : HasCompactSupport f)
    (y : E) : Integrable (fun z => u z * f (z-y)) ∧ Integrable (fun z => u z * f (z+y)) := by
  constructor
  · exact hu.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (hf.comp (continuous_id.sub continuous_const)) (hh.comp_homeomorph (Homeomorph.subRight y))
      |>.congr (Eventually.of_forall fun z => mul_comm _ _)
  · exact hu.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (hf.comp (continuous_id.add continuous_const)) (hh.comp_homeomorph (Homeomorph.addRight y))
      |>.congr (Eventually.of_forall fun z => mul_comm _ _)

omit [Nontrivial E] in
theorem transpose_even (hu : Integrable u) (hf : Continuous f) (hh : HasCompactSupport f)
    (y : E) : (∫ x, f x * bend u y x) = ∫ z, u z * echo f z y := by
  obtain ⟨ha,hb⟩ := translate_int hu hf hh y
  have hp := cut_pair hf hh (hu.comp_add_right y)
  have hn := cut_pair hf hh (hu.comp_sub_right y)
  have hc := cut_pair hf hh hu
  have ht : Integrable (fun z => u z * f z) := hc.congr (Eventually.of_forall fun z => mul_comm _ _)
  simp only [bend,echo,mul_sub,mul_add,mul_left_comm _ (2:ℝ)]
  rw [integral_sub (show Integrable (fun z => f z*u (z+y)+f z*u (z-y)) volume from hp.add hn)
    (hc.const_mul 2), integral_add hp hn,integral_const_mul,plus_test f u y,minus_test f u y,
    integral_sub (show Integrable (fun z => u z*f (z+y)+u z*f (z-y)) volume from hb.add ha)
    (ht.const_mul 2),integral_add hb ha,integral_const_mul,add_comm]
  simp only [mul_comm]

omit [Nontrivial E] in
theorem transpose_odd (hu : Integrable u) (hv : Continuous V) (hh : HasCompactSupport V)
    (y : E) : (∫ x, ⟪V x,y⟫ * skew u y x) = ∫ z, u z * swing V z y := by
  have hf : Continuous (fun x => ⟪V x,y⟫) := hv.inner continuous_const
  have hg := pair_small hh y
  obtain ⟨ha,hb⟩ := translate_int hu hf hg y
  simp only [skew,swing,inner_sub_left,mul_sub]
  rw [integral_sub (cut_pair hf hg (hu.comp_add_right y))
    (cut_pair hf hg (hu.comp_sub_right y)),integral_sub ha hb,plus_test,minus_test]

#print axioms plus_test
#print axioms minus_test
#print axioms translate_int
#print axioms transpose_even
#print axioms transpose_odd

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

theorem exhaust (hu : Integrable u) : InLimit u (∫ x, u x) := by
  have hm (n : ℕ) : MeasurableSet (hole E n) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  refine ⟨fun _ => hu.integrableOn,?_⟩
  have h : Tendsto (fun n => ∫ x, (hole E n).indicator u x) atTop (𝓝 (∫ x, u x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
      (fun n => (hu.indicator (hm n)).aestronglyMeasurable) hu.norm ?_ ?_
    · intro n
      exact Eventually.of_forall fun x => norm_indicator_le_norm_self _ _
    have hout : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hout] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [scale_zero.eventually (gt_mem_nhds (norm_pos_iff.mpr hx)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n hn hn'
    have hs : x ∈ hole E n := by
      constructor
      · simpa only [scale,one_div] using hn.le
      · linarith
    exact (indicator_of_mem hs u).symm
  simpa only [integral_indicator (hm _)] using h

omit [Nontrivial E] in
theorem Fits.transpose (h : Fits b φ) (hu : Integrable u) (hm : Measurable u) :
    Integrable (fun y => radial b y * (∫ z, u z * φ z y)) ∧
    (∫ y, radial b y * (∫ z, u z * φ z y)) = volumeBill b u φ := by
  have hp := h.prod hu hm
  have heq : (fun y => radial b y * (∫ z, u z * φ z y)) =
      fun y => ∫ z, u z * kPair b φ z y := by
    ext y
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only [kPair]; ring)
  rw [heq,volumeBill,integral_prod_symm _ hp]
  exact ⟨hp.integral_prod_right,rfl⟩

#print axioms exhaust
#print axioms Fits.transpose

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

theorem integral_form (hi : Integrable (gain 2 α : E → ℝ)) (hα : 1 ≤ α)
    (hu : Integrable u) (hm : Measurable u) (hf : Probe f G) (hg : ContDiff ℝ 1 G)
    (hv : ContDiff ℝ 1 V) (hh : HasCompactSupport V) (c k : ℝ) :
    InLimit (action α c k u f V)
      (k*volumeBill α u (echo f)+c*volumeBill α u (swing V)) := by
  obtain ⟨h₁,h₁'⟩ := (fits_echo hi hf hg).transpose hu hm
  obtain ⟨h₂,h₂'⟩ := (fits_swing hi hα hv hh).transpose hu hm
  let a := fun y => radial α y * ∫ z, u z * echo f z y
  let b := fun y => radial α y * ∫ z, u z * swing V z y
  have he : action α c k u f V = fun y => k*a y + c*b y := by
    funext y
    rw [split_action hu hf.cont hf.small hv.continuous hh,transpose_even hu hf.cont hf.small,
      transpose_odd hu hv.continuous hh]
    unfold a b; ring
  have ha : Integrable (fun y => k*a y + c*b y) := (h₁.const_mul k).add (h₂.const_mul c)
  have hw := exhaust ha
  rw [integral_add (h₁.const_mul k) (h₂.const_mul c),integral_const_mul,integral_const_mul,
    h₁',h₂'] at hw
  rw [he]
  exact hw

omit [Nontrivial E] in
theorem compact_inner (hz : LocallyIntegrable Z) (hm : Measurable Z)
    (hv : Continuous V) (hh : HasCompactSupport V) : Integrable (fun x => ⟪V x,Z x⟫) := by
  apply (hz.integrable_smul_left_of_hasCompactSupport hv.norm hh.norm).norm.mono'
    (((show Continuous (fun q : E × E => ⟪q.1,q.2⟫) from
      continuous_fst.inner continuous_snd).measurable).comp (hv.measurable.prodMk hm)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [norm_smul,norm_norm]
  exact norm_inner_le_norm _ _

theorem smooth_integrals (hi : Integrable (gain 2 (b+2) : E → ℝ)) (hb : 0 < b)
    (hu : Integrable u) (hm : Measurable u) (hp : WeakGradient (potentialAt b D u) Z)
    (hz : LocallyIntegrable Z) (hz' : Measurable Z)
    (hf : Probe f G) (hg : ContDiff ℝ 1 G) (hv : ContDiff ℝ 1 V) (hh : HasCompactSupport V) :
    InLimit (action (b+2) (D*(b/2)) (D*(b/2)*((b+2)-(finrank ℝ E : ℝ))) u f V)
      (∫ x, ⟪V x-G x,Z x⟫) := by
  simp_rw [inner_sub_left]
  rw [integral_sub (compact_inner hz hz' hv.continuous hh)
    (compact_inner hz hz' hf.grad hf.localG),sub_eq_add_neg (∫ x, ⟪V x,Z x⟫),
    divergence_pair hi hb hu hm hp hz hf hg,velocity_pair hi hb hu hm hp hz hv hh,add_comm (D*(b/2)*volumeBill (b+2) u (swing V))]
  exact integral_form hi (by linarith) hu hm hf hg hv hh _ _

#print axioms integral_form
#print axioms compact_inner
#print axioms smooth_integrals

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

/-- With D the coefficient of (4.11), the factor 1/2 in the
symmetric first derivative is included in this coefficient. -/
def transportFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s D : ℝ) := D * (Dissipation.order E s / 2)

def divergenceFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s D : ℝ) := transportFactor E s D * (2-2*s)

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem factors_positive (hs : subcritical E s) (hd : 0 < D) :
    0 < transportFactor E s D ∧ 0 < divergenceFactor E s D := by
  have hb : 0 < Dissipation.order E s := sub_pos.mpr hs.2
  have he : 0 < 2-2*s := by linarith only [hs.1.2]
  unfold divergenceFactor transportFactor
  constructor <;> positivity

theorem smoothed_pressure (hs : subcritical E s) (hu : Integrable u) (hm : Measurable u)
    (hp : WeakGradient (potentialAt (Dissipation.order E s) D u) Z)
    (hz : LocallyIntegrable Z) (he : Measurable Z) :
    Smoothed s (transportFactor E s D) (divergenceFactor E s D) u Z := by
  intro n f G V hf hv hh
  have hV := (hv.integrable_of_hasCompactSupport hh (μ:=volume)).locallyIntegrable
  have hG := (hf.grad.integrable_of_hasCompactSupport hf.localG (μ:=volume)).locallyIntegrable
  have hw := wash_dual n (hv.sub hf.grad) (hh.sub hf.localG) hz he
  change (∫ x, ⟪V x-G x,wash n Z x⟫) = ∫ z, ⟪wash n (fun x => V x-G x) z,Z z⟫ at hw
  rw [action_move n hu hm hf.cont hf.small hv hh,hw,wash_sub n hV hG]
  have hr : order E s = Dissipation.order E s + 2 := by unfold order Dissipation.order; ring
  have hi := hs.weights.1
  rw [hr] at hi
  have hb : 0 < Dissipation.order E s := sub_pos.mpr hs.2
  have hx := smooth_integrals hi hb hu hm hp hz he (hf.average n) (wash_c1 hG n)
    (wash_c1 hV n) (wash_small n hh)
  rw [← hr,show order E s - (finrank ℝ E : ℝ) = 2-2*s by unfold order; ring] at hx
  exact hx

#print axioms factors_positive
#print axioms smoothed_pressure

end NonLocalLib.Application.E7Fifth.Viscous
