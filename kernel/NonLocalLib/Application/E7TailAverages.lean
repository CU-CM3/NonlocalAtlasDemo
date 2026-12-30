module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import NonLocalLib.Application.E7TailTime
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Space averaging and commutators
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

open scoped Convolution
open ContinuousLinearMap
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y}
    {n : ℕ}

def scale (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

def bump (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    ContDiffBump (0:E) :=
  ⟨scale n/2,scale n,by unfold scale; positivity,half_lt_self (by unfold scale; positivity)⟩

def moll (n : ℕ) : E → ℝ := (bump E n).normed volume

def wash (n : ℕ) (g : E → Y) (x : E) := ∫ z, moll n (x-z) • g z

theorem scale_zero : Tendsto scale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

omit [Nontrivial E] in
theorem wash_eq (n : ℕ) (g : E → Y) :
    wash n g = moll n ⋆[lsmul ℝ ℝ,volume] g := by
  funext x
  exact (convolution_eq_swap (lsmul ℝ ℝ)).symm

omit [Nontrivial E] in
theorem wash_section (n : ℕ) (hg : LocallyIntegrable g) (x : E) :
    Integrable (fun z => moll n (x-z) • g z) :=
  ((bump E n).hasCompactSupport_normed.convolutionExists_left
    (lsmul ℝ ℝ) (bump E n).continuous_normed hg x).integrable_swap

omit [Nontrivial E] in
theorem wash_cont (n : ℕ) (hg : LocallyIntegrable g) : Continuous (wash n g) := by
  rw [wash_eq]
  exact (bump E n).hasCompactSupport_normed.continuous_convolution_left
    _ (bump E n).continuous_normed hg

omit [Nontrivial E] in
theorem wash_integrable (n : ℕ) (hg : Integrable g) : Integrable (wash n g) := by
  rw [wash_eq]
  exact (bump E n).integrable_normed.integrable_convolution _ hg

omit [Nontrivial E] in
theorem wash_integral [CompleteSpace Y] (n : ℕ) (hg : Integrable g) :
    (∫ x, wash n g x) = ∫ x, g x := by
  rw [wash_eq,moll,integral_convolution (lsmul ℝ ℝ) (bump E n).integrable_normed hg]
  rw [ContDiffBump.integral_normed,lsmul_apply,one_smul]

omit [Nontrivial E] in
theorem wash_ae [CompleteSpace Y] (hg : LocallyIntegrable g) :
    ∀ᵐ x ∂volume, Tendsto (fun n => wash n g x) atTop (𝓝 (g x)) := by
  simp_rw [wash_eq]
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ:=bump E) (K:=2) scale_zero (Eventually.of_forall fun n => by
      change scale n ≤ 2 * (scale n/2); linarith) hg

#print axioms scale_zero
#print axioms wash_eq
#print axioms wash_section
#print axioms wash_cont
#print axioms wash_integrable
#print axioms wash_integral
#print axioms wash_ae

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

open scoped Convolution
open ContinuousLinearMap
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y}
    {n : ℕ}

omit [Nontrivial E] in
theorem moll_mass (n : ℕ) (x : E) :
    Integrable (fun z => moll n (x-z)) ∧ (∫ z, moll n (x-z)) = 1 := by
  refine ⟨((bump E n).integrable_normed.comp_sub_left x),?_⟩
  rw [integral_sub_left_eq_self,moll,ContDiffBump.integral_normed]

omit [Nontrivial E] in
theorem wash_nonneg (hu : 0 ≤ᵐ[volume] u) (n : ℕ) (x : E) :
    0 ≤ wash n u x :=
  integral_nonneg_of_ae (hu.mono fun _ hz =>
    smul_nonneg ((bump E n).nonneg_normed _) hz)

omit [Nontrivial E] in
theorem wash_le (hu : Integrable u) (n : ℕ) (x : E)
    (hv : ∀ᵐ z ∂volume, ‖x-z‖ < scale n → u z ≤ B) : wash n u x ≤ B := by
  have hb : Integrable (fun z => moll n (x-z) * B) := (moll_mass n x).1.mul_const B
  apply (integral_mono_ae (wash_section n hu.locallyIntegrable x) hb _).trans_eq
  · rw [integral_mul_const,(moll_mass n x).2,one_mul]
  filter_upwards [hv] with z hz
  by_cases ht : moll n (x-z) = 0
  · simp [ht]
  have hs : x-z ∈ Function.support (moll n) := ht
  rw [moll,ContDiffBump.support_normed_eq,mem_ball,dist_zero_right] at hs
  exact mul_le_mul_of_nonneg_left (hz hs) ((bump E n).nonneg_normed _)

omit [Nontrivial E] in
theorem wash_zero (hu : Integrable u) (n : ℕ) :
    Tendsto (wash n u) (cocompact E) (𝓝 0) := by
  have hc : HasCompactSupport (moll n : E → ℝ) := (bump E n).hasCompactSupport_normed
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous (bump E n).continuous_normed
  change Tendsto (fun x => ∫ z, moll n (x-z) • u z) _ _
  rw [← integral_zero E ℝ]
  have : (cocompact E).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact]
    infer_instance
  apply tendsto_integral_filter_of_dominated_convergence (fun z => B * ‖u z‖)
  · exact Eventually.of_forall fun x => (wash_section n hu.locallyIntegrable x).aestronglyMeasurable
  · exact Eventually.of_forall fun x => Eventually.of_forall fun z => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  · exact hu.norm.const_mul _
  · apply Eventually.of_forall
    intro z
    have hs := hc.comp_homeomorph (Homeomorph.subRight z)
    apply tendsto_const_nhds.congr'
    filter_upwards [IsCompact.compl_mem_cocompact hs] with x hx
    have hz := image_eq_zero_of_notMem_tsupport hx
    change moll n (x-z) = 0 at hz
    simp [hz]

omit [Nontrivial E] in
theorem Raw.average (h : Raw L M u) (n : ℕ) : Slice L M (wash n u) :=
  ⟨wash_cont n h.int.locallyIntegrable,wash_zero h.int n,
    fun x => ⟨wash_nonneg (h.bounds.mono fun _ hz => hz.1) n x,
      wash_le h.int n x (h.bounds.mono fun _ hz _ => hz.2)⟩,
    wash_integrable n h.int,(wash_integral n h.int).le.trans h.mass⟩

#print axioms moll_mass
#print axioms wash_nonneg
#print axioms wash_le
#print axioms wash_zero
#print axioms Raw.average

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

omit [Nontrivial E] in
theorem wash_square (hz : MemLp Z 2 volume) (n : ℕ) (x : E) :
    ‖wash n Z x‖^2 ≤ wash n (fun y => ‖Z y‖^2) x := by
  let w := wash n Z x
  have hZ := (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  have hu := wash_section n (hz.locallyIntegrable (by norm_num)) x
  have hv := wash_section n hZ.locallyIntegrable x
  have hf := (moll_mass n x).1.mul_const (‖w‖^2)
  have ht : (∫ y, 2*⟪w,moll n (x-y) • Z y⟫) ≤
      ∫ y, moll n (x-y) * ‖w‖^2 + moll n (x-y) • ‖Z y‖^2 := by
    refine integral_mono ((hu.const_inner w).const_mul 2) (hf.add hv) ?_
    intro y
    simp only [real_inner_smul_right,smul_eq_mul]
    have hnn : 0 ≤ moll n (x-y) := (bump E n).nonneg_normed _
    have h := norm_sub_sq_real w (Z y)
    linarith only [mul_nonneg hnn (show 0 ≤ ‖w‖^2-2*⟪w,Z y⟫+‖Z y‖^2 from
      h ▸ sq_nonneg (‖w-Z y‖))]
  rw [integral_const_mul,integral_inner hu,integral_add hf hv,integral_mul_const,
    (moll_mass n x).2] at ht
  change 2*⟪w,w⟫ ≤ 1 * ‖w‖^2 + wash n (fun y => ‖Z y‖^2) x at ht
  rw [real_inner_self_eq_norm_sq] at ht
  change ‖w‖^2 ≤ _
  linarith only [ht]

def carried (u : E → ℝ) (Z : E → E) (x : E) := u x • Z x

omit [Nontrivial E] in
theorem Raw.carried_two (h : Raw L M u) (hz : MemLp Z 2 volume) :
    MemLp (carried u Z) 2 volume := by
  have hm : AEStronglyMeasurable (carried u Z) volume :=
    h.meas.aestronglyMeasurable.smul hz.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hi := (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  apply (hi.const_mul (L^2)).mono' (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable
  filter_upwards [h.bounds] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _),carried,norm_smul,Real.norm_of_nonneg hx.1,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 2) (sq_nonneg _)

#print axioms wash_square
#print axioms Raw.carried_two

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

def mismatch (n : ℕ) (u : E → ℝ) (Z : E → E) (x : E) :=
  ‖error (wash n u) (wash n Z) (wash n (carried u Z)) x‖ ^ 2

def reserve (L : ℝ) (Z : E → E) (x : E) := 4*L^2*‖Z x‖^2

omit [Nontrivial E] in
theorem reserve_int (hz : MemLp Z 2 volume) (L : ℝ) : Integrable (reserve L Z) :=
  ((memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz).const_mul _

omit [Nontrivial E] in
theorem Raw.carry_bound (h : Raw L M u) (hz : MemLp Z 2 volume) (n : ℕ) (x : E) :
    ‖wash n (carried u Z) x‖^2 ≤ L^2 * wash n (fun y => ‖Z y‖^2) x := by
  have h₂ := h.carried_two hz
  refine (wash_square h₂ n x).trans ?_
  have ha := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂
  have hb := (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  unfold wash
  rw [← integral_const_mul]
  refine integral_mono_ae (wash_section n ha.locallyIntegrable x)
    ((wash_section n hb.locallyIntegrable x).const_mul _) ?_
  filter_upwards [h.bounds] with y hy
  rw [carried,norm_smul,Real.norm_of_nonneg hy.1,mul_pow,smul_eq_mul,smul_eq_mul,mul_left_comm]
  have hp : 0 ≤ moll n (x-y) := (bump E n).nonneg_normed _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.1 hy.2 2)
    (mul_nonneg hp (sq_nonneg _))

omit [Nontrivial E] in
theorem Raw.mismatch_le (h : Raw L M u) (hz : MemLp Z 2 volume) (n : ℕ) (x : E) :
    mismatch n u Z x ≤ wash n (reserve L Z) x := by
  let R := wash n (fun y => ‖Z y‖^2) x
  let y := wash n (carried u Z) x
  let z := wash n u x • wash n Z x
  have hy : ‖y‖^2 ≤ L^2 * R := h.carry_bound hz n x
  have hw := (h.average n).bounds x
  have hh : ‖z‖^2 ≤ L^2*R := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg hw.1,mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ hw.1 hw.2 2) (wash_square hz n x)
      (sq_nonneg _) (sq_nonneg _)
  have heq : wash n (reserve L Z) x = 4*L^2 * R := by
    unfold R wash reserve
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by simp only [smul_eq_mul]; ring
  rw [heq]
  change ‖y-z‖^2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le y z) 2).trans ?_
  linarith only [hy,hh,sq_nonneg (‖y‖-‖z‖)]

omit [Nontrivial E] in
theorem Raw.mismatch_int (h : Raw L M u) (hz : MemLp Z 2 volume) (n : ℕ) :
    Integrable (mismatch n u Z) := by
  have hf := wash_cont n ((h.carried_two hz).locallyIntegrable (by norm_num))
  have hg := wash_cont n (hz.locallyIntegrable (by norm_num))
  have hh := wash_cont n h.int.locallyIntegrable
  have hm : Continuous (mismatch n u Z) := by unfold mismatch error; fun_prop
  refine (wash_integrable n (reserve_int hz L)).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (show 0 ≤ mismatch n u Z x from sq_nonneg _)]
    exact h.mismatch_le hz n x

#print axioms reserve_int
#print axioms Raw.carry_bound
#print axioms Raw.mismatch_le
#print axioms Raw.mismatch_int

end NonLocalLib.Application.E7Fifth.Viscous
