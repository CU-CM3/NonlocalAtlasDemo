module

public import NonLocalLib.Application.E5FifthHalfSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Uniqueness of the extension in gradient energy

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1 (2010).
Integrate the homogeneous weak identity against every product test.
Density first gives equality of the vector primitives. Differentiating
those primitives avoids exchanging an uncountable family of tests with
a pointwise almost-everywhere statement.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Fifth
open MeasureTheory Filter Topology Real Set Module
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E5Harmonic E5Physical E5Raw E6Continue E6Continue.Spectral E6TimePairing
open E6Continue.Distribution
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b : ℝ} {f g : State E} {U V : ℝ≥0 → State E}
    {G : ℝ → Sobolev E oneOrder}

omit [Nontrivial E] in
theorem fields_total {Z : Dir E} (h : ∀ p : Height, ∀ u : tests E,
    ⟪E5Physical.field p u,Z⟫ = 0) : Z = 0 := by
  have hd : (fun X : Dir E => ⟪X,Z⟫) = fun _ => 0 := by
    apply (dense_image (realSum E)).equalizer
    · exact continuous_id.inner continuous_const
    · exact continuous_const
    funext a
    change ⟪intoClosure (realSum E) a,Z⟫ = (0:ℝ)
    induction a using Finsupp.induction_linear with
    | zero => rw [map_zero,inner_zero_left]
    | add a b ha hb => rw [map_add,inner_add_left,ha,hb,zero_add]
    | single z r =>
      rw [show Finsupp.single z r = r • Finsupp.single z (1:ℝ) by simp,map_smul]
      change ⟪r • E5Physical.field z.1 z.2,Z⟫ = (0:ℝ)
      exact (real_inner_smul_left (E5Physical.field z.1 z.2) Z r).trans
        (by rw [h,mul_zero])
  exact inner_self_eq_zero.mp (congrFun hd Z)

variable {W Z : ℝ → Dir E}

omit [Nontrivial E] in
theorem primitive_eq (h : RawEquations m U W) (k : RawEquations m U Z)
    (hb : 0 < b) : (∫ t in (0:ℝ)..b, W t) = ∫ t in (0:ℝ)..b, Z t := by
  obtain ⟨hW,h₁⟩ := h.2 b hb
  obtain ⟨hZ,h₂⟩ := k.2 b hb
  have hi := hW.integrable (by norm_num)
  have hj := hZ.integrable (by norm_num)
  rw [intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_of_le hb.le,
    ← sub_eq_zero,← integral_sub hi hj]
  apply fields_total
  intro p u
  change ⟪E5Physical.field p u, ∫ a in Ioc 0 b, (W-Z) a⟫ = (0:ℝ)
  rw [← integral_inner (𝕜:=ℝ) (hi.sub hj)]
  have hg := Integrable.const_inner (𝕜:=ℝ) (E5Physical.field p u) (hi.sub hj)
  symm
  refine (sub_self (0:ℝ)).symm.trans
    (E6Continue.Distribution.integrate (F:=fun _ => 0) continuous_const hb.le hg ?_)
  intro η hη
  have hη' : Continuous η := hη.1.continuous
  have hi' : IntegrableOn (fun t => ⟪E5Physical.field p u,W t⟫ * η t) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
        (Integrable.const_inner (𝕜:=ℝ) (E5Physical.field p u) hi)).mul_continuousOn
          hη'.continuousOn)
  have hj' : IntegrableOn (fun t => ⟪E5Physical.field p u,Z t⟫ * η t) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
        (Integrable.const_inner (𝕜:=ℝ) (E5Physical.field p u) hj)).mul_continuousOn
          hη'.continuousOn)
  simp only [Pi.sub_apply,inner_sub_right,sub_mul,zero_mul,integral_zero]
  rw [integral_sub hi' hj',← h₁ η hη p u,← h₂ η hη p u,sub_self]

omit [Nontrivial E] in
theorem extension_unique (h : RawEquations m U W) (k : RawEquations m U Z) :
    ∀ᵐ t : ℝ, 0 < t → W t = Z t := by
  change ∀ᵐ t : ℝ, t ∈ Ioi (0:ℝ) → W t = Z t
  rw [← ae_restrict_iff' measurableSet_Ioi]
  apply ae_ray
  intro b hb
  have h₀ : 0 < b+1 := by positivity
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le h₀.le).mpr
    ((h.2 _ h₀).1.integrable (by norm_num))
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le h₀.le).mpr
    ((k.2 _ h₀).1.integrable (by norm_num))
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hi.ae_hasDerivAt_integral,hj.ae_hasDerivAt_integral] with t hi' hj' ht
  have ht' : t ∈ uIcc (0:ℝ) (b+1) := by
    rw [uIcc_of_le h₀.le]
    exact ⟨ht.1.le,ht.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have he : (fun r => ∫ s in (0:ℝ)..r, W s) =ᶠ[𝓝 t] fun r => ∫ s in (0:ℝ)..r, Z s := by
    filter_upwards [lt_mem_nhds ht.1] with r hr
    exact primitive_eq h k hr
  exact ((hi' ht' 0 left_mem_uIcc).congr_of_eventuallyEq he.symm).unique (hj' ht' 0 left_mem_uIcc)

#print axioms extension_unique

end NonLocalLib.Application.E5Fifth
