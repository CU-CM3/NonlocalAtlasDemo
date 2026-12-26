module

public import NonLocalLib.Application.E5RawInput
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Integrability of the reference gradient at the initial time

For bounded initial data the implicit scheme gives
‖G(t)‖² ≤ storage(f) / t. Its square root is locally integrable
up to zero. This is enough for the integrated comparison.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Raw
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

open E5Harmonic

open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}


open E5Physical E5Velocity E6Continue.Distribution E6Continue.Density
variable {P Q : ℝ → Energy (bond E 1)} {W : ℝ → Dir E} {t : ℝ}

theorem near_zero (hb : 0 < b)
    (hP : Entropy.Input volume (bond E 1) m (fun t => U t.toNNReal) P) :
    AEStronglyMeasurable P (volume.restrict (Ioc 0 b)) := by
  let d := fun n => min b (Height.mesh n)
  have hd (n : ℕ) : 0 < d n := lt_min hb (Height.mesh_pos n)
  have h₀ : Ioc (0:ℝ) b = ⋃ n : ℕ, Ioc (d n) b := by
    ext t
    constructor
    · intro ht
      obtain ⟨n,hn⟩ := (Height.mesh_limit.eventually (gt_mem_nhds ht.1)).exists
      exact mem_iUnion.mpr ⟨n,lt_of_le_of_lt (min_le_right _ _) hn,ht.2⟩
    intro ht
    obtain ⟨n,hn⟩ := mem_iUnion.mp ht
    exact ⟨(hd n).trans hn.1,hn.2⟩
  rw [h₀,aestronglyMeasurable_iUnion_iff]
  exact fun n => (hP.square _ _ (hd n) (min_le_left _ _)).aestronglyMeasurable

theorem inverse_sqrt {x S : ℝ} (ht : 0 < t) (h : x^2 ≤ S/t) :
    x ≤ Real.sqrt S * t ^ (-(1/2:ℝ)) := by
  have he : x ≤ Real.sqrt (S/t) := (le_abs_self _).trans
    ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt h))
  have hs : 0 ≤ S := by
    have hz := (le_div_iff₀ ht).mp ((sq_nonneg x).trans h)
    simpa only [zero_mul] using hz
  rw [Real.sqrt_div hs,Real.sqrt_eq_rpow t,div_eq_mul_inv] at he
  rw [Real.rpow_neg ht.le]
  exact he

theorem reference_int (hm : 0 < m) (hf : MemLp (⇑f) ⊤ volume)
    (hu : Boundary m f U)
    (hP : Entropy.Input volume (bond E 1) m (fun t => U t.toNNReal) P)
    (hb : 0 < b) :
    IntegrableOn P (Ioc 0 b) := by
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) oneOrder
    (coefficient_pos (E := E) oneOrder) hm
  let v : bounded (volume : Measure E) := ⟨f,hf⟩
  let S := storage volume m f
  have hI : IntervalIntegrable (fun t : ℝ => t ^ (-(1/2:ℝ))) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h₁ := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hI).const_mul
    (Real.sqrt S)
  apply h₁.mono' (near_zero hb hP)
  filter_upwards [ae_restrict_of_ae hP.power,ae_restrict_mem measurableSet_Ioc] with t hp ht
  have hκ : bond E 1 ≪ volume.prod volume := withDensity_absolutelyContinuous _ _
  obtain ⟨G,hg,h⟩ := instant_energy hκ hm hT v (Real.toNNReal_pos.mpr ht.1)
  have he : (T.run t.toNNReal v).val = U t.toNNReal := by
    rw [← T.agree,hu.identify hm hT]
  rw [he] at hg
  rw [unique_jump hg (hp ht.1),Real.coe_toNNReal _ ht.1.le] at h
  exact inverse_sqrt ht.1 h

#print axioms reference_int

end NonLocalLib.Application.E5Raw
