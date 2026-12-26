module

public import NonLocalLib.Application.E6InitialSlab
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A pressure in L² on the whole open positive half-line
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Initial

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m a h k t s b B : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}
    {u v : bounded μ}

theorem cover {Y : Type*} [NormedAddCommGroup Y] {G : ℝ → Y} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ a b, 0 < a → a ≤ b →
      MemLp G 2 (volume.restrict (Ioc a b)) ∧ (∫ t in Ioc a b, ‖G t‖^2) ≤ K) :
    MemLp G 2 (volume.restrict (Ioi 0)) ∧ (∫ t in Ioi (0:ℝ), ‖G t‖^2) ≤ K := by
  let d := fun n : ℕ => (n:ℝ)+1
  let S := fun n => Ioc (d n)⁻¹ (d n)
  have hd (n : ℕ) : 0 < d n := by unfold d;positivity
  have hc : Monotone S := by
    intro n k hnk
    have h' : d n ≤ d k := add_le_add_left (by exact_mod_cast hnk : (n:ℝ) ≤ k) _
    exact Ioc_subset_Ioc (by simpa only [one_div] using one_div_le_one_div_of_le (hd n) h') h'
  have he : Ioi (0:ℝ) = ⋃ n, S n := by
    ext t
    constructor
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_gt (max t t⁻¹)
      have h' : max t t⁻¹ < d n := hn.trans (lt_add_one _)
      exact mem_iUnion.mpr ⟨n,(inv_lt_comm₀ (hd n) ht).mpr ((le_max_right _ _).trans_lt h'),
        (le_max_left _ _).trans h'.le⟩
    intro ht
    obtain ⟨n,hn⟩ := mem_iUnion.mp ht
    exact (inv_pos.mpr (hd n)).trans hn.1
  have hi (n : ℕ) : MemLp G 2 (volume.restrict (S n)) ∧ (∫ t in S n, ‖G t‖^2) ≤ K := by
    have h₁ : 1 ≤ d n := le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact h _ _ (inv_pos.mpr (hd n)) ((inv_le_one_of_one_le₀ h₁).trans h₁)
  have hm : AEStronglyMeasurable G (volume.restrict (Ioi 0)) := by
    rw [he,aestronglyMeasurable_iUnion_iff]
    exact fun n => (hi n).1.aestronglyMeasurable
  have hb : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (‖G t‖^2)) ≤ ENNReal.ofReal K := by
    rw [he,setLIntegral_iUnion_of_directed _ hc.directed_le]
    refine iSup_le fun n => ?_
    have hm' := (hi n).1
    have h₂ := (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mp hm'
    rw [← ofReal_integral_eq_lintegral_ofReal h₂ (Eventually.of_forall fun t => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hi n).2
  have hn : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ ‖G t‖^2 :=
    Eventually.of_forall fun _ => sq_nonneg _
  have hj : IntegrableOn (fun t => ‖G t‖^2) (Ioi (0:ℝ)) := ⟨hm.norm.pow 2,
    (hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hj hn] at hb
  exact ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hj,(ENNReal.ofReal_le_ofReal_iff hK).mp hb⟩

#print axioms cover

end Initial

end NonLocalLib.Application.E6Continue
