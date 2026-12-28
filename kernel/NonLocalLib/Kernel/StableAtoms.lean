module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No atoms for positive strictly stable laws

A maximal atom of a positive law cannot survive twofold convolution with a dilation greater than two. This needs no Fourier inversion or density theorem.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.StableAtoms

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}

theorem largest {x : ℝ} (hx : 0 < μ {x}) :
    ∃ a : ℝ, 0 < μ {a} ∧ (∀ z : ℝ, μ {z} ≤ μ {a}) ∧
      ∀ z : ℝ, μ {a} ≤ μ {z} → z ≤ a := by
  let s := {z : ℝ | μ {x} ≤ μ {z}}
  have hf : s.Finite := by
    by_contra h
    exact (measure_ne_top μ s) (Set.Infinite.meas_eq_top h ⟨_,hx.ne',fun _ hz => hz⟩)
  obtain ⟨b,hb,hb'⟩ := hf.exists_maximalFor (fun z => μ {z}) s ⟨x,le_refl (μ {x})⟩
  have hb₀ : μ {x} ≤ μ {b} := hb
  have hu (z : ℝ) : μ {z} ≤ μ {b} :=
    le_of_not_gt fun he => he.not_ge (hb' (hb₀.trans he.le) he.le)
  have ht : {z : ℝ | μ {b} ≤ μ {z}}.Finite := hf.subset fun _ hz => hb₀.trans hz
  obtain ⟨a,ha,ha'⟩ := ht.exists_maximal ⟨b,le_refl (μ {b})⟩
  have hn : μ {b} ≤ μ {a} := ha
  exact ⟨a,hx.trans_le (hb₀.trans hn),fun z => (hu z).trans hn,
    fun z hz => le_of_not_gt fun e => e.not_ge (ha' (hn.trans hz) e.le)⟩

omit [IsProbabilityMeasure μ] in
theorem at_atom {a : ℝ} (ha : 0 < μ {a}) {p : ℝ → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    p a := by
  by_contra h
  exact ha.ne' (measure_mono_null (singleton_subset_iff.mpr h) (ae_iff.mp hp))

/-- The rightmost atom of maximal mass would force another, strictly
larger location with that same mass. -/
theorem diffuse (hc : 2 < c) (hp : ∀ᵐ x ∂μ, 0 < x)
    (he : ∀ a : ℝ, μ {a} = (μ.prod μ) {x : ℝ × ℝ | x.1+x.2 = c*a})
    (x : ℝ) : μ {x} = 0 := by
  by_contra hn
  obtain ⟨a,ha,hm,hr⟩ := largest (pos_of_ne_zero hn)
  have h : 0 < a := at_atom ha hp
  have hz := he a
  have hq : MeasurableSet {x : ℝ × ℝ | x.1+x.2 = c*a} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  rw [Measure.prod_apply hq] at hz
  have hy (z : ℝ) : (Prod.mk z) ⁻¹' {x : ℝ × ℝ | x.1+x.2 = c*a} = {c*a-z} := by
    ext y
    change z+y = c*a ↔ y = c*a-z
    rw [add_comm,eq_sub_iff_add_eq]
  simp_rw [hy] at hz
  have hl : (fun z : ℝ => μ {c*a-z}) =ᵐ[μ] fun _ => μ {a} := by
    apply ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall fun z => hm (c*a-z))
    · rw [← hz]
      exact measure_ne_top _ _
    · exact aemeasurable_const
    · simpa only [lintegral_const,measure_univ,mul_one] using hz.le
  have h' : μ {c*a-a} = μ {a} := at_atom ha hl
  have hu := hr _ h'.ge
  nlinarith

#print axioms diffuse

end NonLocalLib.Kernel.StableAtoms
