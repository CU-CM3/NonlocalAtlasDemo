module

public import NonLocalLib.Application.H5PathAfter
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Law from the sampled state

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
Integrating the raw process laws against any initial distribution
preserves the deterministic Markov tests. The constant kernel is
used only to express this integral of path laws.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}


variable {U V : Path X → ℝ≥0} {b : ℝ≥0}

variable {κ : Kernel (Path X) (Path X)}

abbrev mixed (P : Measure (Path X)) (κ : Kernel (Path X) (Path X)) :=
  (κ ∘ₖ Kernel.const Unit P) ()

omit [ProperSpace X] in
theorem mixture_evolves [IsFiniteMeasure P] [IsMarkovKernel κ]
    (h : ∀ p, Evolves A (κ p)) : Evolves A (mixed P κ) := by
  intro u w hw I hi D hd f
  have hm (i : ℝ≥0) (g : Phase X) : Integrable (fun p => g (p i)) (mixed P κ) :=
    (integrable_const ‖g‖).mono'
      ((map_continuous g).measurable.comp (slot_meas i)).aestronglyMeasurable
      (Eventually.of_forall fun _ => g.toBCF.norm_coe_le_norm _)
  rw [Kernel.setIntegral_comp (strip_meas I hd) (hm w f).integrableOn,
    Kernel.setIntegral_comp (strip_meas I hd) (hm u (A.T (w-u) f)).integrableOn]
  exact integral_congr_ae (Eventually.of_forall fun p => h p u w hw I hi D hd f)

def reload (hL : Measurable L) (hm : Measurable U) : Kernel (Path X) (Path X) :=
  ⟨fun p => L (sample false (U p) p),hL.comp ((sample_meas false).comp (hm.prodMk measurable_id))⟩

theorem Canonical.reloads (hc : Canonical A L) (hL : Measurable L)
    (hm : Measurable U) : IsMarkovKernel (reload hL hm) :=
  ⟨fun _ => (hc.laws _).prob⟩

#print axioms mixture_evolves

end NonLocalLib.Application.H5Path
