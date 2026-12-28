module

public import NonLocalLib.Application.H5PathRepresentatives
public import NonLocalLib.Application.H5PathCompletionTest
public import NonLocalLib.Application.H5PathFellerData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The actual conditional law under the completed measure

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702, 1708–1709 and 1715–1717.
DOI 10.1214/13-AOP905.
A completed optional time can be changed on a null set to a
coordinate-measurable optional time. Transfer both the observation
and its stopping field, then lift the conditional law back.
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


variable {J : X × ℝ → Flow X}

variable {R : Path X → ℝ} {E : Set (Path X)}

def later (T : Path X → ℝ) (d : ℝ) (f : Payoff X) (p : Path X) :=
  lags false (T p + d) f p

theorem FellerData.completed (h : FellerData A L J)
    (ho : Optional (completedFlow (L z) (J z)) T)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ y, |Function.uncurry f y| ≤ C)
    (hd : 0 ≤ d) :
    (L z).completion[later T d f ∘ rawMap (L z) | completeStop (L z) (J z) T ho]
      =ᵐ[(L z).completion] (predict L T d f ∘ rawMap (L z)) := by
  have := h.prob z
  have hu := h.usual z
  obtain ⟨R,hR,ht⟩ := hu.represent_time ho
  have hv := hu.observed (h.adapted z) (h.regular z) hR
  have hl : Measurable (later R d f) :=
    hf.comp ((pair_meas false).comp (((hR.ambient hu).add_const d).prodMk measurable_id))
  have hi (B : Set (Path X)) (hB : MeasurableSet[physical (J z) R hR] B) :
      (∫ p in B, later R d f p ∂L z) = ∫ p in B, predict L R d f p ∂L z :=
    hv.integral h.canonical hu (h.raw.raw z) hd hf hb hB
  have he := complete_condition hv.ambient hl (hv.predict_meas h.canonical h.meas hf d)
    (fun _ => hb _) (h.canonical.predict_bound hb _ _) hi
  have h₁ : later T d f ∘ rawMap (L z) =ᵐ[(L z).completion] later R d f ∘ rawMap (L z) := by
    change later T d f =ᵐ[L z] later R d f
    exact ht.mono fun _ hp => by simp only [later,hp]
  have h₂ : predict L T d f ∘ rawMap (L z) =ᵐ[(L z).completion]
      predict L R d f ∘ rawMap (L z) := by
    change predict L T d f =ᵐ[L z] predict L R d f
    exact ht.mono fun _ hp => by simp only [predict,hp]
  rw [hu.represent_field ho hR ht]
  exact (condExp_congr_ae h₁).trans (he.trans h₂.symm)

#print axioms FellerData.completed

end NonLocalLib.Application.H5Path
