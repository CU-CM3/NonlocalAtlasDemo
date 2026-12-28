module

public import NonLocalLib.Application.H5PathSeen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Completion separately for every starting law

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1710.
DOI 10.1214/13-AOP905.
For each starting state z the usual conditions concern only J z
and L z. The transition kernels themselves continue to involve the
entire Markov family. In particular events null under one starting
law need not be initial events under another starting law.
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

structure Startwise (L : Family X) (J : X × ℝ → Flow X) : Prop where
  meas : Measurable L
  adapted : ∀ z, Adapted (J z)
  usual : ∀ z, Usual (J z) (L z)
  raw : ∀ z, MarkovTest (J z) (L z) L
  quasi : ∀ z, Quasi (J z) (L z)

theorem Startwise.compose (h : Startwise L J) (hc : Canonical A L)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (hst : s ≤ t) (a : ℝ) (x : X) :
    start L false a s (residual (start L false) s t f) x = start L false a t f x := by
  obtain ⟨m,hm⟩ := (h.usual (x,a)).deterministic (h.adapted _) (hc.regular _) s
  have he := hm.integral hc (h.usual (x,a)) (h.raw _) (sub_nonneg.mpr hst) hf hb
    MeasurableSet.univ
  rw [Measure.restrict_univ] at he
  simp only [predict,show s+(t-s) = t by linarith] at he
  exact he.symm

theorem Startwise.residual (h : Startwise L J) (hc : Canonical A L)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (hqs : a ≤ s) (hst : s ≤ t) (x : X) (hr : 0 ≤ r) :
    H5RoundTwo.residual (start L false) a t (fun _ _ => 1) x r = 1 ∧
    H5RoundTwo.residual (start L false) a s
        (H5RoundTwo.residual (start L false) s t f) x r =
      H5RoundTwo.residual (start L false) a t f x r :=
  residual_laws _ _ hqs hst (fun _ _ _ => hc.one _ _ _ _)
    (fun _ _ _ => h.compose hc hf hb hst _ _) _ _ hr

#print axioms Startwise.residual

end NonLocalLib.Application.H5Path
