module

public import NonLocalLib.Application.H5PathTruncated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Localization of increasing optional sequences

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
The least upper bound condition in the extended real order implies ordinary convergence after capping. A countable set of cap levels suffices for the entire finite part.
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

variable {U : Extended X} {S : ℕ → Extended X}

theorem cap_converges {a : ℕ → WithTop ℝ} {b : WithTop ℝ}
    (hm : Monotone a) (hs : IsLUB (range a) b) (t : ℝ) :
    Monotone (fun n => capAt t (a n)) ∧
    Tendsto (fun n => capAt t (a n)) atTop (𝓝 (capAt t b)) := by
  have h₀ : Monotone (fun n => capAt t (a n)) := (capAt_mono t).comp hm
  refine ⟨h₀,tendsto_atTop_isLUB h₀ ⟨?_,?_⟩⟩
  · rintro _ ⟨n,rfl⟩
    exact capAt_mono t (hs.1 (mem_range_self n))
  intro s h
  apply (capAt_le _ _).mpr
  by_cases ht : t ≤ s
  · exact Or.inr ht
  apply Or.inl
  apply hs.2
  rintro _ ⟨n,rfl⟩
  exact ((capAt_le _ _).mp (h (mem_range_self n))).resolve_right ht

theorem FullData.extended_quasi (h : FullData A L J)
    (hs : ∀ n, CutTime (observed h z) (S n)) (hu : CutTime (observed h z) U)
    (hw : ∀ᵐ p ∂L z, Monotone (fun n => S n p) ∧ IsLUB (range (fun n => S n p)) (U p)) :
    ∀ᵐ p ∂L z, U p ≠ ⊤ →
      Tendsto (fun n => leading (readTime (S n) p) p) atTop
        (𝓝 (leading (readTime U p) p)) := by
  have hc (t : ℝ) := h.raw.positive_quasi z (fun n => capTime (S n) t) (capTime U t)
    (fun n => (hs n).finite t) (hu.finite t) (hw.mono fun _ hp => cap_converges hp.1 hp.2 t)
  filter_upwards [hw,ae_all_iff.mpr (fun k : ℕ => hc k)] with p hp he hf
  obtain ⟨k,hk⟩ := finite_level hf
  have h₀ : capTime U k p = readTime U p := capAt_eq hk
  have h₁ (n : ℕ) : capTime (S n) k p = readTime (S n) p :=
    capAt_eq ((hp.2.1 (mem_range_self n)).trans hk)
  simpa only [h₀,h₁] using he k

#print axioms FullData.extended_quasi

end NonLocalLib.Application.H5Path
