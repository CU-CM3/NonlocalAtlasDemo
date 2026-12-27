module

public import NonLocalLib.Application.F1EndpointQuantile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A dyadic family above any median, including functions with plateaus
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {b₀ : ℝ}

def mass (k : ℕ) : ℝ := (1/2:ℝ)^k

theorem mass_pos (k : ℕ) : 0 < mass k := by unfold mass; positivity
theorem mass_le (k : ℕ) : mass k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
theorem mass_next (k : ℕ) : mass (k+1) = mass k / 2 := by unfold mass; rw [pow_succ];ring
theorem mass_fall (k : ℕ) : mass k/2 ∈ Ioo (0:ℝ) 1 :=
  ⟨half_pos (mass_pos _),by linarith [mass_le k]⟩

structure Median (μ : Measure X) (f : X → ℝ) (m : ℝ) : Prop where
  upper : tail μ f m ≤ 1/2
  lower : 1/2 ≤ μ.real {x | m ≤ f x}

theorem has_median (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f) :
    ∃ m, Median μ f m := by
  obtain ⟨u,l⟩ := quantile_laws μ hf (show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  exact ⟨_,u,l⟩

theorem Median.neg {m : ℝ} (h : Median μ f m) (hf : Measurable f) :
    Median μ (fun x => -f x) (-m) := by
  have a := measureReal_compl (μ := μ) (measurableSet_le (measurable_const (a := m)) hf)
  have b := measureReal_compl (μ := μ) (measurableSet_lt (measurable_const (a := m)) hf)
  rw [probReal_univ] at a b
  constructor
  · unfold tail
    rw [show {x | -m < -f x} = {x | m ≤ f x}ᶜ by ext; simp]
    linarith [h.lower]
  · rw [show {x | -m ≤ -f x} = {x | m < f x}ᶜ by ext; simp]
    have l := h.upper
    unfold tail at l
    linarith

structure Levels (μ : Measure X) (f : X → ℝ) (b : ℕ → ℝ) : Prop where
  mono : Monotone b
  upper : ∀ k, tail μ f (b k) ≤ mass k/2
  lower : ∀ k, mass k/2 ≤ μ.real {x | b k ≤ f x}

theorem Median.levels {m : ℝ} (h : Median μ f m) (hf : Measurable f) :
    ∃ b, b 0 = m ∧ Levels μ f b := by
  let b := fun k => max m (quantile μ f (mass k/2))
  have a := h.upper
  have h₀ : b 0 = m := max_eq_left (csInf_le (safe_bdd μ hf (mass_fall 0).2) (by simpa [safe,mass] using a))
  refine ⟨b,h₀,monotone_nat_of_le_succ (fun k => max_le_max le_rfl ?_),?_,?_⟩
  · exact quantile_mono μ hf (mass_fall (k+1)).1 (mass_fall k).2
      (by rw [mass_next];linarith [mass_pos k])
  · exact fun k => (tail_anti μ f (le_max_right _ _)).trans (quantile_laws μ hf (mass_fall k)).1
  · intro k
    dsimp only [b]
    rcases le_total m (quantile μ f (mass k/2)) with u|u
    · rw [max_eq_right u]
      exact (quantile_laws μ hf (mass_fall k)).2
    rw [max_eq_left u]
    exact (show mass k/2 ≤ 1/2 by linarith [mass_le k]).trans h.lower

end NonLocalLib.Application.F1.Endpoint
