module

public import NonLocalLib.Application.E3MeasureVanishing
public import NonLocalLib.Application.E3MeasurePassage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Single-scale excess recurrence for the actual limiting solution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}


variable {uj gj fj wj : ℕ → E → ℝ} {ext : E → ℝ}
variable {dta : Approximation μ ν Ω p σ L u}
def charge (ν : Measure E) (p σ : ℝ) (o : E) (r : ℝ) :=
  packet (dim E) p σ r (ν.real (ball o (2*r)))

def Recursion (μ : Measure E) (p σ L l B : ℝ) :=
  ∀ (ν : Measure E) (Ω : Set E) (u : E → ℝ) (o : E) (r : ℝ),
    Approximation μ ν Ω p σ L u → 0 < r → ball o r ⊆ Ω →
    globalValue μ p σ u o (l*r) ≤ (1/2)*globalValue μ p σ u o r + B*charge ν p σ o r

theorem recursion (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : s ∈ Ioo (0:ℝ) 1) (hp : 2-s/dim E < p) (hL : 1 ≤ L) :
    ∃ l B : ℝ, 0 < l ∧ l ≤ 1/4 ∧ 0 < B ∧ Recursion μ p (s*p) L l B := by
  have ho := orders μ (above_one (dim_one (E:=E)) hs hp) hs
  obtain ⟨C,hC,hc⟩ := stability ho
  let ε := 1/(2*C*C)
  have hε : 0 < ε := by unfold ε;positivity
  obtain ⟨l,B,hl,hl',hB,hb⟩ := improvement μ hs hp hL hε
  refine ⟨l,C*B,hl,hl',mul_pos hC hB,?_⟩
  intro ν Ω u o r a₀ hr hi
  rw [show (1:ℝ)/2 = C*ε*C by unfold ε;field_simp]
  have hr' := mul_pos hl hr
  refine passage ho.exp hr hC hB (a₀.vanish ho o hr) (a₀.vanish ho o hr')
    (fun j => load_nn μ (a₀.fj j) o r) (a₀.upper o r hr) ?_
  intro j
  have hm := a₀.profile ho
  have hm' := ho.of_space (a₀.energy j)
  have h₁ := hc u _ o _ hm hm' hr'
  rw [gauge_sym μ p (s*p) u (a₀.uj j)] at h₁
  have h₂ := hb Ω a₀.kernel a₀.law _ _ o r a₀.weight (a₀.energy j)
    (a₀.density j) (a₀.weak j) hr hi
  have h₃ := mul_le_mul_of_nonneg_left (hc _ u o _ hm' hm hr) hε.le
  exact h₁.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (h₂.trans (add_le_add_left h₃ _)) _) hC.le)

#print axioms recursion

end NonLocalLib.Application.E3.MeasureData
