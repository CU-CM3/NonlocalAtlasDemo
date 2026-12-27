module

public import NonLocalLib.Application.E3MeasureShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · A scale-independent descent functional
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

structure Scheme (μ : Measure E) (p σ L : ℝ) where
  l : ℝ
  C : ℝ
  B : ℝ
  order : Orders μ p σ
  ratio : 0 < l
  small : l ≤ 1/4
  factor : 0 < C
  price : 0 < B
  scales : Scales μ p σ l⁻¹ C
  recurs : Recursion μ p σ L l B

theorem build_scheme (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : s ∈ Ioo (0:ℝ) 1) (hp : 2-s/dim E < p) (hL : 1 ≤ L) :
    Nonempty (Scheme μ p (s*p) L) := by
  have ho := orders μ (above_one (dim_one (E:=E)) hs hp) hs
  obtain ⟨l,B,hl,hl',hB,hb⟩ := recursion μ hs hp hL
  obtain ⟨C,hC,hc⟩ := scales ho (inv_pos.mpr hl)
  exact ⟨l,C,B,ho,hl,hl',hC,hB,hc,hb⟩

def Scheme.fee (d : Scheme μ p σ L) := d.B * (2*enlargement (dim E) p)

def Scheme.bound (d : Scheme μ p σ L) := 1+2*d.C*d.C+2*d.C*d.fee

def Scheme.budget (d : Scheme μ p σ L) (ν : Measure E) (u : E → ℝ) (o : E) (r : ℝ) :=
  globalValue μ p σ u o r +
    2*d.C*(globalValue μ p σ u o (r/4)+d.fee*wolff ν p σ o r)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem Scheme.positive (d : Scheme μ p σ L) : 0 < d.fee :=
  mul_pos d.price (by unfold enlargement;positivity)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem Scheme.bound_pos (d : Scheme μ p σ L) : 0 < d.bound := by
  have h := d.positive
  have h' := d.factor
  unfold bound
  positivity

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem Scheme.ratio_lt (d : Scheme μ p σ L) : d.l < 1 := d.small.trans_lt (by norm_num)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem Scheme.nn (d : Scheme μ p σ L) (ν : Measure E) (u : E → ℝ) (o : E) (hr : 0 < r) :
    0 ≤ d.budget ν u o r :=
  add_nonneg (global_nn _ _ _ _ _ hr) (mul_nonneg (mul_pos (by norm_num) d.factor).le
    (add_nonneg (global_nn _ _ _ _ _ (by positivity))
      (mul_nonneg d.positive.le (wolff_nn _ _ _ _ _))))

end NonLocalLib.Application.E3.MeasureData
