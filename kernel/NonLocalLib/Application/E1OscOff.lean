module

public import NonLocalLib.Application.E1OscNormalize
public import NonLocalLib.Application.E3Signed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · No restriction on the diagonal values in (1.4)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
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

variable {Φ : ℝ → ℝ}
open E3Signed

def off (K : E → E → ℝ) (x y : E) := if x = y then 0 else K x y

def Bounds (a L : ℝ) (K : E → E → ℝ) :=
  ∀ x y, x ≠ y → E3Signed.reference a x y / L ≤ K x y ∧
    K x y ≤ L * E3Signed.reference a x y

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [Nontrivial E]
    [MeasurableSpace E] in
theorem off_bounds (ha : 0 < a) (hL : 1 ≤ L) (he : Bounds a L K₀) :
    SignedTest.Elliptic (off K₀) (E3Signed.reference a) L := by
  have hl := zero_lt_one.trans_le hL
  have h (x y : E) : E3Signed.reference a x y / L ≤ off K₀ x y ∧
      off K₀ x y ≤ L * E3Signed.reference a x y := by
    by_cases h : x = y
    · subst y
      simp [off,E3Signed.reference,radial,zero_rpow (neg_ne_zero.mpr ha.ne')]
    simpa only [off,ite_eq_right h] using he x y h
  refine ⟨hl.le,fun x y => (div_nonneg (rad_nn _ _) hl.le).trans (h x y).1,
    fun x y => (div_le_iff₀' hl).mp (h x y).1,fun x y => (h x y).2,?_⟩
  intro x y
  simpa only [E3Signed.reference,radial,norm_sub_rev y x] using (h y x).2

omit [Nontrivial E] in
theorem off_meas (hm : Measurable (fun z : E × E => K₀ z.1 z.2)) :
    Measurable (fun z : E × E => off K₀ z.1 z.2) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const hm

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem off_weak (hw : Distributional μ Ω K₀ Φ u) : Distributional μ Ω (off K₀) Φ u := by
  intro ζ hd hf hi
  refine (integral_congr_ae ?_).trans (hw ζ hd hf hi)
  filter_upwards with z
  by_cases h : z.1 = z.2
  · simp [h]
  · simp [off,h]

end NonLocalLib.Application.E1.Osc
