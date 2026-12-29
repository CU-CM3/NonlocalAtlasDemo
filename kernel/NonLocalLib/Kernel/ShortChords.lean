module
public import NonLocalLib.Kernel.SliceRetainedLower
public import NonLocalLib.Kernel.FiniteSlicePrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Open bodies with short segments on almost every line
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

/-- The admissible length can vary with the line. A disconnected line
window may consist of separate intervals at positive distances. -/
def shortSegments (D : Set ℝ) :=
  ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ t : ℝ, t ∈ D → t+s ∈ D → Icc t (t+s) ⊆ D

/-- Sample directions in the unit ball and origins in a slab of unit
length. Every line in the chosen direction has one unit of origins. -/
def shortChords (U : Set (Body d)) : Prop :=
  ∀ q : Body d, ‖q‖ = 1 →
    ∀ᵐ p ∂lineMeasure (volume.restrict (ball (0:Body d) 1)) (direction q),
    shortSegments (windowSet U (direction q) p)

theorem convex_short (hc : Convex ℝ U) : shortChords U := by
  intro q _
  refine .of_forall fun p => .of_forall fun s t hx hy => ?_
  exact (window_connected hc (direction q) p).out hx hy

theorem shortChords.lines (hc : shortChords U) (C : ℝ) (J : ℝ → ℝ) (hq : ‖q‖ = 1) :
    ∀ᵐ p ∂lineMeasure (bondMeasure d C J) (direction q),
      shortSegments (windowSet U (direction q) p) := by
  have ha : bondMeasure d C J ≪ volume.restrict (ball (0:Body d) 1) :=
    withDensity_absolutelyContinuous _ _
  exact ((ha.prod Measure.AbsolutelyContinuous.rfl).restrict _).ae_le (hc q hq)

theorem short_upper (H : Potential f a b) (ht : ∀ t ≥ 0, f t ≤ a*t)
    {D : Set ℝ} {A B : ℝ} {u : ℝ → ℝ}
    (hD : IsOpen D) (hc : shortSegments D) (hb : D ⊆ Ioo A B)
    (hm : Measurable u) (hu : IntegrableOn u D) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ENNReal.ofReal (action D f s (copyBack D s u)) ≤
      griffith D a b u := by
  filter_upwards [hc,self_mem_nhdsWithin] with s h₁ hs
  rw [copyBack_action H hD,griffith]
  apply le_iInf
  intro R
  refine ENNReal.ofReal_le_ofReal (upper_on_larger R H ht (starts_open hD _) hD
    (fun _ h => hb h.1) hm hu hs ?_)
  exact fun t hx => .inr (h₁ t hx.1 hx.2)

#print axioms convex_short
#print axioms shortChords.lines
#print axioms short_upper

end NonLocalLib.Kernel.SliceLimit
