module

public import NonLocalLib.Kernel.WaveEstimate
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# P9 · Linear peridynamic dynamics in L∞ and L²

Emmrich and Weckner, Commun. Math. Sci. 5 (2007), pp. 855–858.
We take the bounded spatial generator as input. The response to an
integrable load is constructed via its primitive in time.
-/

@[expose] public section

open NonLocalLib.Kernel.SecondOrder MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NonLocalLib.Application.P9

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Field {d : ℕ} (p : ℝ≥0∞) (Ω : Set (V d)) := Lp (V d) p (volume.restrict Ω)

def factor (L T : ℝ) : ℝ := 2 * Real.exp (max 1 L * T) * (1 + T) + 1

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The solution is unique on [0,T]. For continuous loading, the
right-hand side of the velocity equation is continuous on that interval. -/
def WellPosed (A : E →L[ℝ] E) (x y : E) (b : ℝ → E) (L T : ℝ) : Prop :=
  ∃ u v : ℝ → E, Mild A b x y T u v ∧ ContinuousOn v (Icc 0 T) ∧
    (∀ z w, Mild A b x y T z w → EqOn z u (Icc 0 T) ∧ EqOn w v (Icc 0 T)) ∧
    (ContinuousOn b (Icc 0 T) → System A 0 b x y T u v ∧
      ContinuousOn (fun t => A (u t) + b t) (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, ‖u t‖ + ‖v t‖ ≤ factor L T * (‖x‖ + ‖y‖ + loadSize b T)

theorem wellPosed [CompleteSpace E] {A : E →L[ℝ] E} {L T : ℝ} {b : ℝ → E}
    (hA : ‖A‖ ≤ L) (x y : E) (hT : 0 ≤ T) (hb : IntervalIntegrable b volume 0 T) :
    WellPosed A x y b L T := by
  obtain ⟨u,v,h,hc,huniq,hreg,_⟩ := solve_mild A x y hT hb
  refine ⟨u, v, h, hc, huniq, fun hb' => ⟨hreg hb',
    (A.continuous.comp_continuousOn h.continuous_position).add hb'⟩, ?_⟩
  intro t ht
  have hB := (norm_nonneg _).trans (primitive_bound hb ht)
  have hsum := add_nonneg (norm_nonneg x) (norm_nonneg y)
  have hm : max ‖x‖ ‖y‖ ≤ ‖x‖ + ‖y‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h₁ : max ‖x‖ ‖y‖ + T * loadSize b T ≤ (1 + T) * (‖x‖ + ‖y‖ + loadSize b T) := by
    linarith [mul_nonneg hT hsum]
  refine (h.bound hT hb hA ht).trans ?_
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ 2 * Real.exp (max 1 L * T))
  unfold factor
  linarith

end Abstract

variable {d : ℕ} {Ω : Set (V d)} {T ℓ σ : ℝ}

-- claim: P9-t2-2@1
/-- Theorem 2.2, p. 855. Given a bounded vector L∞ generator satisfying
(2.11), construct the unique solution for a time-integrable load in the
integrated acceleration formulation. Prove continuous velocity, the
classical upgrade and an estimate in the data norms. The constant is
exponential and differs from (2.13). Verifying the generator bound and
the cosine-series representation is separate. -/
theorem boundedData (A : Field ∞ Ω →L[ℝ] Field ∞ Ω) (x y : Field ∞ Ω)
    (b : ℝ → Field ∞ Ω) (hA : ‖A‖ ≤ 2 * ℓ * σ) (hT : 0 ≤ T)
    (hb : IntervalIntegrable b volume 0 T) :
    WellPosed A x y b (2 * ℓ * σ) T :=
  wellPosed hA x y hT hb

#print axioms boundedData

-- claim: P9-t2-4@1
/-- Theorem 2.4, p. 856. In vector L², (2.16) suffices for existence,
uniqueness, continuous velocity and a quantitative data bound for
integrable loads. Continuous loads give a continuous acceleration.
Uses integrated acceleration and an exponential constant. The proof
does not identify the spatial generator, derive (2.16), or establish
the particular constant in (2.13). -/
theorem squareData (A : Field 2 Ω →L[ℝ] Field 2 Ω) (x y : Field 2 Ω)
    (b : ℝ → Field 2 Ω) (hA : ‖A‖ ≤ 2 * ℓ * σ) (hT : 0 ≤ T)
    (hb : IntervalIntegrable b volume 0 T) :
    WellPosed A x y b (2 * ℓ * σ) T :=
  wellPosed hA x y hT hb

#print axioms squareData

-- claim: P9-t2-6@1
/-- Theorem 2.6, (2.18), pp. 857–858. The displacement and velocity
bound uses the time integral of the squared load and an initial energy bound
X. It is independent of the operator norm and hence of the horizon for
a uniform X. Assumes symmetry, dissipation and the initial comparison.
The spatial argument controlling X by the H¹ norm from (2.10) is open. -/
theorem uniformStability {A : Field 2 Ω →L[ℝ] Field 2 Ω} {x y : Field 2 Ω}
    {b u v : ℝ → Field 2 Ω} {X : ℝ} (h : System A 0 b x y T u v)
    (hsym : ∀ z w, ⟪A z,w⟫ = ⟪z,A w⟫) (hdiss : ∀ z, ⟪A z,z⟫ ≤ 0)
    (hb : ContinuousOn b (Icc 0 T)) (hX : 0 ≤ X) (hx : ‖x‖ ^ 2 - ⟪A x,x⟫ ≤ X ^ 2) :
    ∀ t ∈ Icc 0 T, ‖u t‖ + ‖v t‖ ≤ 2 * Real.exp T * (X + ‖y‖ + √(squaredLoad b T)) :=
  fun _ ht => h.wave_bound hsym hdiss hb hX hx ht

#print axioms uniformStability

end NonLocalLib.Application.P9
