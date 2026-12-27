module

public import NonLocalLib.Application.E6ChamberIdentify
public import NonLocalLib.Application.E6ChamberExtinction
public import NonLocalLib.Application.E6ChamberDecrease
public import NonLocalLib.Application.E6SmoothingEuler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The four fixed-parameter assertions on the bounded domain
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
variable {b : ℝ} {a : tests Ω}
local notation "𝕌" => (volume : Measure E)
open SignTest

variable {U : chamber (volume : Measure E) Ω hσ}

open E6Mild E6MildTests E5Tests OrderGap
open E6Continue.Clock (mu mu_pos)
variable {X Y : Lp ℝ 1 (volume : Measure E)} {G : Energy (bond E σ)}

open E6StepIteration E6StepRows E6EulerGrid E6EulerContinuity
variable {J : Resolver (volume.restrict Ω)} {K : Resolver (volume : Measure E)}
  {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
  {T : ℝ≥0 → bounded (volume.restrict Ω) → bounded (volume.restrict Ω)}
  {p : ℝ} {t s : ℝ≥0}

variable {R : Flow (bounded (volume.restrict Ω))} {x y : Lp ℝ 1 (volume.restrict Ω)}

open E6SmoothingEuler
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
local notation "Run₀" => Flow (bounded (volume.restrict Ω))

/-- Assertions (i)–(iv) of Theorem 4.2. The mass estimate is explicit,
and the infinity-norm assertion is phrased for arbitrary a.e. caps. -/
structure Estimates (Ω : Set E) (hσ : σ ∈ Ioo (0:ℝ) 2) (m : ℝ)
    (R : Flow (bounded (volume.restrict Ω))) : Prop where
  smooth : ∀ p : ℝ, 1 ≤ p → (1-m)*(finrank ℝ E:ℝ)/σ < p →
    ∃ C > (0:ℝ), ∀ f : Lp ℝ 1 (volume.restrict Ω),
      Integrable (fun y => |f y|^p) (volume.restrict Ω) →
      ∀ s > (0:ℝ≥0),
      (∀ t ≥ s, Cap (volume.restrict Ω) (R.evolve t f)
        (C * normP (volume.restrict Ω) p f ^ deltaP E m σ p * (s:ℝ)^(-gammaP E m σ p))) ∧
      |∫ y, R.evolve s f y ∂(volume.restrict Ω)| ≤ (volume.restrict Ω).real univ *
        (C * normP (volume.restrict Ω) p f ^ deltaP E m σ p * (s:ℝ)^(-gammaP E m σ p))
  extinct : m < 1 → ∀ f, Admissible (volume.restrict Ω) m σ f →
    ∃ T > (0:ℝ≥0), ∀ t ≥ T, R.evolve t f = 0
  order : ∀ s t, s ≤ t → ∀ f g,
    gap (volume.restrict Ω) (R.evolve t f) (R.evolve t g) ≤
      gap (volume.restrict Ω) (R.evolve s f) (R.evolve s g)
  finite : ∀ s t, s ≤ t → ∀ p : ℝ, 1 ≤ p → ∀ f,
    Integrable (fun y => |R.evolve s f y|^p) (volume.restrict Ω) →
    Integrable (fun y => |R.evolve t f y|^p) (volume.restrict Ω) ∧
    normP (volume.restrict Ω) p (R.evolve t f) ≤ normP (volume.restrict Ω) p (R.evolve s f)
  infinity : ∀ s t, s ≤ t → ∀ B, 0 ≤ B → ∀ f,
    Cap (volume.restrict Ω) (R.evolve s f) B → Cap (volume.restrict Ω) (R.evolve t f) B

theorem Dynamics.estimates (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m) :
    Estimates Ω hσ m R := by
  refine ⟨?_, fun h _ f => hr.extinction ho hm h f, ?_,
    fun _ _ h _ hp _ hf => hr.later ho hm h hp hf,
    fun _ _ h _ hB _ hf => hr.cap_later ho hm h hB hf⟩
  · intro p hp hx
    have hβ := exponent_pos E hσ.1 hx
    have hγ : gammaP E m σ p = (decay E m p σ)⁻¹ := by
      unfold gammaP decay ratio
      congr 1
      ring
    have hδ : deltaP E m σ p = p * ratio E σ * (decay E m p σ)⁻¹ := by
      rw [deltaP,hγ,ratio]
      ring
    refine ⟨regularity E m p hσ,regularity_pos (hσ := hσ) hm hβ,?_⟩
    intro f hf s hs
    rw [hγ,hδ]
    exact hr.mass_control ho hm hp hβ hf hs
  intro s t h f g
  simpa only [ContractiveExtension.integral] using R.later h f g

theorem fixed_order (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) :
    ∃ R : Run₀, Dynamics hb hσ m R ∧ Estimates Ω hσ m R ∧
      ∀ (U : ℝ → State₀) (V : ℝ → chamber volume Ω hσ), StrongPath hb m U V →
        ∀ t : ℝ≥0, U t = R.evolve t (U 0) := by
  obtain ⟨R,hR⟩ := dynamics ho hb hσ hm
  exact ⟨R,hR,hR.estimates ho hm, fun _ _ h t => h.evolve ho hm hR t⟩

#print axioms fixed_order

end NonLocalLib.Application.E6Cylinder.Trajectories
