module

public import NonLocalLib.Application.H3JointClock
public import NonLocalLib.Application.H3RandomCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H3 · The joint mixture and a functional renewal limit

The conditional mixture is over one vector of clock readings, for
arbitrary measurable vector events. Independent sampling and the
two-exit bound also give local J1 convergence, which is useful for
passing to the completed-graph formulation of (4.4).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Jump

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Application.H3Fifth
open ProbabilityTheory Spatial LimitWalk Stopping
open Skorokhod
open IndependentLimits Clock Payoff
open InverseClock Renewal

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : ℕ → Ω → E} {B : ℝ → E ≃L[ℝ] E}
    {A : W → ℝ → E} {a δ ε η r T : ℝ} {k m n : ℕ} {F : E ≃L[ℝ] E}

variable {N : ℝ → ℕ} {u : ℕ → ℝ} {s t h : ℝ}

variable {K : ℝ → E →L[ℝ] E} [SecondCountableTopology (E →L[ℝ] E)]

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {J : ℕ → G → ℝ} {U : H → ℝ → ℝ} {b : ℕ → ℝ} {q : ℝ → ℝ} {c β : ℝ}

def Mixture (Q : Measure W) (L : Measure H) (A : W → ℝ → E) (U : H → ℝ → ℝ) :=
  ∀ (I : Type) [Fintype I] (z : I → ℝ) (B : Set (I → E)), MeasurableSet B →
    (Q.prod L) {p | (fun i => motion A U p (z i)) ∈ B} =
      ∫⁻ r, Q {w | (fun i => A w (r i)) ∈ B} ∂L.map (clockVector U z)

omit [SecondCountableTopology E] [NormedSpace ℝ E] [SecondCountableTopology (E →L[ℝ] E)] in
theorem mixture (ha : ∀ w, IsCadlag (A w)) (he : ∀ t, Measurable (fun w => A w t))
    (d : Law L U β) : Mixture Q L A U := by
  obtain ⟨V,hp,hu,hv⟩ := Dependence.modification d.valid d.eval
  intro I _ z D hD
  rw [Measure.map_congr (clock_version z hv)]
  refine Eq.trans ?_ (vector_law Q L hp hu (Change.joint ha he) z hD)
  apply measure_congr
  filter_upwards [motion_version (Q := Q) A hv] with a ha'
  simp only [ha']
  rfl

omit [SecondCountableTopology (E →L[ℝ] E)] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure Q] in
theorem motion_regular (ha : ∀ w, IsCadlag (A w)) (d : Law L U β) :
    ∀ᵐ v ∂Q.prod L, IsCadlag (motion A U v) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae d.valid] with v hv
  exact composed (x := A v.1) (N := inverse (U v.2)) (ha v.1) (Path.inverse_monotone hv) (Path.inverse_continuous hv)

theorem random_j1 (p : Attraction P Q Y B K A) (hi : Free Q A)
    (w : Attracted R L J b U) (d : Law L U β) (hf : Free L U)
    (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1)) :
    Weak ClosedJ (P.prod R) (trials B Y q J) atTop (Q.prod L) (motion A U) := by
  intro C hC ε he
  apply eventually_iff_seq_eventually.mpr
  intro u hu
  have ho : Observations (P.prod R) (fun n => trials B Y q J (u n)) atTop
      (Q.prod L) (motion A U) := by
    intro h hh n
    have ht := follow (joint_clock p hi w d hf hk
      (fun i : Fin (n+1) => tick h i.val) (fun _ => tick_nn hh _)) hu
    exact ht
  exact functional (motion_regular p.paths d) ho (random_resolved p hi w d hf hk hu) C hC ε he

#print axioms random_j1
#print axioms mixture

end NonLocalLib.Application.H3.Jump
