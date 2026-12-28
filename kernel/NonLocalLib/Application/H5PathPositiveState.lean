module

public import NonLocalLib.Application.H5PathHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The nonnegative residual state

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1708–1709.
DOI 10.1214/13-AOP905.
The second coordinate can be restricted to the nonnegative half-line without changing the observation on any regular path.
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

def stateOf (u : X × ℝ) := (u.1,u.2.toNNReal)
def leading (t : ℝ) (p : Path X) := stateOf (pair false t p)

omit [ProperSpace X] [BorelSpace X] [NormedAddCommGroup X] [MeasurableSpace X] in
theorem stateOf_snd (z : X × ℝ) (h : 0 ≤ z.2) : ((stateOf z).2 : ℝ) = z.2 :=
  Real.coe_toNNReal _ h

omit [ProperSpace X] [BorelSpace X] [NormedAddCommGroup X] in
theorem stateOf_meas : Measurable (stateOf (X:=X)) :=
  measurable_fst.prodMk measurable_snd.real_toNNReal

omit [ProperSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem stateOf_cont : Continuous (stateOf (X:=X)) :=
  continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)

omit [ProperSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem Regular.leading_snd (hp : Regular p) (t : ℝ) :
    ((leading t p).2 : ℝ) = (pair false t p).2 :=
  stateOf_snd _ (hp.residual_nonneg t)

def WithLimits (p : Path X) : Prop :=
  (∀ t, Tendsto (fun u => leading u p) (𝓝[>] t) (𝓝 (leading t p))) ∧
  ∀ t, ∃ y, Tendsto (fun u => leading u p) (𝓝[<] t) (𝓝 y)

omit [ProperSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem Regular.withLimits (hp : Regular p) : WithLimits p := by
  obtain ⟨_,hr,hl⟩ := hp.leading_paths
  refine ⟨fun t => (stateOf_cont.tendsto _).comp (hr t),?_⟩
  intro t
  obtain ⟨y,hy⟩ := hl t
  exact ⟨_,(stateOf_cont.tendsto y).comp hy⟩

theorem FellerData.state_meas (h : FellerData A L J) (z : X × ℝ) (t : ℝ) :
    Measurable[history h z t] (leading t) :=
  fun _ hd => h.leading_adapted z t (stateOf_meas hd)

#print axioms FellerData.state_meas

end NonLocalLib.Application.H5Path
