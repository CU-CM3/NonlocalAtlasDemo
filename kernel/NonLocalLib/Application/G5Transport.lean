module

public import NonLocalLib.Application.G5SamplingLimit
public import NonLocalLib.Application.G6TransportTopology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, the coupling distance and its first-order cost

Work with all couplings of the two probability laws. The graph of a prescribed map gives a useful upper bound.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical
open NonLocalLib.Kernel.CellAverage
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ ν : Measure E}
    {u v : E → ℝ} {T : E → E} {C : Set E}

def location (p : Joining μ ν) := ∫ z, dist z.1 z.2 ∂p.law

def cost (p : Joining μ ν) (u v : E → ℝ) :=
  location p + error p.law 1 (u ∘ Prod.fst) (v ∘ Prod.snd)

/-- Coupling distance in G5, p. 3, at p = 1. -/
def tlOne (μ ν : Measure E) (u v : E → ℝ) :=
  ⨅ p : Joining μ ν, cost p u v

omit [BorelSpace E] [SecondCountableTopology E] in
theorem nonnegative (p : Joining μ ν) (u v : E → ℝ) : 0 ≤ cost p u v :=
  add_nonneg (integral_nonneg (fun _ => dist_nonneg)) error_pos

omit [BorelSpace E] [SecondCountableTopology E] in
theorem plan_floor (μ ν : Measure E) (u v : E → ℝ) :
    BddBelow (Set.range fun p : Joining μ ν => cost p u v) :=
  ⟨0,forall_mem_range.mpr fun p => nonnegative p u v⟩

theorem plan_cost [IsProbabilityMeasure μ] (h : MeasurePreserving T μ ν) (hu : MemLp u (↑(1:ℕ)) μ)
    (hv : MemLp v (↑(1:ℕ)) ν) :
    cost (graphPlan h) u v =
      (∫ x, dist x (T x) ∂μ) + error μ 1 (v ∘ T) u := by
  let p := graphPlan h
  have m : Measurable (fun x => (x,T x)) := measurable_id.prodMk h.measurable
  have := p.prob
  have h1 := (hu.comp_measurePreserving p.first).sub (hv.comp_measurePreserving p.second)
  have h2 := h1.integrable_norm_pow'.aestronglyMeasurable
  have ea : location p = ∫ x, dist x (T x) ∂μ :=
    integral_map m.aemeasurable (measurable_fst.dist measurable_snd).aestronglyMeasurable
  unfold cost
  rw [ea,NonLocalLib.Kernel.CellAverage.reverse (u:=v ∘ T)]
  exact congrArg (_ + ·) (integral_map m.aemeasurable h2)

theorem tl_le (h : MeasurePreserving T μ ν) (hu : MemLp u (↑(1:ℕ)) μ)
    (hv : MemLp v (↑(1:ℕ)) ν) {δ : ℝ} (hb : ∀ᵐ x ∂μ, dist x (T x) ≤ δ)
    [IsProbabilityMeasure μ] :
    0 ≤ tlOne μ ν u v ∧ tlOne μ ν u v ≤ δ + error μ 1 (v ∘ T) u := by
  have : Nonempty (Joining μ ν) := ⟨graphPlan h⟩
  refine ⟨le_ciInf fun p => nonnegative p u v, (ciInf_le (plan_floor μ ν u v)
    (graphPlan h)).trans ?_⟩
  rw [plan_cost h hu hv]
  refine add_le_add ?_ le_rfl
  have hM : Measurable (fun x => dist x (T x)) := measurable_id.dist h.measurable
  have hi := Integrable.of_bound hM.aestronglyMeasurable δ
    (hb.mono fun _ hz => by simpa [Real.norm_of_nonneg dist_nonneg] using hz)
  simpa using integral_mono_ae hi (integrable_const δ) hb

section Sequences
variable {v : ℕ → E → ℝ} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ν n)] {ε : ℕ → ℝ}
    {F : ℕ → (E → ℝ) → ℝ}

theorem tl_of_pull (S : Sampling μ ν ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hu : MemLp u (↑(1:ℕ)) μ)
    (he : Tendsto (fun n => error μ 1 (v n ∘ S.move (φ n)) u) atTop (𝓝 0)) :
    Tendsto (fun n => tlOne μ (ν (φ n)) u (v n)) atTop (𝓝 0) := by
  have ho : Tendsto S.offset atTop (𝓝 0) := by
    have h := S.rate.mul S.small
    rw [mul_zero] at h
    exact h.congr fun n => div_mul_cancel₀ _ (S.pos n).ne'
  have hh := (ho.comp hφ.tendsto_atTop).add he
  rw [zero_add] at hh
  have hx (n : ℕ) := tl_le (S.push (φ n)) hu
    (by simpa using (S.finite_mem (φ n) (v n)).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2) : MemLp (v n) (↑(1:ℕ)) (ν (φ n))) (S.bound (φ n))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun n => (hx n).1) (fun n => (hx n).2)

/-- Precompactness for arbitrary norm- and energy-bounded subsequences. -/
def TLcompactOne (μ : Measure E) (ν : ℕ → Measure E) (F : ℕ → (E → ℝ) → ℝ) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (v : ℕ → E → ℝ) (M : ℝ),
    (∀ᶠ n in atTop, (∫ x, ‖v n x‖ ∂ν (ψ n)) ≤ M ∧ F (ψ n) (v n) ≤ M) →
    ∃ (φ : ℕ → ℕ) (u : E → ℝ), StrictMono φ ∧ MemLp u 1 μ ∧
      Tendsto (fun n => tlOne μ (ν (ψ (φ n))) u (v (φ n))) atTop (𝓝 0)

theorem to_compact {S : Sampling μ ν ε} (H : SampleCompact 1 S F) : TLcompactOne μ ν F := by
  intro ψ hψ v M hM
  obtain ⟨φ,u,hφ,hu,he⟩ := H ψ hψ v (fun n => by simpa using (S.finite_mem (ψ n) (v n)).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)) M (by simpa using hM)
  exact ⟨φ,u,hφ,by simpa using hu,tl_of_pull S (hψ.comp hφ) hu (v:=v ∘ φ) he⟩
end Sequences

#print axioms nonnegative
#print axioms plan_floor
#print axioms plan_cost
#print axioms tl_le
#print axioms tl_of_pull
#print axioms to_compact

end NonLocalLib.Application.G5.Variation
