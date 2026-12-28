module

public import NonLocalLib.Kernel.ClosedProbability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Coordinate measurability of local J1 events

Every closed set on the half-line can be tested by countably many
closed shadows of samples. No completion or path-space measurability
hypothesis is needed for a coordinate-measurable cadlag process.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

variable {C : Set (ℝ → E)}

def mesh (T : ℝ) (n : ℕ) := T / ((n:ℝ)+1)

theorem finite_mesh (T : ℝ) :
    Tendsto (mesh T) atTop (𝓝 0) ∧ ∀ n, tick (mesh T n) (n+1) = T := by
  constructor
  · unfold mesh
    simpa only [mul_one_div,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  intro n
  unfold tick mesh
  rw [Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]

theorem shadow_test (hc : ClosedJ C) (hx : IsCadlag x) :
    x ∈ C ↔ ∀ m : ℕ, ∃ n : ℕ,
      let T := (m:ℝ)+1
      let h := mesh T n
      h < 1/T ∧ sample h (n+1) x ∈ shadow C (1/T) h (n+1) := by
  constructor
  · intro h m
    let T := (m:ℝ)+1
    have hp : 0 < T := by unfold T; positivity
    obtain ⟨d,hd,hd'⟩ := compact_cells hx (one_div_pos.mpr hp) T
    obtain ⟨n,hn⟩ := ((finite_mesh T).1.eventually
      (gt_mem_nhds (lt_min hd (one_div_pos.mpr hp)))).exists
    have hv : 0 < mesh T n := by unfold mesh; positivity
    have hh := hd' _ ⟨hv,(lt_min_iff.mp hn).1⟩ (n+1) ((finite_mesh T).2 n).le
    exact ⟨n,(lt_min_iff.mp hn).2,subset_closure ⟨x,⟨h,hh⟩,rfl⟩⟩
  intro ht
  by_contra ho
  obtain ⟨L,hL,d,hd,hu⟩ := outside hc hx ho
  obtain ⟨m,hm,hm'⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop L)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd))).exists
  obtain ⟨n,hn,hn'⟩ := ht m
  exact hu _ ⟨by positivity,hm'⟩ _ ⟨by unfold mesh; positivity,hn.trans hm'⟩ (n+1)
    (by rw [(finite_mesh _).2]; linarith) hn'

theorem measurable_closed [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ → E}
    (hp : ∀ ω, IsCadlag (X ω)) (he : ∀ t, Measurable (fun ω => X ω t))
    (hc : ClosedJ C) : MeasurableSet (X ⁻¹' C) := by
  change MeasurableSet {ω | X ω ∈ C}
  simp_rw [fun ω => shadow_test hc (hp ω)]
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro m
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  let T := (m:ℝ)+1
  let h := mesh T n
  have hm : Measurable (sample h (n+1) ∘ X) :=
    Measurable.of_eval (fun i : Fin (n+1+1) => he (tick h i.val))
  by_cases hh : h < 1/T
  · simp only [show mesh ((m:ℝ)+1) n < 1/((m:ℝ)+1) from hh,true_and]
    exact hm (show IsClosed (shadow C (1/T) h (n+1)) from isClosed_closure).measurableSet
  · simp only [show ¬ mesh ((m:ℝ)+1) n < 1/((m:ℝ)+1) from hh,false_and]
    simp

#print axioms measurable_closed

end NonLocalLib.Kernel.Skorokhod
