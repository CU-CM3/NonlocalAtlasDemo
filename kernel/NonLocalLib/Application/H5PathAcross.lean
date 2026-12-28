module

public import NonLocalLib.Application.H5PathAscending
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Passage back across the limiting instant

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
First let the observation times increase with a fixed positive
delay. Removing the delay then gives the value on the right at
the limit, irrespective of any jump there.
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


variable {U V : Path X → ℝ≥0} {b : ℝ≥0}

variable {W : ℕ → Path X → ℝ≥0}

theorem delta_zero : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.with_delay (hp : Regular p) (hw : Ascends W V p) :
    Tendsto (fun n => arriving W (delta n) p) atTop (𝓝 (p (V p))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hn := hp.right (V p) (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨R,hR,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  obtain ⟨S,hSR,hS,hv⟩ := mem_nhds_iff.mp hR
  have hd : Tendsto (fun n => V p + delta n) atTop (𝓝 (V p)) := by
    simpa only [add_zero] using delta_zero.const_add (V p)
  filter_upwards [hd.eventually (hS.mem_nhds hv)] with n hn'
  have ht := hw.2.add_const (delta n)
  have h₁ := ht.eventually (hS.mem_nhds hn')
  have h₂ := ht.eventually (Ioi_mem_nhds (lt_add_of_pos_right _ (delta_pos n)))
  refine lt_of_le_of_lt (le_of_tendsto
    ((hp.ascend hw (delta n)).dist (tendsto_const_nhds (x:=p (V p)))) ?_) (half_lt_self hε)
  filter_upwards [h₁,h₂] with k hk hk'
  simp only [look,hp.after]
  exact (Metric.mem_ball.mp (hsub ⟨hSR hk,hk'⟩)).le

#print axioms Regular.with_delay

end NonLocalLib.Application.H5Path
