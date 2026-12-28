module

public import NonLocalLib.Kernel.SliceReversal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Moving an L² sequence from the original body to any observation region -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ} {e : ι → Body d} {r : ι → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {K C : ℝ}

variable {U O : Set (Body d)} {J : ℝ → ℝ} {ε M : ℝ} {q : Body d} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

omit [MeasurableSpace V] in
theorem zero_norm_le {w : Body d → V} (hU : MeasurableSet U)
    (hw : ∀ x ∉ U, w x = 0) (O : Set (Body d)) :
    eLpNorm w 2 (volume.restrict O) ≤ eLpNorm w 2 (volume.restrict U) := by
  have he : U.indicator w = w := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx,hw]
  refine (eLpNorm_mono_measure w Measure.restrict_le_self).trans_eq ?_
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet,he]

omit [MeasurableSpace V] in
theorem zero_bound (hU : MeasurableSet U) (hw : ∀ x ∉ U, w x = 0)
    (hM : 0 ≤ M) (hm : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M) (O : Set (Body d)) :
    ∀ᵐ x ∂volume.restrict O, ‖w x‖ ≤ M := by
  apply ae_restrict_of_ae
  filter_upwards [(ae_restrict_iff' hU).mp hm] with x hx
  by_cases h : x ∈ U
  · exact hx h
  simpa [hw x h] using hM

omit [MeasurableSpace V] in
theorem zero_limit_on {z : ℕ → Body d → V} (hU : MeasurableSet U)
    (hw : ∀ x ∉ U, w x = 0) (hz : ∀ n, ∀ x ∉ U, z n x = 0)
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (O : Set (Body d)) :
    Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict O)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun _ => bot_le) (fun n => zero_norm_le hU (fun x hx => by simp [hz n x hx,hw x hx]) O)

theorem twice_lower {A B : ℕ → ℝ≥0∞} (he : ∀ n, A n ≤ 2*B n) :
    liminf A atTop ≤ 2*liminf B atTop := by
  obtain ⟨p,hp,ht⟩ := exists_seq_tendsto_liminf (f := atTop) (u := B)
  have hm := hp.add hp
  rw [← two_mul] at hm
  have hh : liminf A atTop ≤ liminf (A ∘ p) atTop := ht.liminf_le_liminf_comp
  have hi : ∀ᶠ n in atTop, (A ∘ p) n ≤ (B ∘ p) n + (B ∘ p) n :=
    .of_forall fun n => by simpa [two_mul,Function.comp_def] using he (p n)
  exact hh.trans ((liminf_le_liminf hi).trans_eq hm.liminf_eq)

#print axioms zero_norm_le
#print axioms zero_bound
#print axioms zero_limit_on
#print axioms twice_lower
end NonLocalLib.Kernel.SliceLimit
