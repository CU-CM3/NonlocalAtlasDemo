module

public import NonLocalLib.Application.F5SlabSecant
public import NonLocalLib.Application.F5SlabBlend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, the comparison limit at the selected level
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def balanced (b : OrthonormalBasis (Fin n) ℝ X) (V W : X → X) (f : X → ℝ)
    (a t d : ℝ) (z : X) :=
  mixed b V W (slice f a t d) z - secant (f z) t ((1+2*a)*d) * div b W z

theorem secant_int (hf : Continuous f) (hh : ∀ z, f z ∈ Icc (0:ℝ) 1) (hg : Integrable g)
    (E : Set X) (t d : ℝ) :
    IntegrableOn (fun z => secant (f z) t d * g z) E ∧
    (∫ z in E, secant (f z) t d * g z) = (remnant f g E t - remnant f g E (t+d))/d := by
  have h := remnant_int hf hh hg E t
  have h' := remnant_int hf hh hg E (t+d)
  have he : (fun z => secant (f z) t d * g z) =
      fun z => (max (f z-t) 0*g z - max (f z-(t+d)) 0*g z)/d := by
    ext z
    unfold secant
    ring
  rw [he]
  refine ⟨(h.sub h').div_const _,?_⟩
  rw [integral_div,integral_sub h h']
  rfl

theorem balance_limit (b : OrthonormalBasis (Fin n) ℝ X) (E : Set X)
    (hw : Field Ω W) (hv : Field Ω V) (hf : ContDiff ℝ 1 f)
    (hh : ∀ z, f z ∈ Icc (0:ℝ) 1) (ha : 0 < a) (t : ℝ) :
    Tendsto (fun d => ∫ z in E, balanced b V W f a t d z) (𝓝[>] 0)
      (𝓝 (flux b (E ∩ {z | f z ≤ t}) V)) := by
  have hi := int_div b hw.smooth hw.compact
  have hj := int_div b hv.smooth hv.compact
  have he : flux b (E ∩ {z | f z ≤ t}) V =
      ∫ z in E, {z | f z ≤ t}.indicator (div b V) z := by
    have hme : MeasurableSet {z | f z ≤ t} := (isClosed_le hf.continuous continuous_const).measurableSet
    rw [flux,integral_indicator hme,Measure.restrict_restrict hme,inter_comm]
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖div b W z‖ + ‖div b V z‖ + ‖div b W z‖) ?_ ?_
    (((hi.norm.add hj.norm).add hi.norm).integrableOn) ?_
  · exact Eventually.of_forall fun d =>
      (((mixed_int b hw hv (slice_smooth hf a t d).continuous
        (fun _ => slow_bounds ha _)).integrableOn).sub
        (secant_int hf.continuous hh hi E t _).1).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have hp : 0 < d := hd
    refine ae_of_all _ fun z => (norm_sub_le _ _).trans
      (add_le_add (mixed_abs b (slow_bounds ha _)) ?_)
    have hs := secant_bounds (mul_pos (show 0 < 1+2*a by positivity) hp) t (f z)
    rw [norm_mul,Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
  filter_upwards [indicator_limit ha t (f z)] with d hd
  simp only [balanced,mixed,slice,hd.1,hd.2]
  by_cases h : f z ≤ t <;> simp [h]

#print axioms balance_limit

end NonLocalLib.Application.F5.ClassicalArea
