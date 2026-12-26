module

public import NonLocalLib.Application.E6JetsWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A common weighted L² envelope on a compact patch
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E × ℝ → ℝ} {r R σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}

def plateau (X : Type*) [NormedAddCommGroup X] (hR : 0 < R) : ContDiffBump (0:X) :=
  ⟨R,R+1,hR,lt_add_one R⟩

omit [Nontrivial E] in
theorem envelope (hσ : σ ∈ Ioo (0:ℝ) 2) (hR : 0 < R) :
    ∃ D : E × ℝ → ℝ, MemLp D 2 (cylinder E) ∧
      ∀ z ∈ Metric.closedBall 0 R, D z = Column.weight σ z.2 := by
  let b := plateau E hR
  let c := plateau ℝ hR
  refine ⟨factor (Layer.weightedPart σ c) b,
    factor_mem (Layer.weighted_mem hσ c.continuous c.hasCompactSupport)
      (b.continuous.memLp_of_hasCompactSupport b.hasCompactSupport),?_⟩
  intro z hz
  have he : max (dist z.1 0) (dist z.2 0) ≤ R := hz
  have hb : b z.1 = 1 := b.one_of_mem_closedBall (max_le_iff.mp he).1
  have hc : c z.2 = 1 := c.one_of_mem_closedBall (max_le_iff.mp he).2
  rw [factor,Layer.weightedPart,hb,hc,mul_one,one_mul]

omit [Nontrivial E] in
theorem scalar_limit {A : ℕ → Scalar E} {D B : E × ℝ → ℝ} {e : ℕ → ℝ}
    (hd : MemLp D 2 (cylinder E)) (hb : AEStronglyMeasurable B (cylinder E))
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, ∀ᵐ z ∂cylinder E, ‖A n z - B z‖ ≤ e n * ‖D z‖) :
    ∃ V : Scalar E, ⇑V =ᵐ[cylinder E] B ∧ Tendsto A atTop (𝓝 V) := by
  have hB : MemLp B 2 (cylinder E) := by
    have ha := (Lp.memLp (A 0)).norm.add (hd.norm.const_smul (e 0))
    apply ha.of_le hb
    filter_upwards [h 0] with z hz
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine le_trans ?_ (le_abs_self _)
    have hh := norm_sub_le (A 0 z) (A 0 z-B z)
    rw [sub_sub_cancel] at hh
    exact hh.trans (add_le_add le_rfl hz)
  refine ⟨hB.toLp B,hB.coeFn_toLp,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := he.mul_const ‖hd.toLp D‖
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (A n) (hB.toLp B),hB.coeFn_toLp,hd.coeFn_toLp,h n]
    with z ha hb hd hz
  rw [ha,Pi.sub_apply,hb,hd]
  exact hz

#print axioms scalar_limit

end Jets

end NonLocalLib.Application.E6Continue
