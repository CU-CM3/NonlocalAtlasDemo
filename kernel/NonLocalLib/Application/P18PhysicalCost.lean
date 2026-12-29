module
public import NonLocalLib.Kernel.PlanarJumpCurves
public import NonLocalLib.Application.P18MeanGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The actual finite real energy in (2.8) and (3.2)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

variable {p : Body 2} {r t : ℝ} {φ : Body 2 → ℝ}

def LEFM (s : Variation D J u) (a β : ℝ) (W : ℝ → ℝ) :=
  (Real.pi * a * radialMass 2 W) * (∫ x in D, ‖s.grad x‖^2) +
    (2 * Real.pi * β * radialMass 2 W) * (surface 1 (Body 2)).real J

theorem real_cost (s : Variation D J u)
    (ha : 0 < a) (hβ : 0 < β) (hm : 0 < radialMass 2 W)
    (h : fractureCost s a β W < ∞) :
    MemLp s.grad 2 (volume.restrict D) ∧ surface 1 (Body 2) J < ∞ ∧
      (fractureCost s a β W).toReal = LEFM s a β W := by
  obtain ⟨hg,hj⟩ := (cost_finite_iff s ha hβ hm).mp h
  have hi : Integrable (fun x => ‖s.grad x‖ ^ 2) (volume.restrict D) :=
    ⟨(s.density.aemeasurable.norm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr hg⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm s.density.aestronglyMeasurable).mpr hi,hj,?_⟩
  have hf := ENNReal.add_lt_top.mp (show _ + _ < ∞ from h)
  rw [LEFM,fractureCost,ENNReal.toReal_add hf.1.ne hf.2.ne,
    ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hi.aestronglyMeasurable]
  rfl

def atTime (D : Set (Body 2)) (u : Body 2 → ℝ) (a β : ℝ) (W : ℝ → ℝ) (C : ℝ) : Prop :=
  arcCover (genuineJump D u) ∧
    ∃ s : Variation D (genuineJump D u) u, Faithful s ∧ meanGradient D u s.grad ∧
      MemLp s.grad 2 (volume.restrict D) ∧ surface 1 (Body 2) (genuineJump D u) < ∞ ∧
      LEFM s a β W ≤ C

theorem physical_bound (s : Variation D (genuineJump D u) u) (hs : Faithful s)
    (hb : Bornology.IsBounded D)
    (ha : 0 < a) (hβ : 0 < β) (hm : 0 < radialMass 2 W)
    (hR : 0 ≤ K) (hf : fractureCost s a β W ≤ ENNReal.ofReal (Real.pi/2) * ENNReal.ofReal K) :
    atTime D u a β W (Real.pi/2 * K) := by
  have hfin : ENNReal.ofReal (Real.pi/2) * ENNReal.ofReal K < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  obtain ⟨h1,h2,h3⟩ := real_cost s ha hβ hm (hf.trans_lt hfin)
  have hc := ENNReal.toReal_mono hfin.ne hf
  rw [h3,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hR] at hc
  exact ⟨jump_arc_cover (by simp [Body]) s.domain hb s.integrable,s,hs,mean_gradient s hb,h1,h2,hc⟩

#print axioms real_cost
#print axioms physical_bound

end NonLocalLib.Application.P18.ScalarSections
