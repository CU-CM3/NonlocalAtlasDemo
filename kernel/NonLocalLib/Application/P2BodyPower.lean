module

public import NonLocalLib.Application.P2BodyHorizon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · Kinematics in the space of body states

For a fixed material point x we may use the whole body as the domain
of a state and extend the force by zero. This allows boundary horizons
and inhomogeneous elastic laws.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Body
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel Function
open NonLocalLib.Kernel.Interaction Metric
open scoped RealInnerProductSpace

variable {B : Set Vec3} {δ : ℝ} {μ : Measure Vec3} {F : Vec3 → Vec3 → Vec3}
    {Y a b v : Vec3 → Vec3} {ρ : Vec3 → ℝ}

variable [IsFiniteMeasure μ]

abbrev Field (μ : Measure Vec3) := Lp Vec3 2 μ

def replicated (μ : Measure Vec3) [IsFiniteMeasure μ] (u : Vec3) : Field μ :=
  (memLp_const u).toLp _

theorem replicated_ae (μ : Measure Vec3) [IsFiniteMeasure μ] (u : Vec3) :
    ⇑(replicated μ u) =ᵐ[μ] fun _ => u := (memLp_const u).coeFn_toLp

def constantField (μ : Measure Vec3) [IsFiniteMeasure μ] : Vec3 →L[ℝ] Field μ :=
  LinearMap.toContinuousLinearMap {
    toFun := replicated μ
    map_add' := by
      intro i j
      apply Lp.ext
      filter_upwards [replicated_ae μ (i+j),replicated_ae μ i,replicated_ae μ j,
        Lp.coeFn_add (replicated μ i) (replicated μ j)] with x h hi hj ha
      rw [h,ha,Pi.add_apply,hi,hj]
    map_smul' := by
      intro c i
      apply Lp.ext
      filter_upwards [replicated_ae μ (c • i),replicated_ae μ i,
        Lp.coeFn_smul c (replicated μ i)] with x h hi ha
      simp only [RingHom.id_apply]
      rw [h,ha,Pi.smul_apply,hi]
  }

def bond (U : Field μ) (u : Vec3) := U - constantField μ u

theorem bond_ae (U : Field μ) (u : Vec3) :
    ⇑(bond U u) =ᵐ[μ] fun y => U y - u := by
  filter_upwards [Lp.coeFn_sub U (constantField μ u),replicated_ae μ u] with y he hu
  rw [bond,he,Pi.sub_apply,show constantField μ u y = u from hu]

theorem bond_deriv {U : ℝ → Field μ} {V : Field μ} {u : ℝ → Vec3} {v : Vec3} {s : ℝ}
    (hU : HasDerivAt U V s) (hu : HasDerivAt u v s) :
    HasDerivAt (fun r => bond (U r) (u r)) (bond V v) s :=
  hU.sub ((constantField μ).hasFDerivAt.comp_hasDerivAt s hu)

theorem power_density {U : ℝ → Field μ} {V T : Field μ} {s : ℝ} {u v : ℝ → Vec3}
    {a : Vec3} {ρ : ℝ} {W : Field μ → ℝ}
    (hU : HasDerivAt U V s) (hu : HasDerivAt u (v s) s) (hv : HasDerivAt v a s)
    (elastic : HasFDerivAt W (innerSL ℝ T) (bond (U s) (u s))) :
    HasDerivAt (fun r => ρ * ‖v r‖ ^ 2 / 2 + W (bond (U r) (u r)))
      (⟪v s,ρ • a⟫ + ⟪T,bond V (v s)⟫) s := by
  have hk := (hv.norm_sq.const_mul ρ).div_const 2
  have hW := elastic.comp_hasDerivAt s (bond_deriv hU hu)
  rw [innerSL_apply_apply] at hW
  rw [real_inner_smul_right]
  convert hk.add hW using 1
  · rfl
  · ring

#print axioms power_density

end NonLocalLib.Application.P2.Body
