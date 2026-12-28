module

public import NonLocalLib.Application.P2OrdinaryFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · Scalar and vector states with the inner product (11)
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Ordinary
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Square-integrable states. A null set of reference bonds has no
effect on (11). The domain may be a restricted horizon. -/
abbrev V (μ : Measure X) := Lp Vec3 2 μ
abbrev S (μ : Measure X) := Lp ℝ 2 μ

def lengths (Y : V μ) : S μ := (Lp.memLp Y).norm.toLp _

theorem lengths_ae (Y : V μ) : lengths Y =ᵐ[μ] fun x => ‖Y x‖ :=
  (Lp.memLp Y).norm.coeFn_toLp

def free (Y : V μ) := ∀ᵐ x ∂μ, Y x ≠ 0

structure Direction (μ : Measure X) where
  field : X → Vec3
  meas : AEStronglyMeasurable field μ
  unit : ∀ᵐ x ∂μ, ‖field x‖ = 1

namespace Direction

def pole (μ : Measure X) : Direction μ :=
  ⟨fun _ => axis 0,aestronglyMeasurable_const,Eventually.of_forall fun _ => axis_unit _⟩

def transverse (Y : V μ) : Direction μ :=
  ⟨fun x => side (Y x), (side_meas.comp (Lp.stronglyMeasurable Y).measurable).aestronglyMeasurable,
    Eventually.of_forall fun _ => side_unit _⟩

def dir (Y : V μ) (h : free Y) : Direction μ where
  field x := ‖Y x‖⁻¹ • Y x
  meas := by
    have hy := (Lp.stronglyMeasurable Y).measurable
    exact (hy.norm.inv.smul hy).aestronglyMeasurable
  unit := by
    filter_upwards [h] with x hx
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

variable (d : Direction μ)

theorem mem (y : S μ) : MemLp (fun x => y x • d.field x) 2 μ := by
  refine (Lp.memLp y).of_le ((Lp.memLp y).aestronglyMeasurable.smul d.meas) ?_
  filter_upwards [d.unit] with x hx
  rw [norm_smul,hx,mul_one]

def vector (y : S μ) : V μ := (d.mem y).toLp _

theorem vector_ae (y : S μ) : d.vector y =ᵐ[μ] fun x => y x • d.field x :=
  (d.mem y).coeFn_toLp

def embed : S μ →L[ℝ] V μ := LinearMap.mkContinuous
  (show S μ →ₗ[ℝ] V μ from {
    toFun := d.vector
    map_add' := by
      intro y z
      apply Lp.ext
      filter_upwards [d.vector_ae (y+z),d.vector_ae y,d.vector_ae z,Lp.coeFn_add y z,
        Lp.coeFn_add (d.vector y) (d.vector z)] with x hv hy hz ha hb
      rw [hv,hb, Pi.add_apply,hy,hz,ha,Pi.add_apply]
      exact add_smul _ _ _
    map_smul' := by
      intro c y
      apply Lp.ext
      filter_upwards [d.vector_ae (c • y),d.vector_ae y,Lp.coeFn_smul c y,
        Lp.coeFn_smul c (d.vector y)] with x hv hy ha hb
      simp only [RingHom.id_apply]
      rw [hv,hb,Pi.smul_apply,hy,ha,Pi.smul_apply,smul_eq_mul]
      exact mul_smul _ _ _
  }) 1 (by
    intro y
    change ‖d.vector y‖ ≤ _
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [d.vector_ae y,d.unit] with x hy hx
    change ‖d.vector y x‖ ≤ _
    rw [hy,norm_smul,hx,mul_one,one_mul])

theorem embed_ae (y : S μ) : d.embed y =ᵐ[μ] fun x => y x • d.field x :=
  d.vector_ae y

theorem reconstruct (Y : V μ) (h : free Y) : (dir Y h).embed (lengths Y) = Y := by
  apply Lp.ext
  filter_upwards [(dir Y h).embed_ae (lengths Y),lengths_ae Y,h] with x he hl hx
  rw [he,hl]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

end Direction

#print axioms Direction.reconstruct

end NonLocalLib.Application.P2.Ordinary
