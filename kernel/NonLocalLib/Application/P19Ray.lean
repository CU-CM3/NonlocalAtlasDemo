module
public import NonLocalLib.Application.P19SliceGradient
public import NonLocalLib.Kernel.ScaleSpecial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · An arbitrary nonzero direction in the coordinates (6.114)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {k : ℕ} {D B J : Set E} {b : E → E}

variable {r : ℝ} {u : E → E}

def ray (ξ : E) (z : Screen e) (t : ℝ) := z.val + t • ξ
def rayDomain (D : Set E) (ξ : E) (z : Screen e) := ray ξ z ⁻¹' D
def rayValue (u : E → E) (ξ : E) (z : Screen e) := fun t => ⟪u (ray ξ z t),ξ⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ray_point (e : E) (r : ℝ) (z : Screen e) (t : ℝ) :
    ray (r • e) z t = point e z (r*t) := by
  rw [ray,point,smul_smul,mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ray_preimage (D : Set E) (e : E) (r : ℝ) (z : Screen e) :
    rayDomain D (r • e) z = stretchSet r (chord D e z) := by
  ext t
  simp only [rayDomain,stretchSet,chord,mem_preimage,ray_point]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ray_value (u : E → E) (e : E) (r : ℝ) (z : Screen e) :
    rayValue u (r • e) z = rescale r (fun t => ⟪u (point e z t),e⟫) := by
  funext t
  rw [rayValue,rescale,ray_point,real_inner_smul_right]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ray_visible (J : Set E) (b : E → E) (e : E) (hr : 0 < r) :
    visible J b (r • e) = visible J b e := by
  ext x
  simp [visible,real_inner_smul_right,hr.ne']

theorem ray_density (h : Deformation k D u) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (hr : 0 < r) :
    ∀ᵐ z : Screen e ∂volume, ∀ᵐ t ∂volume.restrict (rayDomain D (r • e) z),
      NonLocalLib.Kernel.SliceLimit.EssentialDerivAt (rayValue u (r • e) z)
        ⟪h.strain (ray (r • e) z t) (r • e),r • e⟫ t := by
  filter_upwards [slice_derivative h hd he] with z hz
  have ho : IsOpen (chord D e z) := h.domain.preimage (isometry_point he z).continuous
  rw [ae_restrict_iff' ho.measurableSet] at hz
  rw [ray_preimage,stretchSet,ae_restrict_iff' (ho.measurableSet.preimage
    (show Measurable (fun t => r*t) by fun_prop))]
  have ht : Tendsto (fun t => r*t) (ae (volume : Measure ℝ)) (ae volume) :=
    (Measure.quasiMeasurePreserving_smul volume hr.ne').tendsto_ae
  filter_upwards [ht.eventually hz] with t hx hu
  rw [ray_value,ray_point,map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq]
  exact scale_slope hr (hx hu)

theorem ray_jumps (h : Deformation k D u) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (hr : 0 < r) :
    ∀ᵐ z : Screen e ∂volume,
      NonLocalLib.Kernel.SliceLimit.jumps (rayDomain D (r • e) z) (rayValue u (r • e) z) =
        rayDomain (visible h.carrier h.jump (r • e)) (r • e) z := by
  let v : Directions E := ⟨e,mem_sphere_zero_iff_norm.mpr he⟩
  filter_upwards [slice_jump_set h hd v] with z hz
  rw [ray_visible _ _ _ hr,ray_preimage,ray_preimage,ray_value,stretchSet,scale_jumps hr]
  exact congrArg (stretchSet r) hz

#print axioms ray_point
#print axioms ray_preimage
#print axioms ray_value
#print axioms ray_visible
#print axioms ray_density
#print axioms ray_jumps

end NonLocalLib.Application.P19.IntegralGeometry
