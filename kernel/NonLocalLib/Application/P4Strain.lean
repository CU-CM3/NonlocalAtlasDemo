module

public import NonLocalLib.Application.P4Form
import Mathlib.Tactic.Ring

/-!
# P4 — the unexpanded strain energy of equation (9)

Start with the spherical and deviatoric squares. Expand only after proving
integrability. The coefficient σ and the factor one half in the potential
are then consequences of the moment normalization.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

/-- The deviatoric term in the integrand of (9). -/
def deviator (w : V → V → ℝ) (u : Fields s) (x y : V) : ℝ :=
  w x y * (bondTrace u (x,y) - meanTrace w u x * dist x y / 3) ^ 2

/-- Linearized strain energy density, before expansion. -/
def strain9 (w : V → V → ℝ) (κ η : V → ℝ) (u : Fields s) (x : V) :=
  κ x / 2 * meanTrace w u x ^ 2 + η x / 2 * ∫ y in s, deviator w u x y

theorem deviator_expansion (H : Coefficients s w κ η) (u : Fields s) {x : V} (hx : x ∈ s)
    (hj : Integrable (fun y => w x y * projected u x y ^ 2) (dom s)) :
    Integrable (deviator w u x) (dom s) ∧
    (∫ y in s, deviator w u x y) =
      strain (dom s) w (projected u) x - moment (dom s) w x * meanTrace w u x ^ 2 / 3 := by
  obtain ⟨c,hc,h⟩ := H.rows.lower
  have hp : 0 < moment (dom s) w x := hc.trans_le (h x hx)
  obtain ⟨hi,ht⟩ := trace_integral H u hx
  let a := 2 * meanTrace w u x / 3 * moment (dom s) w x
  let b := (meanTrace w u x / 3) ^ 2
  let f := fun y => w x y * projected u x y ^ 2
  let g := fun y => omega s w x y * bondTrace u (x,y)
  have e : deviator w u x =
      (fun y => f y - a * g y + b * momentDensity w x y) := by
    funext y
    have hv : moment (dom s) w x * omega s w x y = dist x y * w x y := by
      rw [omega,mul_div_cancel₀ _ hp.ne']
    dsimp only [deviator,a,b,f,g,momentDensity,bondTrace]
    rw [adjoint_trace]
    linear_combination (2 * meanTrace w u x / 3 * projected u x y) * hv
  have hg : Integrable (fun y => a * g y) (dom s) := hi.const_mul a
  have hb : Integrable (fun y => b * momentDensity w x y) (dom s) :=
    Integrable.const_mul (H.rows.second hx) b
  rw [e]
  refine ⟨(hj.sub hg).add hb,?_⟩
  have hf : Integrable f (dom s) := hj
  have hk : Integrable (fun y => f y - a * g y) (dom s) := hf.sub hg
  rw [integral_add hk hb,integral_sub hf hg,integral_const_mul,integral_const_mul]
  dsimp only [g]
  rw [← ht]
  unfold f strain a b moment
  ring

theorem strain9_ae (H : Coefficients s w κ η) (u : Fields s) :
    ∀ᵐ x ∂dom s, Integrable (deviator w u x) (dom s) ∧
      strain9 w κ η u x = density s w κ η u x / 2 := by
  have := H.rows.finite
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet,
    (unweighted_jump H (Lp.memLp u)).prod_right_ae] with x hx hj
  obtain ⟨hi,he⟩ := deviator_expansion H u hx hj
  refine ⟨hi,?_⟩
  rw [strain9,he,density_split,meanTrace,tensor_trace H.rows (Lp.memLp u) hx]
  ring

theorem strain_energy (H : Coefficients s w κ η) (hs : s.Nonempty) (u : Fields s) :
    Integrable (strain9 w κ η u) (dom s) ∧
    (∫ x in s, strain9 w κ η u x) = work18 w κ η u u / 2 := by
  have := H.rows.finite
  have hp := (physical_iff H hs _).mpr (Lp.memLp u)
  have hq : Integrable (pairRow s w η u) (dom s) := hp.pair.integral_prod_left
  have hd := (hq.add hp.localPart).congr (density_eq H (Lp.memLp u)).symm
  have he : strain9 w κ η u =ᵐ[dom s] (fun x => density s w κ η u x / 2) :=
    (strain9_ae H u).mono (fun _ h => h.2)
  refine ⟨(hd.div_const 2).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_div,work_self H hs,energy,
    integral_congr_ae (cut_density H.rows.opened.measurableSet u κ η)]

#print axioms deviator_expansion
#print axioms strain_energy

end NonLocalLib.Application.P4.Body
