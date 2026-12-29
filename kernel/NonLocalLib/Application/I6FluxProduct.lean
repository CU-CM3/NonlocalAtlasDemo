module
public import NonLocalLib.Application.I6DomainCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Multiplying an L² flux with weak divergence in L²

The zero boundary condition is on the test functions. There is no boundary condition on the flux.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form

variable (D : Form T B A)
variable {z : Lp (Plane d) 2 (baseVol T)} {g : Lp ℝ 2 (baseVol T)}

/-- Sign convention: g is minus the distributional divergence. -/
def fluxLoad (z : Lp (Plane d) 2 (baseVol T)) (g : Lp ℝ 2 (baseVol T)) : Prop :=
  ∀ w, ⟪g,B.inc w⟫ = ⟪z,D.grad w⟫

theorem product_flux (hf : D.fluxLoad z g) (w : Field d)
    (hw : tsupport w.u ⊆ interior (body T)) (p : Field d) :
    pairing p.u z (readField T w.cgrad) =
      ⟪g,readField T (product w p).cont⟫ - ⟪z,readField T (w.cont.smul p.cgrad)⟫ := by
  obtain ⟨u,_,hu,hu'⟩ := D.smooth_strong (product w p)
    (subset_closure ⟨product w p,(product_support w p).trans hw,rfl⟩)
  have he := hf u
  rw [hu,hu'] at he
  have h₁ : readField T (product w p).cgrad =
      readField T (w.cont.smul p.cgrad) + readField T (p.cont.smul w.cgrad) :=
    read_add T _ _
  rw [he,h₁,inner_add_right,add_sub_cancel_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [read_ae T (p.cont.smul w.cgrad),read_ae T w.cgrad] with x hx hy
  rw [hx,hy]
  exact (real_inner_smul_right _ _ _).symm

theorem flux_smooth (hf : D.fluxLoad z g) (w : Field d)
    (hw : tsupport w.u ⊆ interior (body T)) {p : Field d} {r : ℝ} {k : ℝ≥0}
    (hr : 0 ≤ r) (hp : ∀ᵐ x ∂baseVol T, |p.u x| ≤ r)
    (hd : ∀ x, ‖p.grad x‖ ≤ k) :
    |pairing p.u z (readField T w.cgrad)| ≤
      (r*‖g‖ + k*‖z‖)*‖readField T w.cont‖ := by
  have hv : ‖readField T (product w p).cont‖ ≤ r * ‖readField T w.cont‖ := by
    apply read_bound _ _ hr
    filter_upwards [hp] with x hx
    change ‖w.u x * p.u x‖ ≤ _
    rw [norm_mul,mul_comm,Real.norm_eq_abs (p.u x)]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hq : ‖readField T (w.cont.smul p.cgrad)‖ ≤ k * ‖readField T w.cont‖ := by
    apply read_bound _ _ k.coe_nonneg
    refine Eventually.of_forall fun x => ?_
    change ‖w.u x • p.grad x‖ ≤ _
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _)
  rw [D.product_flux hf w hw p]
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _)))).trans_eq ?_)
  ring

theorem flux_lip (hf : D.fluxLoad z g) {a : Plane d → ℝ} {r : ℝ} {k : ℝ≥0}
    (ha : LipschitzWith k a) (hr : 0 ≤ r) (hb : ∀ᵐ x ∂baseVol T, |a x| ≤ r)
    (w : Field d) (hw : tsupport w.u ⊆ interior (body T)) :
    |pairing a z (readField T w.cgrad)| ≤
      (r*‖g‖ + k*‖z‖)*‖readField T w.cont‖ := by
  let I := ∫ x, ‖⟪z x,readField T w.cgrad x⟫‖ ∂baseVol T
  let f := fun e : ℝ => e*I + ((e+r)*‖g‖ + k*‖z‖)*‖readField T w.cont‖
  have hc : Continuous f := by unfold f; fun_prop
  suffices hx : |pairing a z (readField T w.cgrad)| ≤ f 0 by
    simpa only [f,zero_mul,zero_add] using hx
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  obtain ⟨p,hp,hd⟩ := approximate_lip ha he
  have hm : ∀ᵐ x ∂baseVol T, |p.u x| ≤ ε+r := by
    filter_upwards [hb] with x hx
    simpa using (dist_triangle (p.u x) (a x) 0).trans (add_le_add (hp x) (by simpa using hx))
  have h₁ := product_diff z (readField T w.cgrad) ha.continuous p.cont hb hp
  have h₂ := D.flux_smooth hf w hw (add_nonneg he.le hr) hm hd
  have h₃ (a b : ℝ) : |a| ≤ |a-b| + |b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  exact (h₃ _ _).trans (add_le_add h₁ h₂)

#print axioms product_flux
#print axioms flux_smooth
#print axioms flux_lip

end Form

end NonLocalLib.Application.I6.Graded.Fifth
