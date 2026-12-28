module

public import NonLocalLib.Application.I6FifthQuadratic
public import NonLocalLib.Application.I6FifthTestProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weighted Poisson estimate with only Lipschitz regularity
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
namespace Form.Gap
variable {D : Form T B A} (G : Gap D)

variable {v : F} {g : Lp ℝ 2 (baseVol T)}

theorem smooth_test (hf : D.poisson g v) (w : Field d)
    (hw : tsupport w.u ⊆ interior (body T)) {p : Field d} {r : ℝ}
    (hr : 0 ≤ r) (hp : ∀ᵐ x ∂baseVol T, |p.u x| ≤ r)
    (hd : ∀ x, ‖p.grad x‖ ≤ G.k) :
    |pairing p.u (D.grad v) (readField T w.cgrad)| ≤
      (r*‖g‖ + G.k*‖D.grad v‖)*‖readField T w.cont‖ := by
  have hv : ‖readField T (product w p).cont‖ ≤ r * ‖readField T w.cont‖ := by
    apply read_bound _ _ hr
    filter_upwards [hp] with x hx
    change ‖w.u x * p.u x‖ ≤ _
    rw [norm_mul,mul_comm,Real.norm_eq_abs (p.u x)]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hq : ‖readField T (w.cont.smul p.cgrad)‖ ≤ G.k * ‖readField T w.cont‖ := by
    apply read_bound _ _ G.k.coe_nonneg
    refine Eventually.of_forall fun x => ?_
    change ‖w.u x • p.grad x‖ ≤ _
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _)
  rw [D.poisson_product hf w hw p]
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))))
  exact le_of_eq (by ring)

theorem test (hf : D.poisson g v) (w : Field d)
    (hw : tsupport w.u ⊆ interior (body T)) :
    |pairing G.c (D.grad v) (readField T w.cgrad)| ≤
      (G.θ*‖g‖ + G.k*‖D.grad v‖)*‖readField T w.cont‖ := by
  let I := ∫ x, ‖⟪D.grad v x,readField T w.cgrad x⟫‖ ∂baseVol T
  let f := fun e : ℝ => e*I + ((e+G.θ)*‖g‖ + G.k*‖D.grad v‖)*‖readField T w.cont‖
  have hc : Continuous f := by unfold f; fun_prop
  suffices h : |pairing G.c (D.grad v) (readField T w.cgrad)| ≤ f 0 by
    simpa only [f,zero_mul,zero_add] using h
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  obtain ⟨p,hp,hd⟩ := approximate_lip G.lip he
  have hm : ∀ᵐ x ∂baseVol T, |p.u x| ≤ ε+G.θ := by
    filter_upwards [G.cap] with x hx
    have h := (dist_triangle (p.u x) (G.c x) 0).trans (add_le_add (hp x) (by simpa using hx))
    simpa using h
  have h₁ := product_diff (D.grad v) (readField T w.cgrad) G.lip.continuous p.cont G.cap hp
  have h₂ := G.smooth_test hf w hw (add_nonneg he.le G.nonneg) hm hd
  have ha (a b : ℝ) : |a| ≤ |a-b| + |b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  exact (ha _ _).trans (add_le_add h₁ h₂)

#print axioms test

end Form.Gap

end NonLocalLib.Application.I6.Graded.Fifth
