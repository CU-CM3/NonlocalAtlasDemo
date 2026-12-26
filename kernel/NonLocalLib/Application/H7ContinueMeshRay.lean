module

public import NonLocalLib.Application.H7ContinueSpatial
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Homotheties centered on a simplex vertex in dimension at most three
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

abbrev Plane (d : ℕ) := EuclideanSpace ℝ (Fin d)
def radialPoint (v x : Plane d) (s : ℝ) := v + s^2 • (x-v)

theorem radial_mem {B : Set (Plane d)} (hb : Convex ℝ B) {v x : Plane d}
    (hv : v ∈ B) (hx : x ∈ B) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    radialPoint v x s ∈ B := by
  have ht : s^2 ≤ 1 := (sq_le_one_iff_abs_le_one s).mpr (by rw [abs_of_nonneg hs.1]; exact hs.2)
  have hh := hb hv hx (sub_nonneg.mpr ht) (sq_nonneg s) (sub_add_cancel 1 (s^2))
  rw [radialPoint,smul_sub,← add_sub_assoc,add_comm v,add_sub_assoc,add_comm (s^2 • x)]
  simpa only [sub_smul,one_smul] using hh

theorem scaled_integral (f : Plane d → ℝ) {s : ℝ} (hs : 0 < s)
    (v : Plane d) :
    (∫ x, f (radialPoint v x s)) = ((s^2)^d)⁻¹ * ∫ x, f x := by
  have he : (fun x => f (radialPoint v x s)) =
      fun x => (fun y => f (v + s^2 • y)) (x + -v) := by
    funext x
    rw [radialPoint,sub_eq_add_neg]
  rw [he,integral_add_right_eq_self (fun y => f (v + s^2 • y)) (-v),Measure.integral_comp_smul volume (fun x => f (v+x)) (s^2),
    integral_add_left_eq_self,finrank_euclideanSpace_fin,abs_of_pos (by positivity),smul_eq_mul]

theorem cell_integral (hd : d ≤ 3) {B : Set (Plane d)} (hc : IsCompact B)
    (hb : Convex ℝ B) {v : Plane d} (hv : v ∈ B) {f : Plane d → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    (∫ x in B, s^6 * f (radialPoint v x s)) ≤ ∫ x in B, f x := by
  let g := B.indicator f
  have hi : Integrable g := (hf.continuousOn.integrableOn_compact hc).integrable_indicator
    hc.measurableSet
  have hj : Integrable (fun x => g (radialPoint v x s)) := by
    have h₁ := (integrable_comp_smul_iff volume _ (pow_ne_zero 2 hs.1.ne')).mpr
      (hi.comp_add_left v)
    simpa only [radialPoint,sub_eq_add_neg] using h₁.comp_add_right (-v)
  have he : (∫ x in B, f (radialPoint v x s)) = ∫ x in B, g (radialPoint v x s) :=
    setIntegral_congr_fun hc.measurableSet (fun _ hx =>
      (indicator_of_mem (radial_mem hb hv hx ⟨hs.1.le,hs.2⟩) f).symm)
  have hpos (x) : 0 ≤ g x := indicator_nonneg (fun _ _ => hp _) _
  have hle := setIntegral_le_integral (s := B) hj
    (Eventually.of_forall fun _ => hpos _)
  rw [integral_const_mul,he]
  have ht := hs.1
  refine (mul_le_mul_of_nonneg_left hle (pow_nonneg ht.le 6)).trans ?_
  rw [scaled_integral _ ht,← mul_assoc,show (∫ x, g x) = ∫ x in B, f x from
    integral_indicator hc.measurableSet,← div_eq_mul_inv]
  apply mul_le_of_le_one_left (integral_nonneg hp)
  rw [div_le_one (by positivity),← pow_mul]
  exact pow_le_pow_of_le_one ht.le hs.2 (by omega)

theorem unit_sq_integral {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s in Icc (0:ℝ) 1, f s)^2 ≤ ∫ s in Icc (0:ℝ) 1, (f s)^2 := by
  let a := ∫ s in Icc (0:ℝ) 1, f s
  have h : 0 ≤ ∫ s in Icc (0:ℝ) 1, (f s)^2 - 2*a * f s + a^2 :=
    integral_nonneg (fun s => by change (0:ℝ) ≤ (f s)^2 - 2*a * f s + a^2; nlinarith [sq_nonneg (f s-a)])
  have hi : IntegrableOn (fun s => (f s)^2) (Icc (0:ℝ) 1) :=
    (hf.pow 2).continuousOn.integrableOn_Icc
  have hj : IntegrableOn (fun s => 2*a*f s) (Icc (0:ℝ) 1) :=
    (hf.continuousOn.integrableOn_Icc.const_mul _)
  have hs : IntegrableOn (fun s => (f s)^2 - 2*a*f s) (Icc (0:ℝ) 1) := hi.sub hj
  rw [integral_add hs (integrableOn_const (C := a^2) (by finiteness)),
    integral_sub hi hj,integral_const_mul,setIntegral_const,volume_real_Icc,
    sub_zero,max_eq_left zero_le_one,one_smul] at h
  change a^2 ≤ _
  dsimp [a] at *
  linarith

#print axioms cell_integral
#print axioms unit_sq_integral

end NonLocalLib.Application.H7Continue
