module

public import NonLocalLib.Application.I6FifthCollar
public import NonLocalLib.Application.I6FifthSobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deriving a trace inequality from the measures of straight boundary strips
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
variable {τ : Measure (Plane d)} {L δ : ℝ}

/-- Straight interior strips at every relative width, with surface
measure comparable to the initial points of the unit-scale rays. -/
structure Strips (T : Board d h C N ι σ) (τ : Measure (Plane d)) (L : ℝ) : Prop where
  boundary : ∀ᵐ x ∂τ, x ∈ frontier (body T)
  family : collars T τ L
  unit : ∃ R : Collar T τ L 1, ∀ g : Plane d → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
    (∫ x, g x ∂τ) ≤ L * ∫ z, g z.1 ∂R.rays

theorem endpoint (f : Field d) (z : Ray d) (hb : ‖z.2‖ ≤ L) :
    ‖f.u z.1‖^2 ≤ 2 * (sample (fun x => ‖f.u x‖^2) z +
      L^2 * sample (fun x => ‖f.grad x‖^2) z) := by
  let m := L^2 * sample (fun x => ‖f.grad x‖^2) z
  have he : ‖f.u z.1‖^2 / 2 - m ≤ sample (fun x => ‖f.u x‖^2) z := by
    have hi : IntegrableOn (fun t => ‖f.u (walk z t)‖^2) (Icc (0:ℝ) 1) :=
      ((f.cont.comp (walk_cont z)).norm.pow 2).continuousOn.integrableOn_Icc
    apply le_trans _
      (integral_mono_ae (integrableOn_const (C := ‖f.u z.1‖^2 / 2 - m) (by finiteness)) hi ?_)
    · rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left zero_le_one,one_smul]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    have he := ray_dist f z hb ht
    change _ ≤ m at he
    simp only [Real.norm_eq_abs,sq_abs] at he ⊢
    nlinarith only [he,sq_nonneg (f.u z.1 - 2*f.u (walk z t))]
  change _ ≤ 2 * (_ + m)
  linarith only [he]

namespace Strips
variable (S : Strips T τ L)

include S in
theorem trace_cost (f : Field d) :
    (∫ x, ‖f.u x‖^2 ∂τ) ≤ 2*L^4 * ‖joined T f‖^2 := by
  obtain ⟨R,hR⟩ := S.unit
  have hL := S.family.1
  have hp : 0 ≤ L := zero_le_one.trans hL
  have ht := hR (fun x => ‖f.u x‖^2) (f.cont.norm.pow 2) (fun _ => sq_nonneg _)
  have hu := (R.entry (fun x => ‖f.u x‖^2) (f.cont.norm.pow 2) (fun _ => sq_nonneg _)).1
  obtain ⟨hv,hv'⟩ := R.bulk (fun x => ‖f.u x‖^2) (f.cont.norm.pow 2) (fun _ => sq_nonneg _)
  obtain ⟨hg,hg'⟩ := R.bulk (fun x => ‖f.grad x‖^2) (f.cgrad.norm.pow 2) (fun _ => sq_nonneg _)
  rw [one_mul] at hv' hg'
  have he : (∫ z, ‖f.u z.1‖^2 ∂R.rays) ≤
      2 * (L * (∫ x, ‖f.u x‖^2 ∂baseVol T) +
        L^2 * (L * (∫ x, ‖f.grad x‖^2 ∂baseVol T))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (add_le_add hv' (mul_le_mul_of_nonneg_left hg' (sq_nonneg _))) zero_le_two)
    rw [← integral_const_mul,← integral_add hv (hg.const_mul _),← integral_const_mul]
    apply integral_mono_ae hu ((hv.add (hg.const_mul _)).const_mul _)
    filter_upwards [R.length] with z hz
    rw [mul_one] at hz
    exact endpoint f z hz
  apply (ht.trans (mul_le_mul_of_nonneg_left he hp)).trans
  rw [ordinary_norm]
  change _ ≤ _ * (‖readField T f.cont‖^2 + ‖readField T f.cgrad‖^2)
  rw [read_sq,read_sq]
  have hn : 0 ≤ ∫ x in body T, ‖f.u x‖^2 := integral_nonneg fun _ => sq_nonneg _
  unfold baseVol
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by decide : 2 ≤ 4)) hn]

#print axioms trace_cost

end Strips

end NonLocalLib.Application.I6.Graded.Fifth
