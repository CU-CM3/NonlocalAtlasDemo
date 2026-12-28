module

public import NonLocalLib.Application.I6FifthHats
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical nodal errors in values and gradients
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
variable [Fintype σ] {D : Form T B A}

namespace Hats
variable (L : Hats D)

theorem discrepancy (P : Physical T A ρ) (a : σ → ℝ)
    (ha : ∀ j, T.boundary j → a j = 0) (f : Field d) (i : ι) :
    ∀ᵐ x ∂volume.restrict (piece T i),
      ‖(readField T f.cont - B.inc (L.nodal a)) x‖^2 ≤ ‖(T.S i).mismatch a f x‖^2 ∧
      h^2 * ‖(readField T f.cgrad - D.grad (L.nodal a)) x‖^2 ≤ ‖(T.S i).mismatch a f x‖^2 := by
  filter_upwards [L.shape_array i a ha,ae_restrict_mem (compact_piece T i).measurableSet,
    on_piece (read_ae T f.cont) i,on_piece (read_ae T f.cgrad) i,
    on_piece (Lp.coeFn_sub (readField T f.cont) (B.inc (L.nodal a))) i,
    on_piece (Lp.coeFn_sub (readField T f.cgrad) (D.grad (L.nodal a))) i]
    with x he hx hv hg h₁ h₂
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,hv,hg,Shape.mismatch,← he,Chart.u,Chart.grad,
    P.local_id i hx,id_eq,Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  let u := B.inc (L.nodal a) x
  let v := D.grad (L.nodal a) x
  change ‖f.u x-u‖^2 ≤ (max ‖u-f.u x‖ ‖h • v - h • f.grad x‖)^2 ∧
    h^2*‖f.grad x-v‖^2 ≤ (max ‖u-f.u x‖ ‖h • v - h • f.grad x‖)^2
  rw [← smul_sub,norm_smul,Real.norm_eq_abs h,norm_sub_rev u,norm_sub_rev v]
  constructor
  · exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  rw [← sq_abs h,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2

theorem pair_error (P : Physical T A ρ) (a : σ → ℝ)
    (ha : ∀ j, T.boundary j → a j = 0) (f : Field d) :
    let R := A * ρ * (∑ i, (T.S i).error a f)
    ‖readField T f.cont - B.inc (L.nodal a)‖^2 ≤ R ∧
      h^2*‖readField T f.cgrad - D.grad (L.nodal a)‖^2 ≤ R := by
  let g (i : ι) (x : Plane d) := ‖(T.S i).mismatch a f x‖^2
  have hg (i : ι) : Continuous (g i) := ((T.S i).mismatch_cont a f).norm.pow 2
  have hn (i : ι) (x : Plane d) : 0 ≤ g i x := sq_nonneg _
  constructor
  · rw [← one_mul (‖_‖^2)]
    exact P.sum_sq _ 1 g hg hn (fun i => (L.discrepancy P a ha f i).mono
      (fun _ hx => (one_mul _).trans_le hx.1))
  exact P.sum_sq _ _ g hg hn (fun i => (L.discrepancy P a ha f i).mono (fun _ hx => hx.2))

#print axioms pair_error

end Hats

end NonLocalLib.Application.I6.Graded.Fifth
