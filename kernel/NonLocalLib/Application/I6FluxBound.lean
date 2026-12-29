module
public import NonLocalLib.Application.I6FluxProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Quantitative change of coefficient for the Dirichlet graph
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
    {z y : Lp (Plane d) 2 (baseVol T)} {g : Lp ℝ 2 (baseVol T)}
    {a : Plane d → ℝ} {r : ℝ} {k : ℝ≥0}

theorem flux_bound (hf : D.fluxLoad z g) (hl : LipschitzWith k a)
    (hr : 0 ≤ r) (hb : ∀ᵐ x ∂baseVol T, |a x| ≤ r)
    (hy : ∀ᵐ x ∂baseVol T, y x = a x • z x) (u : F) :
    |⟪y,D.grad u⟫| ≤ (r*‖g‖ + k*‖z‖)*‖B.inc u‖ := by
  have hz : D.pair u ∈ zeroSpace T := by rw [← D.domain]; exact ⟨u,rfl⟩
  have hs : IsClosed {v : PairSpace T | |⟪y,v.2⟫| ≤ (r*‖g‖ + k*‖z‖) * ‖v.1‖} :=
    isClosed_le (continuous_const.inner continuous_snd).abs (continuous_const.mul continuous_fst.norm)
  refine closure_minimal ?_ hs hz
  rintro _ ⟨f,hf',rfl⟩
  have he : ⟪y,readField T f.cgrad⟫ = pairing a z (readField T f.cgrad) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hy] with x hx
    rw [hx,real_inner_smul_left]
  change |⟪y,readField T f.cgrad⟫| ≤ _
  rw [he]
  exact D.flux_lip hf hl hr hb f hf'

/-- A bounded Lipschitz multiplier preserves the square-integrable divergence.
Only the coefficient is differentiated in the error term. -/
theorem multiply_flux [CompleteSpace F] (ha : 1 ≤ A)
    (hf : D.fluxLoad z g) (hl : LipschitzWith k a)
    (hr : 0 ≤ r) (hb : ∀ᵐ x ∂baseVol T, |a x| ≤ r)
    (hy : ∀ᵐ x ∂baseVol T, y x = a x • z x) :
    ∃ f, D.fluxLoad y f ∧ ‖f‖ ≤ r*‖g‖ + k*‖z‖ := by
  have hb' (w : F) : |⟪D.grad.adjoint y,w⟫| ≤ (r*‖g‖ + k*‖z‖)*‖B.inc w‖ := by
    rw [D.grad.adjoint_inner_left]
    exact D.flux_bound hf hl hr hb hy w
  obtain ⟨f,he,hn⟩ := recover_load B.inc (D.injective ha) _ (by positivity) hb'
  refine ⟨f,fun w => ?_,hn⟩
  rw [← B.inc.adjoint_inner_left,he,D.grad.adjoint_inner_left]

#print axioms flux_bound
#print axioms multiply_flux

end Form

end NonLocalLib.Application.I6.Graded.Fifth
