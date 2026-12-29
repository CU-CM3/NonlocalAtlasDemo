module
public import NonLocalLib.Application.I6DirichletSlab
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · The Dirichlet norm and the weak Poisson graph on an arbitrary bounded base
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

variable {R : ℝ}

theorem strip_poincare (T : Board d h C N ι σ) (e : Plane d) (h₁ : ‖e‖ = 1) (t : ℝ)
    (hr : 0 ≤ R) (hs : ∀ x ∈ body T, |t+⟪e,x⟫| ≤ R) :
    ∀ u ∈ zeroSpace T, ‖u.1‖ ≤ 2 * R * ‖u.2‖ := by
  have hc : IsClosed {u : PairSpace T | ‖u.1‖ ≤ 2 * R * ‖u.2‖} :=
    isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
  suffices hh : zeroSpace T ⊆ {u : PairSpace T | ‖u.1‖ ≤ 2 * R * ‖u.2‖} from fun _ h => hh h
  apply closure_minimal _ hc
  rintro _ ⟨w,hw,rfl⟩
  exact strip_smooth T w hw e h₁ t hr hs

theorem bounded_poincare (T : Board d h C N ι σ) [NeZero d] :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ zeroSpace T, ‖u.1‖ ≤ r * ‖u.2‖ := by
  let e := frame d (0 : Fin d)
  have he : ‖e‖ = 1 := (frame d).norm_eq_one _
  obtain ⟨R,hR⟩ := (compact_body T).isBounded.exists_norm_le
  refine ⟨2 * (|R| + 1),by positivity,strip_poincare T e he 0 (by positivity) ?_⟩
  intro x hx
  rw [zero_add]
  apply (abs_real_inner_le_norm _ _).trans
  rw [he,one_mul]
  exact (hR x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

namespace Form
variable (D : Form T B A)
def widthBound (r : ℝ) : Prop := ∀ v : F, ‖B.inc v‖ ≤ r * ‖D.grad v‖

theorem has_width [NeZero d] : ∃ r > (0:ℝ), D.widthBound r := by
  obtain ⟨r,hr,hb⟩ := bounded_poincare T
  rw [← D.domain] at hb
  exact ⟨r,hr,fun v => hb _ ⟨v,rfl⟩⟩

theorem poisson_bound (hr : 0 ≤ R) (hw : D.widthBound R)
    {v : F} {g : Lp ℝ 2 (baseVol T)} (hg : D.poisson g v) :
    ‖D.grad v‖ ≤ R*‖g‖ ∧ ‖B.inc v‖ ≤ R^2*‖g‖ := by
  have h₀ : ‖D.grad v‖^2 ≤ R*‖g‖ * ‖D.grad v‖ := by
    rw [← real_inner_self_eq_norm_sq,← hg]
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (hw v) (norm_nonneg _)).trans_eq (by ring)
  have h₁ : ‖D.grad v‖ ≤ R*‖g‖ := by
    rcases (norm_nonneg (D.grad v)).eq_or_lt with h|h
    · rw [← h]; positivity
    rw [sq] at h₀
    exact le_of_mul_le_mul_right h₀ h
  exact ⟨h₁,(hw v).trans ((mul_le_mul_of_nonneg_left h₁ hr).trans_eq (by ring))⟩

#print axioms strip_poincare
#print axioms bounded_poincare
#print axioms has_width
#print axioms poisson_bound

end Form

end NonLocalLib.Application.I6.Graded.Fifth
