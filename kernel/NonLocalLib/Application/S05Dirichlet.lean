module

public import NonLocalLib.Application.S05Shift
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# S05 · Dirichlet coercivity and well-posedness

Du, Li, Lu and Tian, arXiv:1704.00348v2, (2.5), (2.11), (3.2)–(3.5).
Use one copy of each unoriented bond with positive offset s, hence
the factor two in the bilinear form. The smooth functions are dense
in the Hilbert completion, with no gradient assumed there.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S05.Reconstruction
open MeasureTheory Set Filter Topology NonLocalLib.Kernel

def velocity (u : ℝ → ℝ) (s x t : ℝ) := deriv u (x+t*s) * s

def bond (u : ℝ → ℝ) (s x : ℝ) :=
  if 0 < x then ∫ t in (0:ℝ)..1, (velocity u s x t)^2 else jumpSq u s x

def qnl (μ : Measure ℝ) (u : ℝ → ℝ) := 2 * ∫ s, ∫ x, bond u s x ∂volume ∂μ

structure Core (μ : Measure ℝ) (u : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 u
  zero : ∀ y, y ∉ Ioo (-1:ℝ) 1 → u y = 0
  i0 : Integrable (fun x => u x ^ 2)
  ij : ∀ᵐ s ∂μ, Integrable (jumpSq u s)
  ib : ∀ᵐ s ∂μ, Integrable (bond u s)
  j : Integrable (jumps u) μ
  b : Integrable (fun s => ∫ x, bond u s x) μ

variable {u : ℝ → ℝ} {δ : ℝ} {μ : Measure ℝ}

theorem bond_lower (hu : ContDiff ℝ 1 u) (s x : ℝ) : jumpSq u s x ≤ bond u s x := by
  unfold bond
  split_ifs
  · have hc : Continuous (velocity u s x) :=
      ((ContDiff.deriv' (n := 0) (hu.of_le (by norm_num))).continuous.comp
        (continuous_const.add (continuous_id'.mul continuous_const))).mul continuous_const
    apply segment _ hc
    have chain (t : ℝ) : HasDerivAt (fun r => u (x + r*s)) (velocity u s x t) t := by
      have d := ((hasDerivAt_id' t).mul_const s).const_add x
      rw [one_mul] at d
      exact ((hu.differentiable (by norm_num)) _).hasDerivAt.comp t d
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (fun t _ => chain t) (hc.intervalIntegrable _ _)
    simpa only [one_mul,zero_mul,add_zero] using h
  · exact le_rfl

theorem domination (hu : Core μ u) : 2 * (∫ s, jumps u s ∂μ) ≤ qnl μ u := by
  unfold qnl
  refine mul_le_mul_of_nonneg_left (integral_mono_ae hu.j hu.b ?_) (by norm_num)
  filter_upwards [hu.ij,hu.ib] with s hj hb
  exact integral_mono hj hb (bond_lower hu.smooth s)

theorem poincare (h : Half μ δ) (small : δ ≤ 1) (hu : Core μ u) :
    massSq u ≤ 9 * qnl μ u := by
  have p := reference_control h small hu.zero hu.i0 hu.ij hu.j
  exact p.trans (mul_le_mul_of_nonneg_left (domination hu) (by norm_num))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def realizes (μ : Measure ℝ) (B : H →L[ℝ] H →L[ℝ] ℝ) (v : H) : Prop :=
  ∃ u, Core μ u ∧ ‖v‖^2 = massSq u + qnl μ u ∧ B v v = qnl μ u

-- claim: S05-result-2@2
/-- On the specified Hilbert completion, the Dirichlet problem is uniquely
solvable for every continuous linear load. The bound is uniform in δ. -/
theorem dirichlet (h : Half μ δ) (small : δ ≤ 1) (B : H →L[ℝ] H →L[ℝ] ℝ)
    (core : Dense {v | realizes μ B v}) (f : StrongDual ℝ H) :
    (∀ v, ‖v‖^2 ≤ 10 * B v v) ∧
    ∃ u, (∀ v, B u v = f v) ∧ ‖u‖ ≤ 10 * ‖f‖ ∧
      ∀ w, (∀ v, B w v = f v) → w = u := by
  have hc : IsClosed {v : H | ‖v‖^2 ≤ 10 * B v v} :=
    isClosed_le (continuous_norm.pow 2)
      (continuous_const.mul (B.continuous.clm_apply continuous_id))
  have sub : {v : H | realizes μ B v} ⊆ {v | ‖v‖^2 ≤ 10 * B v v} := by
    rintro v ⟨u,hu,hv,hb⟩
    change ‖v‖^2 ≤ 10 * B v v
    rw [hv,hb]
    linarith only [poincare h small hu]
  have lower (v : H) : ‖v‖^2 ≤ 10 * B v v := closure_minimal sub hc (core v)
  have coercive (v : H) : (1/10) * ‖v‖^2 ≤ B v v := by linarith only [lower v]
  have pos : (0:ℝ) < 1/10 := by norm_num
  have hB : IsCoercive B := ⟨1/10, pos, fun v => by simpa only [sq,mul_assoc] using coercive v⟩
  refine ⟨lower, Variational.solve B hB f, Variational.solve_apply B hB f,?_,
    fun _ H' => Variational.eq_solve B hB f H'⟩
  have b := Variational.solve_norm_le B hB f pos coercive
  linarith only [b]

#print axioms dirichlet
end NonLocalLib.Application.S05.Reconstruction
