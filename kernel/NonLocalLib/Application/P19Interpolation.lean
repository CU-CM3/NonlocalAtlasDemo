module

public import NonLocalLib.Application.P19
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory NonLocalLib.Kernel
open scoped RealInnerProductSpace ENNReal

namespace NonLocalLib.Application.P19Interpolation

/-- Energy per cell of the affine or one-jump choice in (6.136)–(6.139). -/
def cell (a b h r : ℝ) : ℝ :=
  if a * (r/h)^2 < b/h then h * (a * (r/h)^2) else b

theorem cell_eq {h : ℝ} (hh : 0 < h) (a b r : ℝ) :
    cell a b h r = min (a * r^2 / h) b := by
  have he : h * (a * (r/h)^2) = a * r^2 / h := by field_simp
  have hq : a * (r/h)^2 < b/h ↔ a * r^2 / h < b := by
    rw [lt_div_iff₀ hh, mul_comm _ h, he]
  unfold cell
  split
  next h => exact he.trans (min_eq_left (hq.mp h).le).symm
  next h => exact (min_eq_right (le_of_not_gt fun hl => h (hq.mpr hl))).symm

-- claim: P19-t6-11@1
/-- Theorem 6.11, (6.139)–(6.145). Assign each cell its affine or
one-jump energy, including ties, and identify the cost sum in the
comparison of Lemma 6.8. Assuming convergence of the interpolants
and compactness with lower semicontinuity for bounded-energy SBV
interpolants, obtain the slice liminf bound and membership in the
admissible class. The actual interpolants, their energy identity and
the nonlocal comparison are supplied, as is their common L∞ bound
through the choice of the admissible class. -/
theorem sliceLower {X : Type*} [MetricSpace X] {a b : ℝ} {u : X}
    {v : ℕ → X} {h : ℕ → ℝ} {r : ℕ → ℤ → ℝ} {P : ℕ → ℝ≥0∞} {G : X → ℝ≥0∞}
    {S : Set X} {M : ℝ≥0∞} (hM : M < ⊤) (hp : ∀ n, P n ≤ M)
    (hh : ∀ j, 0 < h j) (hv : Tendsto v atTop (𝓝 u))
    (hi : ∀ j, G (v j) = ∑' z, ENNReal.ofReal (cell a b (h j) (r j z)))
    (hl : ∀ j, (∑' z, ENNReal.ofReal (min (a * (r j z)^2 / h j) b)) ≤ liminf P atTop)
    (hc : ∀ C : ℝ≥0∞, C < ⊤ → (∀ j, G (v j) ≤ C) →
      ∃ w ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 w) ∧
        G w ≤ liminf (fun n => G (v (φ n))) atTop) :
    u ∈ S ∧ G u ≤ liminf P atTop := by
  have hcap : liminf P atTop ≤ M := by
    exact (liminf_le_liminf (Eventually.of_forall hp)).trans_eq (liminf_const M)
  have hG (j : ℕ) : G (v j) ≤ liminf P atTop := by
    simp_rw [hi j, cell_eq (hh j)]
    exact hl j
  obtain ⟨w,hw,φ,hφ,hw',hle⟩ := hc _ (hcap.trans_lt hM) hG
  have hwu := tendsto_nhds_unique hw' (hv.comp hφ.tendsto_atTop)
  subst w
  have h' : ∀ᶠ n in atTop, G (v (φ n)) ≤ liminf P atTop :=
    Eventually.of_forall fun n => hG (φ n)
  exact ⟨hw, hle.trans ((liminf_le_liminf h').trans_eq (liminf_const _))⟩
#print axioms sliceLower

end NonLocalLib.Application.P19Interpolation
