module

public import NonLocalLib.Application.I6GradedControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell count and the two fully discrete convergence rates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}

open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Optimality
namespace Mesh
variable {X F E ι : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    [Countable ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {B : Base (Lp ℝ 2 ν) F} {D : Slab B E s Y}
    {U : Submodule ℝ F} [U.HasOrthogonalProjection] {V : Submodule ℝ E}
    [V.HasOrthogonalProjection] {W : Submodule ℝ (Lp ℝ 2 ν)} [W.HasOrthogonalProjection]
    {L P R T μ : ℝ} {A : ι → Set X} {z w u : Lp ℝ 2 ν}

variable (G : Mesh D U V γ M L)


theorem cellFactor_nonneg (μ C : ℝ) : 0 ≤ cellFactor₀ μ C :=
  mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (le_max_left _ _))

omit [IsFiniteMeasure ν] [CompleteSpace F] in
theorem total_nonneg (B : Base (Lp ℝ 2 ν) F) (s γ L : ℝ) (hP : 0 ≤ P) (hμ : 0 < μ) :
    0 ≤ totalFactor s γ L P μ B :=
  add_nonneg (mul_nonneg (by positivity) (mean_nonneg B s hP)) (space_nonneg B s γ L)

theorem size_bound {N Q C : ℝ} {n : ℕ} (hY : 1 ≤ Y) (hs : 0 < s) (hM : 0 < M)
    (hN : 0 < N) (hq : 0 ≤ Q) (count : N ≤ (Q*M)^(n+1))
    (hC : 1 ≤ C) (hr : 0 ≤ R) (ht : 0 ≤ T) :
    rate Y s 1 M * (C*R+T) ≤ Q*C * (countRate Y (2*s) 1 N n * (R+T)) := by
  have hy := zero_lt_one.trans_le hY
  have hc := zero_lt_one.trans_le hC
  have h₁ := by_count hy hM hN hq count s zero_le_one
  rw [Real.rpow_one] at h₁
  have h₂ : countRate Y s 1 N n ≤ countRate Y (2*s) 1 N n :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hY (by linarith))
      (Real.rpow_nonneg hN.le _)
  have h₃ : C*R+T ≤ C*(R+T) := by nlinarith
  apply (mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_left h₂ hq)) h₃
    (by positivity) (by unfold countRate; positivity)).trans_eq
  ring

include G

-- claim: I6-t5-16@1
/-- Equations (5.28)–(5.29) from the horizontal approximation and
mean estimates. The ordinary H¹ control norm R enters via the continuous
embedding at order 1−s, written with constant C. The second conclusion
uses the fractional norm rather than the L² norm. -/
theorem fully_discrete {N Q C : ℝ} {n : ℕ}
    (hN : 0 < N) (hq : 0 ≤ Q) (count : N ≤ (Q*M)^(n+1))
    (hC : 1 ≤ C) (hR : 0 ≤ R)
    (hP : 0 ≤ P) (base : B.Means W (P/(M:ℝ)))
    (hr : B.sob (1-s) z (C*R)) (ht : B.sob (1-s) u T) (hμ : 0 < μ)
    (cells : Cells ν A W) (closed : IsClosed (W : Set (Lp ℝ 2 ν)))
    (hz : z ∈ box ν a b) (hw : w ∈ box ν a b ∩ (W : Set (Lp ℝ 2 ν)))
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state D.J) u μ) (box ν a b) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost (discrete D.J V) u μ)
      (box ν a b ∩ (W : Set (Lp ℝ 2 ν))) w) :
    let A₀ := totalFactor s γ L P μ B * (Q*C) * (countRate Y (2*s) 1 N n * (R+T))
    let D₀ := cellFactor₀ μ (B.embed s)
    ‖w-z‖ ≤ D₀ * A₀ ∧
      B.sob s (discrete D.J V w - state D.J z) ((B.embed s * D₀+1)*A₀) := by
  obtain ⟨ctrl,st⟩ := G.cell_errors hP base hr ht hμ cells closed hz hw first second
  have h₁ := size_bound G.height D.order.1 G.layers hN hq count hC hR ht.1
  have h₂ := mul_le_mul_of_nonneg_left h₁ (total_nonneg B s γ L hP hμ)
  rw [← mul_assoc (totalFactor s γ L P μ B) (Q*C)] at h₂
  have h₃ := cellFactor_nonneg μ (B.embed s)
  exact ⟨ctrl.trans (mul_le_mul_of_nonneg_left h₂ h₃),
    st.mono (mul_le_mul_of_nonneg_left h₂
      (add_nonneg (mul_nonneg (B.embed_pos s).le h₃) zero_le_one))⟩

#print axioms fully_discrete

end Mesh

end NonLocalLib.Application.I6.Graded
