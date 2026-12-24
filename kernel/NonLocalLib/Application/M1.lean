module

public import NonLocalLib.Kernel.DoubleWell
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Du, Ju, Li and Qiao, stabilized Fourier discretization (2018)

The spatial matrix L here includes the factor ε². Grid cell area is the same
positive factor in every term. The Fourier update statement is on coefficients,
with the current solution's known nonlinear terms collected into a right side.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M1
open NonLocalLib.Kernel.DoubleWell

variable {ι : Type*}

-- claim: M1-result-1@1
/-- SSI1 energy decay (4.4)–(4.7) with the exact stabilizer threshold.
We derive the dissipation estimate from the update, symmetry and signs.
The matrix properties of the spatial discretization are inputs. -/
theorem energySSI1 [Fintype ι] (L Δ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ u v, dot (L u) v = dot (L v) u) (pos : ∀ u, 0 ≤ dot (L u) u)
    (neg : ∀ z, dot z (Δ z) ≤ 0) {τ A : ℝ} (hτ : 0 < τ) (x y : ι → ℝ)
    (ha : ∀ i, x i ^ 2 / 2 + (y i + x i) ^ 2 / 4 - 1 / 2 ≤ A)
    (update : y - x = τ • Δ (chemical L A x y)) :
    energy L y ≤ energy L x := by
  apply decrease L symm pos ha
  rw [update]
  have hn := mul_nonpos_of_nonneg_of_nonpos hτ.le (neg (chemical L A x y))
  refine le_trans (le_of_eq ?_) hn
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
#print axioms energySSI1

/-- Both schemes are diagonal solves, with θ = 1 or θ = 3/4.
The known part of the chemical potential may be complex in frequency space. -/
def update (θ τ ε A : ℝ) (k l : ι → ℝ) (u g v : ι → ℂ) : Prop :=
  ∀ i, ((1 + τ * k i * θ * (ε ^ 2 * l i + A) : ℝ) : ℂ) * v i =
    u i - ((τ * k i : ℝ) : ℂ) * g i

theorem solve {θ τ ε A : ℝ} (hθ : 0 ≤ θ) (hτ : 0 < τ) (hA : 0 < A)
    (k l : ι → ℝ) (hk : ∀ i, 0 ≤ k i) (hl : ∀ i, 0 ≤ l i)
    (z : ι) (h0 : k z = 0) (u g : ι → ℂ) :
    ∃! v, update θ τ ε A k l u g v ∧ v z = u z := by
  have hd (i : ι) : ((1 + τ * k i * θ * (ε ^ 2 * l i + A) : ℝ) : ℂ) ≠ 0 := by
    have hk0 := hk i
    have hl0 := hl i
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨fun i => (u i - ((τ * k i : ℝ) : ℂ) * g i) /
    ((1 + τ * k i * θ * (ε ^ 2 * l i + A) : ℝ) : ℂ), ?_, ?_⟩
  · exact ⟨fun i => mul_div_cancel₀ _ (hd i), by simp [h0]⟩
  · intro v hv
    funext i
    rw [eq_div_iff (hd i), mul_comm]
    exact hv.1 i

-- claim: M1-result-3@1
/-- The two spectral denominators are positive for all positive time steps
and the zero coefficient stays fixed. Known right sides include all old
states. Recovering the physical mass uses the DFT normalization. -/
theorem bothUpdates {τ ε A : ℝ} (hτ : 0 < τ) (hA : 0 < A)
    (k l : ι → ℝ) (hk : ∀ i, 0 ≤ k i) (hl : ∀ i, 0 ≤ l i)
    (z : ι) (h0 : k z = 0) (u g₁ g₂ : ι → ℂ) :
    (∃! v, update 1 τ ε A k l u g₁ v ∧ v z = u z) ∧
    (∃! v, update (3/4) τ ε A k l u g₂ v ∧ v z = u z) :=
  ⟨solve (by norm_num) hτ hA k l hk hl z h0 u g₁,
   solve (by norm_num) hτ hA k l hk hl z h0 u g₂⟩
#print axioms bothUpdates

-- claim: M1-result-6@1
/-- For the stated Gaussian mass 4/δ², the cubic inversion remains continuous
even at δ = 2ε. The steady identity and continuous convolution term, including
any constant chemical potential, are assumed. -/
theorem continuousSteady {X : Type*} [TopologicalSpace X] {δ ε : ℝ}
    (hd : 0 < δ) (h : δ ≤ 2 * ε) (u F : X → ℝ) (hF : Continuous F)
    (steady : ∀ x, u x ^ 3 + (ε ^ 2 * (4 / δ ^ 2) - 1) * u x = F x) :
    Continuous u := by
  have ha : 0 ≤ ε ^ 2 * (4 / δ ^ 2) - 1 := by
    rw [sub_nonneg, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < δ ^ 2)]
    nlinarith only [pow_le_pow_left₀ hd.le h 2]
  apply continuous_of_cubic ha u
  rw [show (fun x => u x ^ 3 + (ε ^ 2 * (4 / δ ^ 2) - 1) * u x) = F from funext steady]
  exact hF

#print axioms continuousSteady

end NonLocalLib.Application.M1
