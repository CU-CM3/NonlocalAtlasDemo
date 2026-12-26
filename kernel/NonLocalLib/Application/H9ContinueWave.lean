module

public import NonLocalLib.Application.H9ContinueSubdiffusion
import Mathlib.Tactic.Abel

/-!
# H9 · Four integrals for the corrected diffusion wave recurrence

PDF pp. 8–10, 20–21, equations (26), (27), (29). The first-order
BDF acts on the sampled primitive g, including the polynomial part.
The resolvent condition is isolated in Admissible.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open NonLocalLib.Application.H9Generating

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {Q : ℂ → E →L[ℂ] E}
  {k n m N : ℕ} {α τ δ R θ : ℝ} {W AW f : ℕ → E} {F G : ℂ → E}
  {v Av u Au : E} {U AU g D : ℕ → E} {a c : ℕ → ℂ} {b : ℕ → ℕ → ℂ}

/-- The parameter u is the initial velocity b of (23). -/
def waveIncrement (τ : ℝ) (v u : E) (U : ℕ → E) (j : ℕ) :=
  U j - v - (τ:ℂ) • ((j:ℂ) • u)

/-- Remainder (27), evaluated at the grid. D i denotes f^(i)(0). -/
def waveRemainder (τ : ℝ) (m : ℕ) (D g : ℕ → E) (j : ℕ) :=
  g j - taylorSample τ m D j

def WaveStep (k : ℕ) (τ α : ℝ) (m : ℕ) (v Av u Au : E) (D g U AU : ℕ → E)
    (a c : ℕ → ℂ) (b : ℕ → ℕ → ℂ) (j : ℕ) : Prop :=
  conv (weights k τ α) (waveIncrement τ v u U) j - AU j =
    start k a j • Av + (τ:ℂ) • (start k c j • Au) +
      conv (ordinary k τ) g j + startSample τ k m 0 b D j

theorem wave_equation (h₀ : U 0 = v) (ha₀ : AU 0 = Av) (hg : g 0 = 0)
    (step : ∀ j, 0 < j → j ≤ n → WaveStep k τ α m v Av u Au D g U AU a c b j)
    (j : ℕ) (hj : j ≤ n) :
    conv (weights k τ α) (waveIncrement τ v u U) j - waveIncrement τ Av Au AU j =
      constantSample k a Av j + velocitySample τ k c Au j +
      (conv (ordinary k τ) (taylorSample τ m D) j + startSample τ k m 0 b D j) +
      conv (ordinary k τ) (waveRemainder τ m D g) j := by
  rcases eq_or_ne j 0 with rfl|h
  · rw [conv_initial _ (by simp [waveIncrement,h₀]),conv_initial _ (taylor_zero _ _ _),
      conv_initial _ (by simp [waveRemainder,hg,taylor_zero])]
    simp [waveIncrement,ha₀,constantSample,switched,start_zero,velocitySample,starts_zero]
  · have e := step j (Nat.pos_of_ne_zero h) hj
    unfold WaveStep at e
    rw [show waveIncrement τ Av Au AU j = AU j-Av-(τ:ℂ) • ((j:ℂ) • Au) from rfl,
        ← sub_add,← sub_add,e]
    unfold waveRemainder
    rw [conv_difference]
    simp only [constantSample,switched,ite_eq_right h,add_smul,one_smul,velocitySample,smul_add]
    abel

variable [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Derivation of the four contour terms (29) from both rows
of (26), on any sector with the required inverses on its image.
Take m = k−2 and D i = f^(i)(0). The scalar symbol for the
primitive supplies the additional BDF factor in the fourth term. -/
theorem wave (h : Admissible k τ α δ R θ M Q)
    (hv : graph M v Av) (hu : graph M u Au) (hU : ∀ j ≤ n, graph M (U j) (AU j))
    (h₀ : U 0 = v) (ha₀ : AU 0 = Av) (hg : g 0 = 0) (hn : n ≤ N)
    (step : ∀ j, 0 < j → j ≤ n → WaveStep k τ α m v Av u Au D g U AU a c b j) :
    waveIncrement τ v u U n =
      integralTerm k τ α δ R θ Q n (constantTransform k a Av) +
      integralTerm k τ α δ R θ Q n (velocityTransform τ k c Au) +
      integralTerm k τ α δ R θ Q n (fun z =>
        symbol k τ z • taylorTransform τ m D z + startTransform τ k m 0 b D z) +
      integralTerm k τ α δ R θ Q n (fun z =>
        symbol k τ z • prefixSum (waveRemainder τ m D g) N z) := by
  have hw : ∀ j ≤ n, graph M (waveIncrement τ v u U j) (waveIncrement τ Av Au AU j) :=
    fun j hj => ((hU j hj).sub hv).sub ((hu.smul (j:ℂ)).smul (τ:ℂ))
  have h₁ := h.sector.constant_diff k a Av
  have h₂ := h.sector.velocity_diff k c Au
  have hd : DifferentiableOn ℂ (symbol k τ) (sheet τ δ R θ) := (symbol_diff _ _).differentiableOn
  have h₃ : DifferentiableOn ℂ (fun z => symbol k τ z • taylorTransform τ m D z +
      startTransform τ k m 0 b D z) (sheet τ δ R θ) := (hd.smul (h.sector.taylor_diff m D)).fun_add (starts_diff τ k m 0 b D _)
  have h₄ : DifferentiableOn ℂ (fun z => symbol k τ z • prefixSum (waveRemainder τ m D g) N z)
      (sheet τ δ R θ) := hd.smul (prefix_entire (waveRemainder τ m D g) N _)
  rw [← h.add h₁ h₂,← h.add (h₁.fun_add h₂) h₃,← h.add ((h₁.fun_add h₂).fun_add h₃) h₄]
  have hη := ordinary_expansion k τ n
  exact h.invert hw
    ((((constant_expansion k n a Av).add (velocity_expansion τ k n c Au)).add
      ((hη.product (taylor_expansion τ m n D)).add (starts_expansion τ k m 0 n b D))).add
      (hη.product (Expansion.truncated (waveRemainder τ m D g) hn)))
    (wave_equation h₀ ha₀ hg step) (((h₁.fun_add h₂).fun_add h₃).fun_add h₄)

#print axioms wave

end NonLocalLib.Application.H9Continue
