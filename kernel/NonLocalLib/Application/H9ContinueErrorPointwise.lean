module

public import NonLocalLib.Application.H9ContinueErrorKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H9 · Theorem 2.4, Lemma C.1 and Appendix E through (42)

For a discrete mode with pole order m the scalar multiplier is
τ^m F(exp(−τz)). The continuous multiplier is z^(−m). The case
m = 1, F = correctedConstant is exactly μ K, since δτ = δ/τ.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

variable {b : ℕ → ℕ → ℂ} {u c : ℕ → ℂ}

def modeEstimate (M : Submodule ℂ (E × E)) (k m : ℕ) (α θ : ℝ) (cfl : Prop) (a : ℝ)
    (F : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ R φ : ℝ, 0 < τ → 0 < R → (τ*R,φ) ∈ region θ →
    smallStep M α cfl a τ →
    ‖discreteMode M k m α τ F (point R φ) - continuousMode M m α (point R φ)‖ ≤
      C * τ^k * R^((k:ℝ)-m-α)

def resolventEstimate (M : Submodule ℂ (E × E)) (k : ℕ) (α θ : ℝ)
    (cfl : Prop) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ R φ : ℝ, 0 < τ → 0 < R → (τ*R,φ) ∈ region θ →
    smallStep M α cfl a τ →
    hasInverse M (fractional k τ α (diskPoint τ (point R φ))) ∧
    ‖response k τ α (inverseAt M) (diskPoint τ (point R φ))‖ ≤ C * R^(-α)

theorem stable_sub (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 0 < α) (ha' : α < 1) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2), Stable k α False 1 θ := by
  apply stable_exists hk hk' ha (ha'.trans (by norm_num))
  exact fun z hz hn => .inl (power_slit (bdf_closed hk hk' hz.le hn) ha ha')

theorem stable_angle (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 1 < α) (ha' : α < 2)
    (h : angleTest k α) : ∀ᶠ θ in 𝓝[>] (Real.pi/2), Stable k α False 1 θ :=
  stable_exists hk hk' (zero_lt_one.trans ha) ha'
    (h.boundary hk hk' (zero_lt_one.trans ha))

theorem stable_cfl (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 1 < α) (ha' : α < 2)
    (h : stepTest k α a) : ∃ β > a, ∀ᶠ θ in 𝓝[>] (Real.pi/2), Stable k α True β θ := by
  obtain ⟨γ,hγ,h⟩ := h
  have h' : stepTest k α (a+γ/2) :=
    ⟨γ/2,half_pos hγ,fun z hz hn hs => by linarith only [h z hz hn hs]⟩
  exact ⟨a+γ/2,lt_add_of_pos_right _ (half_pos hγ),
    stable_exists hk hk' (zero_lt_one.trans ha) ha' h'.boundary⟩

theorem Galerkin_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ (H × H)} {T : H →L[ℂ] H} (h : represents D T)
    (hs : T.toLinearMap.IsSymmetric) (hb : τ^α * numericalRadius T ≤ a) :
    smallStep D α True a τ :=
  fun _ => ⟨T,h,by rw [T.norm_eq_iSup_rayleighQuotient hs]; exact hb⟩

variable [CompleteSpace E]

theorem inequality42 (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β) :
    resolventEstimate M k α θ cfl a := by
  obtain ⟨C,hC,h₁⟩ := controlled_pair h hm ha hb
  refine ⟨C,hC,fun τ R φ ht hr hp hs => ?_⟩
  have h₂ := (h₁ _ _ _ ht hr hp hs).1
  rw [response,fractional,symbol_on_ray k ht,Real.rpow_neg hr.le,← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hr α)]
  exact h₂

theorem lemmaC1 (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 0 < α) (ha' : α < 1)
    (hm : sectorial M) (h₁₆ : atOne k (fun z => mu k u z - 1))
    (h₁₇ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k (j+1) (subMoment k j (b j))) :
    ∀ᶠ θ in 𝓝[>] (Real.pi/2),
      modeEstimate M k 1 α θ False 0 (correctedConstant k u) ∧
      ∀ j : ℕ, 1 ≤ j → j+2 ≤ k →
        modeEstimate M k (j+1) α θ False 0 (subMoment k j (b j)) := by
  filter_upwards [stable_sub hk hk' ha ha'] with θ h
  refine ⟨mode_order h hm le_rfl zero_lt_one (constant_continuous _ _) ?_,fun j hj hj' => ?_⟩
  · rwa [corrected_defect]
  · exact mode_order h hm le_rfl zero_lt_one (subMoment_continuous _ _ _)
      ((h₁₇ j hj hj').clear hk (by omega))

def waveEstimates (M : Submodule ℂ (E × E)) (k : ℕ) (α θ : ℝ) (cfl : Prop) (a : ℝ)
    (u c : ℕ → ℂ) (b : ℕ → ℕ → ℂ) : Prop :=
  resolventEstimate M k α θ cfl a ∧
  modeEstimate M k 1 α θ cfl a (correctedConstant k u) ∧
  modeEstimate M k 2 α θ cfl a (velocityMoment k c) ∧
  ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → modeEstimate M k j α θ cfl a (waveMoment k j (b j))

theorem appendixE (h : Stable k α cfl β θ) (hk : 2 ≤ k)
    (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β)
    (h₃₀ : atOne k (fun z => mu k u z - 1)) (h₃₁ : criterion k 2 (velocityMoment k c))
    (h₃₂ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k j (waveMoment k j (b j))) :
    waveEstimates M k α θ cfl a u c b := by
  refine ⟨inequality42 h hm ha hb,mode_order h hm ha hb (constant_continuous _ _) ?_,
    mode_order h hm ha hb (velocityMoment_continuous _ _) (h₃₁.clear h.order hk),fun j hj hj' => ?_⟩
  · rwa [corrected_defect]
  · exact mode_order h hm ha hb (waveMoment_continuous _ _ _)
      ((h₃₂ j hj hj').clear h.order (by omega))

#print axioms lemmaC1
#print axioms appendixE

end NonLocalLib.Application.H9Continue
