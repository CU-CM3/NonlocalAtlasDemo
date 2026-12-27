module

public import NonLocalLib.Application.E1OscUniformHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Hölder continuity on every compactly contained subball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

theorem Step.estimate (hc : Step μ p σ L θ α b M)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p) (hθ : 0 < θ) (hθ' : θ < 1)
    (hβ : 0 < β) (hβ' : β ≤ α) (hγ : β*(p-1) ≤ σ-dim E*b)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hin : ball o R ⊆ Ω)
    (hg : 0 < g) (hD : 0 < D)
    (hK : 1 ≤ K) (hk : expense μ p σ R g ≤ K^(p-1)) (hf' : M*g^(σ-dim E*b) ≤ K^(p-1))
    (ht : ∀ᵐ y ∂μ.restrict (ball o R), |u y| ≤ D)
    (hT : tailSize μ p σ u o R ≤ D) (hf : Source (μ.restrict (ball o R)) b F f)
    (hF : F ≤ D^(p-1)) :
    HolderOn (precise μ u) (ball o (R-g)) β (slope θ β g*(K*D)) := by
  have hK' := zero_lt_one.trans_le hK
  exact hc.holder hp hs hs' hθ hθ' hβ hβ' hγ hu hin hg (mul_pos hK' hD)
    (fun _ hx => band_at hp hs hs' hg hx hu.tail hK hk hD ht hT) hf
    ((mul_le_mul hf' hF hf.nonneg (by positivity)).trans_eq (mul_rpow hK'.le hD.le).symm)

theorem Family.local_at (hc : Family μ p σ L θ α C)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hin : ball o (2*R) ⊆ Ω) (hR : 0 < R) :
    ∃ K > (0:ℝ), HolderOn (precise μ u) (ball o (R/2)) α K := by
  obtain ⟨M,hM,h⟩ := hc.zero
  obtain ⟨H,hH,hB⟩ := hc.exists_band hu hin hR
  obtain ⟨K,hK,hk,hf⟩ := large_factor μ hc.exp σ R (R/2) 0 M
  let D := H+tailSize μ p σ u o R
  have hd : 0 < D := add_pos_of_pos_of_nonneg hH (tail_nn _ _ _ _ _ hR)
  have hK' := zero_lt_one.trans_le hK
  have hi : ball o R ⊆ Ω := (ball_subset_ball (by linarith : R ≤ 2*R)).trans hin
  have ht : ∀ᵐ y ∂μ.restrict (ball o R), |u y| ≤ D :=
    hB.near.mono fun y hy => hy.trans (le_add_of_nonneg_right (tail_nn _ _ _ _ _ hR))
  have h' := h.estimate hc.exp hc.order hc.upper hc.pos hc.contraction hc.power le_rfl
    (hom_rate hc.exp hc.cap hc.power) hu hi (half_pos hR) hd hK hk hf ht
    (le_add_of_nonneg_left hH.le) (null_source _ _) (by positivity)
  rw [show R-R/2 = R/2 by ring] at h'
  exact ⟨_,mul_pos (slope_pos hc.pos (half_pos hR) _) (mul_pos hK' hd),h'⟩

def Around (μ : Measure E) (Ω : Set E) (p σ L : ℝ) (u : E → ℝ) :=
  ∀ x ∈ Ω, ∃ R > (0:ℝ), ∃ (B : Set E) (K : E → E → ℝ), ball x (2*R) ⊆ B ∧
    Solution μ B p (dim E+σ) L K 0 u

theorem Family.representative (hc : Family μ p σ L θ α C) (hu : Around μ Ω p σ L u) :
    precise μ u =ᵐ[μ.restrict Ω] u ∧ ContinuousOn (precise μ u) Ω ∧ Interior Ω (precise μ u) α := by
  have h : Shrinks μ Ω u := by
    intro x hx ε he
    obtain ⟨R,hR,B,K,hb,hs⟩ := hu x hx
    exact hc.at_point hs hb hR he
  refine ⟨h.equal,h.continuous,?_⟩
  intro x hx
  obtain ⟨R,hR,B,K,hb,hs⟩ := hu x hx
  exact ⟨R/2,half_pos hR,hc.local_at hs hb hR⟩

#print axioms Family.representative

end NonLocalLib.Application.E1.Osc
