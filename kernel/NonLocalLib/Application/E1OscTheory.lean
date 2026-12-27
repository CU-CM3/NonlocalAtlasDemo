module

public import NonLocalLib.Application.E1OscGamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · The homogeneous exponent and the prescribed source integrability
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

variable {Q : ℝ≥0∞}

structure Theory (μ : Measure E) (p σ : ℝ) (Q : ℝ≥0∞) (θ α C M : ℝ) : Prop where
  family : Family μ p σ 1 θ α C
  allowed : Allowed (dim E) σ Q
  forcing : Step μ p σ 1 θ α (reciprocal Q) M

theorem theory (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : 0 < σ) (hs' : σ < p) :
    ∃ θ α C : ℝ, Family μ p σ 1 θ α C ∧ ∀ Q, Allowed (dim E) σ Q →
      ∃ M : ℝ, Theory μ p σ Q θ α C M := by
  obtain ⟨θ,α,C,h⟩ := choose_family μ hp hs hs' zero_le_one
  refine ⟨θ,α,C,h,?_⟩
  intro Q hq
  obtain ⟨hq',hg⟩ := hq.bounds dim_pos hs
  obtain ⟨M,_,hM⟩ := h.rates (reciprocal Q) (reciprocal_pos _) (reciprocal_le hq') hg
  exact ⟨_,h,hq,hM⟩

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem Theory.rates (hc : Theory μ p σ Q θ α C M)
    (hγ : Gamma (dim E) σ p (reciprocal Q) γ) :
    0 < beta (dim E) p α γ ∧ beta (dim E) p α γ ≤ α ∧
      beta (dim E) p α γ * (p-1) ≤ σ-dim E*reciprocal Q :=
  beta_range hc.family.exp dim_pos (hc.allowed.bounds dim_pos hc.family.order).2
    hc.family.power hγ

omit [BorelSpace E] in
theorem Theory.source (hc : Theory μ p σ Q θ α C M)
    (hu : LocalWeak μ Ω p (dim E+σ) Q f u)
    (hR : 0 < R) (hi : closedBall o R ⊆ Ω) :
    Source (μ.restrict (ball o R)) (reciprocal Q) (normOn μ f o R Q) f := by
  let _ := finite_ball μ o R
  exact source_of_lp (hc.allowed.bounds dim_pos hc.family.order).1 (hu.data o R hR hi)

theorem Theory.shrinks (hc : Theory μ p σ Q θ α C M)
    (hγ : Gamma (dim E) σ p (reciprocal Q) γ)
    (hu : LocalWeak μ Ω p (dim E+σ) Q f u) (hΩ : IsOpen Ω) :
    Shrinks μ Ω u := by
  intro o ho ε he
  obtain ⟨R,hR,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds ho)
  have h := hc.family
  have hs := hu.inner (add_nonneg dim_pos.le h.order.le) hR hi
  have ht := hu.bounded h.exp h.order h.upper hc.allowed hΩ hR hi
  have hf := hc.source hu hR hi
  obtain ⟨hβ,hβ',hg⟩ := hc.rates hγ
  obtain ⟨H,hH,hn,hT,hF⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (normOn μ u o R ∞)).and
    ((eventually_ge_atTop (tailSize μ p σ u o R)).and
    ((tendsto_rpow_atTop (sub_pos.mpr h.exp)).eventually (eventually_ge_atTop
      (M*R^(σ-dim E*reciprocal Q)*normOn μ f o R Q)))))).exists
  have hB : Band μ p σ u o R H := by
    refine ⟨ht.2.mono (fun _ hx => hx.trans hn),?_⟩
    rw [← tail_power h.exp hR]
    exact (rpow_le_rpow (tail_nn _ _ _ _ _ hR) hT (sub_nonneg.mpr h.exp.le)).trans
      (le_mul_of_one_le_left (by positivity) (allowance_ge _ _ _))
  exact hc.forcing.small_range h.exp h.order h.upper h.pos h.contraction hβ' hg hs
    (Subset.refl _) hR hH hB hf hF hβ he

end NonLocalLib.Application.E1.Osc
