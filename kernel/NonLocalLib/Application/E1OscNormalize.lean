module

public import NonLocalLib.Application.E1OscWhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Homogeneous weak formulation with ellipticity contrast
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

theorem normalize (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hl : 0 < l) (hL : l ≤ L)
    (hu : Space μ p (dim E+σ) u)
    (hw : Weak μ Ω p (dim E+σ) K₀ u)
    (hm : Measurable (fun z : E × E => K₀ z.1 z.2))
    (hn : ∀ x y, 0 ≤ K₀ x y)
    (hb : ∀ᵐ z ∂μ.prod μ, l ≤ K₀ z.1 z.2 * ‖z.1-z.2‖^(dim E+σ) ∧
      K₀ z.1 z.2 * ‖z.1-z.2‖^(dim E+σ) ≤ L) :
    Solution μ Ω p (dim E+σ) (L/l) (fun x y => K₀ x y/l) 0 u := by
  have ha : 0 < dim E+σ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hs
  have hk : Upper μ (dim E+σ) L K₀ :=
    ⟨hl.le.trans hL,hm,hn,hb.mono fun _ h => (E1Interior.compare hl ha h).2⟩
  have hg : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  refine ⟨(one_le_div hl).mpr hL,?_,measurable_const,hu.measurable,
    fun _ _ _ => localize hu _,whole_tail hu hp ha.le hg,?_⟩
  · filter_upwards [hb] with z hz
    obtain ⟨h₁,h₂⟩ := E1Interior.compare hl ha hz
    unfold shell
    rw [le_div_iff₀ hl,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hl]
    exact ⟨by rwa [mul_comm],h₂⟩
  intro η hη hc hi hn'
  have hh : test (fun x y => K₀ x y / l) (gradient p u) η =
      fun z => test K₀ (gradient p u) η z / l := by
    funext z
    unfold test
    ring
  rw [hh,integral_div,hw η hη hc hi hn']
  exact ⟨(test_int hp hu hη hk hu.measurable (fun _ _ => rfl)).div_const l,by simp⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem around_of_open (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hΩ : IsOpen Ω) : Around μ Ω p σ L u := by
  intro x hx
  obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp hΩ x hx
  exact ⟨r/2,half_pos hr,Ω,K₀,by rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)],hu⟩

end NonLocalLib.Application.E1.Osc
