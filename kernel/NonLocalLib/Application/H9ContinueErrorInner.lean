module

public import NonLocalLib.Application.H9ContinueErrorOperator
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · A uniform slit-plane estimate for the inner part of the contour

The compact family contains both continuous and discrete directions.
In the CFL case the only discarded discrete points are those already
beyond the threshold β, where the exterior bound applies instead.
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


def innerRegion (k : ℕ) (α : ℝ) (cfl : Prop) (β θ : ℝ) :=
  region θ ∩ {p : ℝ × ℝ | cfl → ‖discrete k (point p.1 p.2)‖^α ≤ β}

def innerValues (k : ℕ) (α : ℝ) (cfl : Prop) (β θ : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => normal k p.1 p.2) '' innerRegion k α cfl β θ ∪ direction '' Icc (-θ) θ

theorem inner_compact (k : ℕ) (ha : 0 < α) (cfl : Prop) (β θ : ℝ) :
    IsCompact (innerRegion k α cfl β θ) := by
  have hd : Continuous fun p : ℝ × ℝ => discrete k (point p.1 p.2) := by
    have h := bdf_continuous k
    unfold discrete point direction
    fun_prop
  apply (region_compact θ).inter_right
  by_cases h : cfl
  · simp only [h,true_implies]
    exact isClosed_le ((Real.continuous_rpow_const ha.le).comp hd.norm) continuous_const
  · simp [h]

theorem inner_values_compact (k : ℕ) (ha : 0 < α) (cfl : Prop) (β θ : ℝ) :
    IsCompact (innerValues k α cfl β θ) :=
  ((inner_compact k ha cfl β θ).image (normal_continuous k)).union
    (isCompact_Icc.image (by unfold direction; fun_prop))

theorem inner_values_subset (k : ℕ) (α : ℝ) (cfl : Prop) (β θ : ℝ) :
    innerValues k α cfl β θ ⊆ values k θ := by
  rintro _ (⟨p,hp,rfl⟩|h)
  · exact .inl ⟨p,hp.1,rfl⟩
  · exact .inr h

theorem Stable.inner_slit (h : Stable k α cfl β θ) (z : ℂ) (hz : z ∈ innerValues k α cfl β θ) :
    z^(α:ℂ) ∈ slitPlane := by
  rcases hz with ⟨⟨r,φ⟩,hp,rfl⟩|⟨φ,hφ,rfl⟩
  · rcases h.normal_power (r := r) (φ := φ) hp.1 with e|⟨hc,hbad⟩
    · exact e
    · exact (hbad.not_ge (hp.2 hc)).elim
  · exact h.direction_power (abs_le.mpr hφ)

theorem inner_bound (h : Stable k α cfl β θ) (hm : sectorial M) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ innerValues k α cfl β θ, ∀ R : ℝ, 0 < R →
      hasInverse M (((R:ℂ)*z)^(α:ℂ)) ∧
        ‖inverseAt M (((R:ℂ)*z)^(α:ℂ))‖ * ‖((R:ℂ)*z)^(α:ℂ)‖ ≤ C := by
  have hc := inner_values_compact k h.pos cfl β θ
  have hd := (power_diff α).continuousOn.mono ((inner_values_subset k α cfl β θ).trans h.values_slit)
  have hs : (fun z : ℂ => z^(α:ℂ)) '' innerValues k α cfl β θ ⊆ slitPlane := by
    rintro _ ⟨z,hz,rfl⟩
    exact h.inner_slit z hz
  obtain ⟨C,hp,hC⟩ := hm.compact (hc.image_of_continuousOn hd) hs
  refine ⟨C,hp,fun z hz R hr => ?_⟩
  rw [ofReal_mul_cpow hr.le,← ofReal_cpow hr.le]
  exact hC _ (mem_image_of_mem _ hz) _ (Real.rpow_pos_of_pos hr _)

/-- All steps obeying a fixed CFL bound τ^α r(A) ≤ a. No
restriction is made in the angle branch. -/
def smallStep (M : Submodule ℂ (E × E)) (α : ℝ) (cfl : Prop) (a τ : ℝ) : Prop :=
  cfl → ∃ A : E →L[ℂ] E, represents M A ∧ τ^α * ‖A‖ ≤ a

theorem region_scale (k : ℕ) (α : ℝ) (ht : 0 < τ) (R φ : ℝ) :
    τ^α * ‖((R:ℂ) * normal k (τ*R) φ)^(α:ℂ)‖ = ‖discrete k (point (τ*R) φ)‖^α := by
  rw [norm_cpow_real,← Real.mul_rpow ht.le (norm_nonneg _),← normal_eq,ofReal_mul,mul_assoc,
    Complex.norm_mul (τ:ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]

theorem exterior_bound [CompleteSpace E] (ha : 0 ≤ a) (hb : a < β)
    (ht : 0 < τ) (hm : smallStep M α cfl a τ)
    (hc : cfl) (hβ : β < ‖discrete k (point (τ*R) φ)‖^α) :
    let s := ((R:ℂ) * normal k (τ*R) φ)^(α:ℂ)
    hasInverse M s ∧ ‖inverseAt M s‖ * ‖s‖ ≤ (1-a/β)⁻¹ := by
  obtain ⟨A,hA,hτ⟩ := hm hc
  have hp := ha.trans_lt hb
  have hg := Real.rpow_pos_of_pos ht α
  rw [← region_scale k α ht] at hβ
  dsimp only
  apply hA.bound _ ((div_lt_one hp).mpr hb)
  · apply (mul_le_mul_iff_right₀ hg).mp
    refine hτ.trans ?_
    rw [mul_left_comm]
    exact (div_mul_cancel₀ a hp.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hβ.le (div_nonneg ha hp.le))
  · intro he
    rw [he,norm_zero,mul_zero] at hβ
    exact hp.not_ge hβ.le

#print axioms exterior_bound

end NonLocalLib.Application.H9Continue
