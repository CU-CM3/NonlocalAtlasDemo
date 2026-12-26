module

public import NonLocalLib.Application.H9ContinueCompact
public import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H9 · From the unit-circle test in Condition 3.1 to the full disc

A smallest forbidden contact cannot be interior. Holomorphic open
mapping would give a smaller contact on the same ray. Compactness
in the direction of 1−ζ prevents the minimizer from escaping to 1.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k : ℕ} {α β ρ τ δ R θ s : ℝ} {z u : ℂ} {cfl : Prop}

theorem smaller_contact {D : Set ℂ} (hD : IsOpen D) (hz : z ∈ D) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (r:ℂ)*z ∈ D := by
  have hc : Continuous fun r : ℝ => (r:ℂ)*z := by fun_prop
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 ∧ (r:ℂ)*z ∈ D := by
    have h1 : ∀ᶠ r : ℝ in 𝓝 1, (r:ℂ)*z ∈ D :=
      (hc.tendsto 1).eventually (hD.eventually_mem (by simpa using hz))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
      self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds] with r hr hr' hh
    exact ⟨hr,hr',hh⟩
  exact he.exists

theorem lift_contact (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 0 < α) (ha' : α < 2)
    (hz : ‖z‖ < 1) (hf : ¬ safe k α cfl β z) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ ¬ safe k α cfl β w ∧ ‖bdf k w‖^α < ‖bdf k z‖^α := by
  let G : ℂ → ℂ := fun z => (bdf k z)^(α:ℂ)
  have hG : DifferentiableOn ℂ G disc := by
    have e : bdf k = symbol k 1 := by funext x; simp [symbol]
    unfold G
    rw [e]
    exact (symbol_diff _ _).differentiableOn.cpow_const (symbol_disc hk hk' zero_lt_one)
  have hz' : z ∈ disc := by simpa [disc] using hz
  have hs : G z ∉ slitPlane := fun h => hf (.inl h)
  have hD : IsOpen (G '' disc) := by
    rcases (hG.analyticOnNhd disc_open).is_constant_or_isOpen
        disc_convex.isPreconnected with ⟨c,hc⟩|ho
    · have hp : 0 < (bdf k 0).re := by simpa using bdf_real hk zero_lt_one
      have hn : bdf k 0 ≠ 0 := fun hh => by simp [hh] at hp
      exact (hs (by rw [hc _ hz',← hc 0 (by simp [disc])]
                    exact power_right hn hp.le ha ha')).elim
    · exact ho _ (Subset.refl _) disc_open
  obtain ⟨r,hr,hr',w,hw,he⟩ := smaller_contact hD ⟨z,hz',rfl⟩
  have hp : 0 < ‖G z‖ := norm_pos_iff.mpr (cpow_ne_zero_iff.mpr (.inl
    (slitPlane_ne_zero (bdf_closed hk hk' hz.le (fun e : z = 1 => disc_ne_one hz' (sub_eq_zero.mpr e.symm))))))
  have hl : ‖bdf k w‖^α < ‖bdf k z‖^α := by
    rw [← norm_cpow_real,← norm_cpow_real]
    change ‖G w‖ < ‖G z‖
    rw [he,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_left hp hr'
  refine ⟨w,by simpa [disc] using hw,?_,hl⟩
  rintro (h|⟨h,h'⟩)
  · change G w ∈ slitPlane at h
    rw [he,positive_slit hr] at h
    exact hs h
  · exact hf (.inr ⟨h,h'.trans hl⟩)

def candidates (k : ℕ) (α : ℝ) (cfl : Prop) (β : ℝ) :=
  bad k α cfl β ∩ {x : ℂ × ℂ | ‖x.1‖ ≤ 1 ∧ 0 ≤ x.2.re}

theorem compact_candidates (k : ℕ) (ha : 0 < α) (cfl : Prop) (β : ℝ) :
    IsCompact (candidates k α cfl β) := by
  have hc : IsClosed {x : ℂ × ℂ | ‖x.1‖ ≤ 1 ∧ 0 ≤ x.2.re} :=
    (isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp continuous_snd))
  exact (bad_compact k ha cfl β).inter_right hc

theorem candidate_intro (hk : 1 ≤ k) (hk' : k ≤ 6)
    (hz : ‖z‖ ≤ 1) (hn : z ≠ 1) (hf : ¬ safe k α cfl β z) :
    (z,radialUnit z) ∈ candidates k α cfl β := by
  have he := safePair_iff (α := α) (β := β) (cfl := cfl)
    hn (bdf_closed hk hk' hz hn) (direction_eq hn)
  exact ⟨⟨show ‖z‖ ≤ 2 by linarith,⟨direction_norm hn,direction_eq hn⟩,
    fun e => hf (he.mp e)⟩,hz,direction_right hz hn⟩

theorem candidate_elim (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 0 < α) (ha' : α < 2)
    (ht : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → safe k α cfl β z)
    (hy : (z,u) ∈ candidates k α cfl β) :
    ‖z‖ < 1 ∧ ¬ safe k α cfl β z := by
  have hy₁ : ‖z‖ ≤ 1 := hy.2.1
  have hy₂ : z ≠ 1 := by
    intro he
    subst z
    exact hy.1.2.2 (safePair_at_one hk ha ha' hy.1.2.1.1 hy.2.2)
  have hf := safePair_iff (α := α) (β := β) (cfl := cfl) (u := u)
    hy₂ (bdf_closed hk hk' hy₁ hy₂) hy.1.2.1.2
  have hy₃ : ¬ safe k α cfl β z := fun hh => hy.1.2.2 (hf.mpr hh)
  exact ⟨hy₁.lt_of_ne (fun he => hy₃ (ht _ he hy₂)),hy₃⟩

theorem safe_disc (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 0 < α) (ha' : α < 2)
    (ht : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → safe k α cfl β z)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (hn : z ≠ 1) : safe k α cfl β z := by
  by_contra h
  have hf : Continuous (fun x : ℂ × ℂ => ‖bdf k x.1‖^α) :=
    (Real.continuous_rpow_const ha.le).comp ((bdf_continuous k).comp continuous_fst).norm
  obtain ⟨⟨y,u⟩,hy,hmin⟩ := (compact_candidates k ha cfl β).exists_isMinOn
    ⟨(z,radialUnit z),candidate_intro hk hk' hz hn h⟩ hf.continuousOn
  obtain ⟨he,h₁⟩ := candidate_elim hk hk' ha ha' ht hy
  obtain ⟨w,hw,hh,hl⟩ := lift_contact hk hk' ha ha' he h₁
  have hw' : w ≠ 1 := fun heq => by simp [heq] at hw
  have hm : ∀ ⦃x : ℂ × ℂ⦄, x ∈ candidates k α cfl β → ‖bdf k y‖^α ≤ ‖bdf k x.1‖^α := hmin
  have hl' := @hm (w,radialUnit w) (candidate_intro hk hk' hw.le hw' hh)
  exact hl.not_ge hl'

#print axioms safe_disc

end NonLocalLib.Application.H9Continue
