module

public import NonLocalLib.Application.H9ContinueErrorControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H9 · Continuity of both resolvent kernels along the paths
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {ξ : ℝ}

def truncatedPoints (τ θ : ℝ) : Set ℂ :=
  {z | ∃ r φ : ℝ, 0 < r ∧ (τ*r,φ) ∈ region θ ∧ point r φ = z}

def sectorPoints (θ : ℝ) : Set ℂ :=
  {z | ∃ r φ : ℝ, 0 < r ∧ |φ| ≤ θ ∧ point r φ = z}

theorem Sector.radii (g : Sector τ δ R θ) :
    τ*R = cutoffRadius 1 θ ∧ τ*δ ≤ Real.pi := by
  rw [cutoffRadius,one_mul]
  refine ⟨(eq_div_iff g.sine.ne').mpr ?_,?_⟩
  · rw [mul_assoc,g.cutoff]
  · exact (mul_le_mul_of_nonneg_left g.arc g.step.le).trans_eq g.cutoff

theorem Sector.ray_region (g : Sector τ δ R θ) (hr : δ ≤ r) (hR : r ≤ R)
    (hφ : φ = θ ∨ φ = -θ) : (τ*r,φ) ∈ region θ :=
  .inr ⟨⟨(mul_pos g.step (g.radius.trans_le hr)).le,
    (mul_le_mul_of_nonneg_left hR g.step.le).trans_eq g.radii.1⟩,hφ⟩

theorem Sector.arc_region (g : Sector τ δ R θ) (hφ : φ ∈ Icc (-θ) θ) : (τ*δ,φ) ∈ region θ :=
  .inl ⟨⟨(mul_pos g.step g.radius).le,g.radii.2⟩,hφ⟩

omit [NormedSpace ℂ E] in
theorem truncated_paths (g : Sector τ δ R θ) (hf : ContinuousOn F (truncatedPoints τ θ)) :
    onPaths F δ R θ := by
  constructor
  · intro φ hφ
    have hc : Continuous (fun r => point r φ) := by unfold point; fun_prop
    exact hf.comp hc.continuousOn fun r hr =>
      ⟨r,φ,g.radius.trans_le hr.1,g.ray_region hr.1 hr.2 hφ,rfl⟩
  · exact hf.comp (arc_cont δ).continuousOn fun φ hφ => ⟨δ,φ,g.radius,g.arc_region hφ,rfl⟩

omit [NormedSpace ℂ E] in
theorem sector_paths (g : Sector τ δ R θ) (hf : ContinuousOn F (sectorPoints θ)) :
    onWhole F δ θ := by
  constructor
  · intro φ hφ
    have hc : Continuous (fun r => point r φ) := by unfold point; fun_prop
    have hp := Real.pi_div_two_pos.trans g.angle
    have ha : |φ| ≤ θ := by rcases hφ with rfl|rfl <;> simp [abs_of_pos hp]
    exact hf.comp hc.continuousOn fun r hr => ⟨r,φ,g.radius.trans hr,ha,rfl⟩
  · exact hf.comp (arc_cont δ).continuousOn fun φ hφ => ⟨δ,φ,g.radius,abs_le.mpr hφ,rfl⟩

theorem Stable.sector_slit (h : Stable k α cfl β θ) : sectorPoints θ ⊆ slitPlane := by
  rintro _ ⟨r,φ,hr,hφ,rfl⟩
  exact (positive_slit hr _).mpr (h.direction_slit hφ)

theorem Stable.sector_power (h : Stable k α cfl β θ) {z : ℂ} (hz : z ∈ sectorPoints θ) :
    z^(α:ℂ) ∈ slitPlane := by
  rcases hz with ⟨r,φ,hr,hφ,rfl⟩
  exact (positive_power hr _ _).mpr (h.direction_power hφ)

theorem scaled_point (τ R φ : ℝ) : diskPoint τ (point R φ) = exp (-point (τ*R) φ) := by
  rw [diskPoint,neg_mul,point_scale]

theorem Stable.truncated_slit (h : Stable k α cfl β θ) (ht : 0 < τ) {z : ℂ}
    (hz : z ∈ truncatedPoints τ θ) : symbol k τ (diskPoint τ z) ∈ slitPlane := by
  rcases hz with ⟨r,φ,hr,hp,rfl⟩
  rw [symbol_on_ray k ht]
  exact (positive_slit hr _).mpr (h.normal_slit hp)

theorem disk_cont (τ : ℝ) : Continuous (diskPoint τ) := by
  unfold diskPoint
  fun_prop

theorem Stable.truncated_avoids (h : Stable k α cfl β θ) (ht : 0 < τ) :
    MapsTo (diskPoint τ) (truncatedPoints τ θ) {(1:ℂ)}ᶜ := by
  rintro _ ⟨r,φ,hr,hp,rfl⟩
  rw [scaled_point]
  exact h.image_ne hp (mul_pos ht hr)

variable [CompleteSpace E]

theorem inverse_cont (M : Submodule ℂ (E × E)) :
    ContinuousOn (inverseAt M) {z | hasInverse M z} :=
  (resolvent_holomorphic (d := id) differentiableOn_id
    (fun _ hz => hasInverse.spec (M := M) hz)).continuousOn

theorem exact_cont (h : Stable k α cfl β θ) (hm : sectorial M) (m : ℕ) :
    ContinuousOn (continuousMode M m α) (sectorPoints θ) := by
  have hs := ((reciprocal_diff m).continuousOn.mono h.sector_slit)
  exact hs.smul ((inverse_cont M).comp ((power_diff α).continuousOn.mono h.sector_slit)
    (fun _ hz => hm.slit _ (h.sector_power hz)))

theorem discrete_cont (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β)
    (ht : 0 < τ) (hs : smallStep M α cfl a τ) (m : ℕ)
    {f : ℂ → ℂ} (hf : ContinuousOn f {(1:ℂ)}ᶜ) :
    ContinuousOn (discreteMode M k m α τ f) (truncatedPoints τ θ) := by
  obtain ⟨_,_,hQ⟩ := inequality42 h hm ha hb
  have hd := ((symbol_diff k τ).continuous.comp (disk_cont τ)).continuousOn
    (s := truncatedPoints τ θ)
  have hp := (power_diff α).continuousOn.comp hd (fun _ hz => h.truncated_slit ht hz)
  have hc := hf.comp (disk_cont τ).continuousOn (h.truncated_avoids ht)
  refine (continuousOn_const.mul hc).smul ((inverse_cont M).comp hp ?_)
  rintro _ ⟨r,φ,hr,hp,rfl⟩
  exact (hQ _ _ _ ht hr hp hs).1

#print axioms discrete_cont

end NonLocalLib.Application.H9Continue
