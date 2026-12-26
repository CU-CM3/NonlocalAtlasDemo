module

public import NonLocalLib.Application.F5StationaryCoordinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, a uniform estimate for the cofactor on the unit sphere
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

variable {K : Set (Space n)}

def divPlane (b : OrthonormalBasis (Fin n) ℝ X) (U : X → X) (x v : X) :=
  div b U x - ⟪v,fderiv ℝ U x v⟫

namespace Realization

variable (h : Realization b Ω K U)

def growth (t : ℝ) (x v : X) := 2*⟪v,h.A t x v⟫ + t*‖h.A t x v‖^2

theorem growth_zero (hv : ‖v‖ = 1) (x : X) :
    h.growth 0 x v = 2 * divPlane b U x v := by
  simp [growth,h.first,inner_sub_right,real_inner_smul_right,
    hv,divPlane]

theorem uniform (hk : IsCompact K) (hc : Continuous f)
    (hh : ∀ x v, ‖v‖ = 1 → divPlane b U x v ≤ f x) (hd : 0 < δ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ K ×ˢ sphere (0:X) 1,
      h.growth t z.1 z.2 < 2*(f z.1 + δ) := by
  apply (hk.prod (isCompact_sphere _ _)).eventually_forall_of_forall_eventually
  rintro ⟨x,v⟩ ⟨_,hv⟩
  have hv' : ‖v‖ = 1 := by simpa using hv
  have hm := h.rem
  have h₁ : Continuous (fun z : ℝ × X × X => h.growth z.1 z.2.1 z.2.2) :=
    (continuous_const.mul (continuous_snd.snd.inner hm)).add (continuous_fst.mul (hm.norm.pow _))
  have h₂ : Continuous (fun z : ℝ × X × X => 2*(f z.2.1 + δ)) :=
    continuous_const.mul ((hc.comp continuous_snd.fst).add continuous_const)
  apply h₁.continuousAt.eventually_lt h₂.continuousAt
  change h.growth 0 x v < 2*(f x + δ)
  rw [h.growth_zero hv']
  linarith [hh x v hv']

theorem unit_bound (ht : 0 ≤ t) (hv : ‖v‖ = 1)
    (hg : h.growth t x v ≤ 2*(f x + δ)) :
    ‖drift h.A t x v‖ ≤ 1 + t*(f x + δ) := by
  have he : ‖drift h.A t x v‖^2 = 1 + t*h.growth t x v := by
    rw [drift,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht,hv,growth]
    ring
  linarith [mul_le_mul_of_nonneg_left hg ht,sq_nonneg (‖drift h.A t x v‖-1)]

theorem norm_bound [NeZero n] (hk : IsCompact K) (hc : Continuous f)
    (hh : ∀ x v, ‖v‖ = 1 → divPlane b U x v ≤ f x) (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x v, ‖v‖ ≤ 1 → ‖drift h.A t x v‖ ≤ 1 + t*(f x + δ) := by
  filter_upwards [self_mem_nhdsWithin,
    (h.uniform hk hc hh hd).filter_mono nhdsWithin_le_nhds] with t ht hg
  have ht' : 0 < t := ht
  intro x v hv
  obtain ⟨w,hw,he⟩ : ∃ w : X, ‖w‖ = 1 ∧ v = ‖v‖ • w := by
    by_cases hz : v = 0
    · exact ⟨b ⟨0,NeZero.pos n⟩,b.norm_eq_one _,by simp [hz]⟩
    have hp := norm_pos_iff.mpr hz
    exact ⟨‖v‖⁻¹ • v,by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'],
      (smul_inv_smul₀ hp.ne' _).symm⟩
  have hgw : h.growth t x w ≤ 2*(f x + δ) := by
    by_cases hx : x ∈ K
    · exact (hg (x,w) ⟨hx,by simpa using hw⟩).le
    have heq := h.growth_zero hw x
    simp [growth,h.away _ _ _ hx] at heq ⊢
    linarith [hh x w hw]
  calc
    ‖drift h.A t x v‖ = ‖drift h.A t x (‖v‖ • w)‖ :=
      congrArg (fun z => ‖drift h.A t x z‖) he
    _ ≤ ‖drift h.A t x w‖ := by
      rw [h.scaled,norm_smul_of_nonneg (norm_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) hv
    _ ≤ _ := h.unit_bound ht'.le hw hgw

end Realization

theorem Approx.stationary [NeZero n] (m : Approx b Ω E) (he : MeasurableSet E)
    (hk : IsCompact K) (hs : K ⊆ Ω) (hu : ContDiff ℝ 2 U) (hsub : tsupport U ⊆ K)
    (hf : WeightFn f) (hh : ∀ x v, ‖v‖ = 1 → divPlane b U x v ≤ f x) :
    0 ≤ m.area f := by
  obtain ⟨h⟩ := realize b hk hs hu hsub
  have hpos (δ : ℝ) (hδ : 0 < δ) : 0 ≤ m.area f + δ*m.total := by
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht',heq,hb⟩ := (ht.and ((h.law.filter_mono nhdsWithin_le_nhds).and
      (h.norm_bound hk hf.smooth.continuous hh hδ))).exists
    have hg := hf.add (weight_const n δ)
    have hle := heq.apply m he hk hs ((weight_const n 1).add (hg.scale t)) hb
    rw [m.area_add (weight_const n 1) (hg.scale t),m.area_const,m.area_scale hg,
      m.area_add hf (weight_const n δ),m.area_const] at hle
    exact nonneg_of_mul_nonneg_right (by linarith) ht'
  have hl : Tendsto (fun δ => m.area f + δ*m.total) (𝓝[>] 0) (𝓝 (m.area f + 0*m.total)) :=
    (show Continuous (fun δ => m.area f + δ*m.total) by fun_prop).continuousAt.continuousWithinAt
  have hp := ge_of_tendsto hl (show ∀ᶠ δ in 𝓝[>] 0, 0 ≤ m.area f + δ*m.total by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hpos δ hδ)
  simpa using hp

#print axioms Approx.stationary

end NonLocalLib.Application.F5.ClassicalArea
