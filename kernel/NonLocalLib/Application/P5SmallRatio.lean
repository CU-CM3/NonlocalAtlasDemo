module

public import NonLocalLib.Application.P5Minorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# P5 · Small mass-ratio estimate for weakly null fields

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Lemma 2.8, condition (2.5). Replace the angular weight by a bounded
minorant at a fixed scale, pass to the weak limit there and then exploit
the small ratio. The kernel itself need not be locally integrable.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory

variable {d : ℕ} {ρ : ℝ → ℝ} {Ω : Set (V d)}

open RadialMoment Metric
variable {U : Set (V d)} {R D : ℝ}

open BoundedAverage
variable {w : V d → ℝ} {B : ℝ}

theorem Minorant.pointwise (hw : Minorant ρ D B w)
    (u : Lp (V d) 2 (fieldMeasure Ω)) (p : V d × V d) :
    diagonal w u p ≤ D ^ 2 * squareDensity ρ u p + 2 * mixed (projector w) u u p := by
  simp only [diagonal,squareDensity,mixed,projector,real_inner_smul_right,inner_sub_left]
  rw [norm_sub_rev p.2 p.1]
  have hh := mul_le_mul_of_nonneg_right (hw.smaller (p.1-p.2))
    (sq_nonneg (⟪u p.1,projection p⟫ - ⟪u p.2,projection p⟫))
  linarith only [hh,mul_nonneg (hw.nonneg (p.1-p.2)) (sq_nonneg ⟪u p.2,projection p⟫)]

theorem Minorant.estimate [IsFiniteMeasure (fieldMeasure Ω)] (hw : Minorant ρ D B w)
    (hΩ : MeasurableSet Ω) (hd : ∀ x ∈ U, ∀ y, ‖y-x‖ < D → y ∈ Ω)
    {u : Lp (V d) 2 (fieldMeasure Ω)} (hu : Confined U u)
    (he : Integrable (squareDensity ρ u) ((fieldMeasure Ω).prod (fieldMeasure Ω))) :
    innerMoment d ρ D / 2 * ‖u‖ ^ 2 ≤
      (d:ℝ) * (D ^ 2 * energy ρ u +
        2 * ∫ p, mixed (projector w) u u p ∂(fieldMeasure Ω).prod (fieldMeasure Ω)) := by
  refine (mul_le_mul_of_nonneg_right hw.mass (sq_nonneg _)).trans ?_
  rw [← hu.diagonal_mass hΩ hd hw.meas hw.bound hw.radial hw.integrable hw.origin hw.outside]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have ha := (hw.rows.mixed_integrable u u).const_mul (2:ℝ)
  have hb := integral_mono (diagonal_integrable hw.meas hw.bound u)
    ((he.const_mul (D^2)).add ha) (hw.pointwise u)
  simp only [Pi.add_apply] at hb
  rw [integral_add (he.const_mul (D^2)) ha,integral_const_mul,integral_const_mul] at hb
  exact hb

def smallRatio (d : ℕ) (ρ : ℝ → ℝ) :=
  Tendsto (fun D : ℝ => D ^ 2 / innerMoment d ρ D) (𝓝[>] 0) (𝓝 0)

theorem select_scale (hs : smallRatio d ρ) {a ε L : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ D, 0 < D ∧ D < a ∧
      2 * (d:ℝ) * (D ^ 2 / innerMoment d ρ D) * L < ε ^ 2 / 2 := by
  have ht := (hs.const_mul (2 * (d:ℝ))).mul_const L
  simp only [mul_zero,zero_mul] at ht
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hlt : ∀ᶠ D : ℝ in 𝓝[>] 0, D < a := nhdsWithin_le_nhds (gt_mem_nhds ha)
  obtain ⟨D,⟨hD,h₁⟩,h₂⟩ := ((hpos.and hlt).and
    (ht.eventually (gt_mem_nhds (half_pos (sq_pos_of_pos hε))))).exists
  exact ⟨D,hD,h₁,h₂⟩

theorem projected_vanish [IsFiniteMeasure (fieldMeasure Ω)] {L M : ℝ}
    (hΩ : IsOpen Ω) (hc : IsCompact (closure U)) (hi : closure U ⊆ Ω)
    (hme : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hm : LocallyIntegrable (fun z : V d => ‖z‖ ^ 2 * ρ ‖z‖) volume)
    (hs : PositiveMass d ρ) (hr : smallRatio d ρ)
    {u : ℕ → Lp (V d) 2 (fieldMeasure Ω)}
    (ha : ∀ n, Confined U (u n))
    (he : ∀ n, Integrable (squareDensity ρ (u n)) ((fieldMeasure Ω).prod (fieldMeasure Ω)))
    (hl : ∀ n, energy ρ (u n) ≤ L)
    (hn : ∀ n, ‖u n‖ ≤ M) (hw : WeakZero u) :
    Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := by
  obtain ⟨a,hapos,hsub⟩ := hc.exists_thickening_subset_open hΩ hi
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδa,hsmall⟩ := select_scale (L:=L) hr hapos hε
  have hpos := innerMoment_pos hp hm (hs δ hδ)
  obtain ⟨B,w,hw'⟩ := minorant_exists hme hp hm hpos
  have hd : ∀ x ∈ U, ∀ y, ‖y-x‖ < δ → y ∈ Ω := by
    intro x hx y hy
    exact hsub (mem_thickening_iff.mpr ⟨x,subset_closure hx,by rw [dist_eq_norm]; exact hy.trans hδa⟩)
  have ht := (hw'.rows.mixed_limit hn hw hn).const_mul (2 * (d:ℝ))
  rw [mul_zero] at ht
  have hb : 0 < innerMoment d ρ δ * ε ^ 2 / 4 := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with n hcross
  have h₁ := hw'.estimate hΩ.measurableSet hd (ha n) (he n)
  have h₂ := mul_le_mul_of_nonneg_left (hl n) (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg δ))
  field_simp at hsmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  apply lt_of_not_ge
  intro ha'
  have hbad := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le ha' 2) hpos.le
  linarith only [hbad,hsmall,hcross,h₁,h₂]

#print axioms projected_vanish

end NonLocalLib.Application.P5
