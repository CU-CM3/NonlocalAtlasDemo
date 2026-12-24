module

public import NonLocalLib.Application.F10Exterior
import Mathlib.Tactic.Linarith

/-!
# F10 · Ordered eigenfunctions with zero exterior flux

The variational formulation is Definition 3.6. The flux is also a
pointwise equality outside the closure, by choosing the exterior values.
No pointwise interior regularity is inferred from the weak equation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F10Spectrum

open MeasureTheory Set Filter Metric Topology NonLocalLib.Application.F5
open NonLocalLib.Application.F10Graph NonLocalLib.Application.F10Poincare NonLocalLib.Application.F10Density
open NonLocalLib.Application.F10Edges NonLocalLib.Application.F10Load
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {Ω : Set (Space n)} {s c : ℝ} {f v : Space n → ℝ}
    {U V : space Ω s}

local notation "R" => Space n
local notation "X" => Lp ℝ 2 (volume : Measure R)

theorem pairing (ho : MeasurableSet Ω) (hf : represents Ω s U.val f) {w : X}
    (hw : ⇑w =ᵐ[volume] Ω.indicator v) :
    ⟪state Ω s U,w⟫ = ∫ x in Ω, f x * v x := by
  rw [L2.inner_def, ← integral_indicator ho]
  refine integral_congr_ae ?_
  filter_upwards [hf.2.1,hw] with x hx hy
  change state Ω s U x = _ at hx
  rw [Real.inner_apply,hx,hy]
  by_cases h : x ∈ Ω <;> simp [h]

theorem to_weak (ho : MeasurableSet Ω) {a : ℝ} (hf : represents Ω s U.val f)
    (he : ∀ V, form Ω s c U V = a * ⟪state Ω s U,state Ω s V⟫) :
    weak Ω s c (fun x => a*f x) (fun _ => 0) f := by
  refine ⟨admissible_rep hf,fun v hv => ?_⟩
  obtain ⟨V,hV⟩ := lift hv.1
  rw [← form_eq hf hV,he,pairing (w := state Ω s V) ho hf hV.2.1,source,← integral_const_mul]
  simp [mul_assoc]

-- claim: F10-t3-11@2
/-- Definition 3.6 and Theorem 3.11, pp. 389 and 395–397.
The first index is 0. The pointwise flux is specified on the open
exterior only. Interior modes solve the equation in the weak sense. -/
theorem spectrum [NeZero n] (hs : 0 < s) (h1 : s < 1) (hc : 0 < c) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ (l : ℕ → ℝ) (u : ℕ → R → ℝ),
      l 0 = 0 ∧ 0 < l 1 ∧ Monotone l ∧ (∀ i, 0 ≤ l i) ∧
      (∀ i, weak Ω s c (fun x => l i * u i x) (fun _ => 0) (u i)) ∧
      (∀ i y, y ∉ closure Ω →
        IntegrableOn (fun x => kernel s (x,y) * (u i y-u i x)) Ω ∧ flux Ω s (u i) y = 0) ∧
      (∀ i, 0 < ∫ x in Ω, u i x ^ 2) ∧
      (∀ i j, i ≠ j → (∫ x in Ω, u i x * u j x) = 0) ∧
      (∀ w : R → ℝ, MemLp w 2 (volume.restrict Ω) →
        (∀ i, (∫ x in Ω, u i x * w x) = 0) → w =ᵐ[volume.restrict Ω] 0) := by
  have hm := ho.measurableSet
  obtain ⟨l,U,h0,hp,hl,hn,hnz,he,hort,hd⟩ := F10Modes.modes hs h1 hc ho hb hne
  have hz (i : ℕ) (V : space Ω s) (hv : state Ω s V = 0) : form Ω s c (U i) V = 0 := by
    rw [he,hv,inner_zero_right,mul_zero]
  choose u hu hf using fun i => F10Exterior.exterior hs h1 hc ho hb hne (U i) (hz i)
  refine ⟨l,u,h0,hp,hl,hn,fun i => to_weak hm (hu i) (he i),hf,?_,?_,?_⟩
  · intro i
    have h : 0 < ‖state Ω s (U i)‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (hnz i))
    rw [← real_inner_self_eq_norm_sq,pairing (w := state Ω s (U i)) hm (hu i) (hu i).2.1] at h
    simpa only [sq] using h
  · intro i j hij
    exact (pairing hm (hu i) (hu j).2.1).symm.trans (hort i j hij)
  intro w hw h
  have hw' := (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hw
  let W := hw'.toLp _
  have hW : ⇑W =ᵐ[volume] Ω.indicator w := hw'.coeFn_toLp
  have supp : Supported Ω W := by
    filter_upwards [hW] with x hx
    exact fun h => hx.trans (indicator_of_notMem h _)
  have hzero := hd W supp (fun i => (pairing hm (hu i) hW).trans (h i))
  have heq : ⇑W =ᵐ[volume] 0 := by rw [hzero]; exact Lp.coeFn_zero _ _ _
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae (hW.symm.trans heq)] with x hx he'
  exact (indicator_of_mem hx _).symm.trans he'

#print axioms spectrum

end NonLocalLib.Application.F10Spectrum
