module

public import NonLocalLib.Application.G8Chain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The maximum principle for the constrained minimizers

Calder and Slepčev, arXiv:1810.04351v2, (44), PDF p. 13.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {Ω : Set E} {γ ρ : E → ℝ}
  {ι : Type*} {p : ι → E} {g : ι → ℝ} {r : ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m

namespace Scale
variable (W : Scale μ Ω)

omit [BorelSpace E] in
theorem contracted [IsFiniteMeasure (μ.restrict Ω)] (x : W.graph) (l h : ℝ) :
    (Saturation.clip l h x.val.1, Saturation.scale l h x.val.1 x.val.2) ∈ W.graph := by
  let u := x.val.1
  let G := x.val.2
  have he : W.gradient (Saturation.scale l h u G) = Saturation.scale l h u (W.gradient G) := by
    apply Lp.ext
    filter_upwards [W.coe (Saturation.scale l h u G),W.coe G,
      Saturation.coe_scale l h u G,Saturation.coe_scale l h u (W.gradient G)] with z ha hb hc hd
    rw [ha,hc,hd,hb,map_smul,smul_comm]
  change (Saturation.clip l h u,W.gradient (Saturation.scale l h u G)) ∈ hPairs m
  rw [he]
  exact Saturation.chain l h (v := u) (G := W.gradient G) x.property

omit [BorelSpace E] in
theorem contract_cost (x : W.graph) (l h : ℝ) :
    ‖Saturation.scale l h x.val.1 x.val.2‖ ≤ ‖x.val.2‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Saturation.coe_scale l h x.val.1 x.val.2] with z hz
  rw [hz]
  exact Saturation.scale_norm _ _ _ _

variable [Nontrivial E] [μ.IsAddHaarMeasure] [Nonempty ι]

theorem bound_fixed (d : Region Ω) (Z : ∀ i, W.Site (p i)) {l h : ℝ}
    (hl : l ≤ h) (hg : ∀ i, g i ∈ Icc l h)
    (hr : 0 < r) (x : W.graph) (hm : HoleMinimum W p g r x) :
    ∀ᵐ z ∂m, x.val.1 z ∈ Icc l h := by
  let _ : IsFiniteMeasure (μ.restrict Ω) :=
    isFiniteMeasure_restrict.mpr d.bounded.measure_lt_top.ne
  let y : W.graph := ⟨_,W.contracted x l h⟩
  have hy : y ∈ W.fixed p g r := by
    intro i
    filter_upwards [Saturation.coe_clip l h x.val.1, hm.1 i] with z he hv
    intro hz
    change Saturation.clip l h x.val.1 z = _
    rw [he,hv hz]
    exact (Saturation.fixed_iff l h _ hl).mpr (hg i)
  have hc : W.cost y ≤ W.cost x := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (W.contract_cost x l h) 2) (by norm_num)
  have he : y = x := (W.minimum_fixed d Z hr ⟨x,hm.1⟩).unique
    ⟨hy,fun v hv => hc.trans (hm.2 v hv)⟩ hm
  have hv : ⇑y.val.1 =ᵐ[m] (fun z => Saturation.clamp l h (x.val.1 z)) :=
    Saturation.coe_clip l h x.val.1
  rw [he] at hv
  exact hv.mono fun _ h' => (Saturation.fixed_iff l h _ hl).mp h'.symm

end Scale

variable [Nontrivial E] [μ.IsAddHaarMeasure] [Fintype ι] [Nonempty ι]

-- claim: G8-t2-10@2
/-- Equation (44) for the variational approximants extended into the
holes. Every interval containing the label data contains the minimizer
almost everywhere, in particular the closed interval from the minimum
to the maximum. The bound does not depend on the hole radius. -/
theorem label_bounds {a b s l h : ℝ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hd : Charts Ω) (D : Densities μ Ω γ ρ)
    (hp : LabelData μ Ω γ p a b s) (hl : l ≤ h) (hg : ∀ i, g i ∈ Icc l h)
    (hr : 0 < r) (x : D.scale.graph) (hm : HoleMinimum D.scale p g r x) :
    ∀ᵐ z ∂m, x.val.1 z ∈ Icc l h := by
  obtain ⟨Z⟩ := D.sites ho hp
  exact D.scale.bound_fixed ⟨ho,hb,hc,hd.inward ho⟩ Z hl hg hr x hm

#print axioms label_bounds

end NonLocalLib.Application.G8.Balls.Variational
