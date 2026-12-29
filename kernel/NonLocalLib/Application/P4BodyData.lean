module

public import NonLocalLib.Application.P4Density
public import NonLocalLib.Application.P4Patch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · Body-only coefficients and independence of exterior values

Coefficients records the measurable data of Assumptions 1–4 on the
actual integration domain. The zero extension used in intermediate
estimates leaves the two parts of the energy unchanged.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ## Coefficients given only on the physical body -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

/-- The weights and moduli are given only on the body, including the
interaction region. The integrals in (18) are Lebesgue integrals. -/
structure Coefficients (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) where
  r : ℝ
  l : ℝ
  M : ℝ
  k₀ : ℝ
  k₁ : ℝ
  a₀ : ℝ
  a₁ : ℝ
  rows : Rows s w r l M
  kp : 0 < k₀
  ap : 0 < a₀
  bulk : ∀ x ∈ s, κ x ∈ Icc k₀ k₁
  shear : ∀ x ∈ s, η x ∈ Icc a₀ a₁
  symmetric : ∀ x ∈ s, ∀ y ∈ s, w y x = w x y
  weight : AEStronglyMeasurable (fun z : V × V => w z.1 z.2) ((dom s).prod (dom s))
  kb : AEStronglyMeasurable κ (dom s)
  ea : AEStronglyMeasurable η (dom s)

/-- An auxiliary extension used only to apply symmetric integral estimates. -/
def cut (s : Set V) (w : V → V → ℝ) (x y : V) : ℝ :=
  (s ×ˢ s).indicator (fun z => w z.1 z.2) (x,y)

theorem cut_eq {x y : V} (hx : x ∈ s) (hy : y ∈ s) :
    cut s w x y = w x y := indicator_of_mem (show (x,y) ∈ s ×ˢ s from ⟨hx,hy⟩) _

theorem cut_row (hs : MeasurableSet s) {x : V} (hx : x ∈ s) :
    cut s w x =ᵐ[dom s] w x := by
  filter_upwards [ae_restrict_mem (μ:=volume) hs] with y hy
  exact cut_eq hx hy

theorem cut_ae (hs : MeasurableSet s) :
    (fun z : V × V => cut s w z.1 z.2) =ᵐ[(dom s).prod (dom s)] (fun z => w z.1 z.2) := by
  have hm := ae_restrict_mem (μ:=volume) hs
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=dom s)).ae hm,
    (Measure.quasiMeasurePreserving_snd (μ:=dom s)).ae hm] with z hx hy
  exact cut_eq hx hy

theorem cut_rows {r l M : ℝ} (H : Rows s w r l M) : Rows s (cut s w) r l M := by
  have hs := H.opened.measurableSet
  refine ⟨H.opened,H.bounded,H.range_pos,H.lower_pos,H.cap_pos,?_,?_,?_,?_⟩
  · intro x hx y hy
    rw [cut_eq hx hy]
    exact H.nn x hx y hy
  · intro x hx y hy hd
    rw [cut_eq hx hy]
    exact H.strong x hx y hy hd
  · exact fun x hx => (memLp_congr_ae (cut_row hs hx)).mpr (H.square x hx)
  · intro x hx
    apply le_trans _ (H.cap x hx)
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) hs] with y hy
    exact congrArg (· ^ 2) (cut_eq hx hy)

/-- Every admissible set of body coefficients supplies an extended material.
There are no additional restrictions on exterior values. -/
def Coefficients.extend (H : Coefficients s w κ η) : Material s (cut s w) κ η := by
  refine ⟨H.r,H.l,H.M,H.k₀,H.k₁,H.a₀,H.a₁,cut_rows H.rows,H.kp,H.ap,H.bulk,H.shear,
    ?_,?_,H.weight.congr (cut_ae H.rows.opened.measurableSet).symm,H.kb,H.ea⟩
  · intro x y
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ s
      · rw [cut_eq hx hy]
        exact H.rows.nn x hx y hy
      · simp [cut,indicator,hy]
    · simp [cut,indicator,hx]
  · intro x y
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ s
      · rw [cut_eq hx hy,cut_eq hy hx]
        exact H.symmetric x hx y hy
      · simp [cut,indicator,hy]
    · simp [cut,indicator,hx]

#print axioms cut_eq
#print axioms cut_row
#print axioms cut_ae
#print axioms cut_rows

end

/-! ## Independence of the extension outside the body -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

theorem cut_density (hs : MeasurableSet s) (u : V → V) (κ η : V → ℝ) :
    density s (cut s w) κ η u =ᵐ[dom s] density s w κ η u := by
  filter_upwards [ae_restrict_mem (μ:=volume) hs] with x hx
  have hm : moment (dom s) (cut s w) x = moment (dom s) w x := by
    unfold moment
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) hs] with y hy
    simp only [momentDensity,cut_eq hx hy]
  have hd : dilation (dom s) (cut s w) (projected u) dist x =
      dilation (dom s) w (projected u) dist x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) hs] with y hy
    simp only [cut_eq hx hy]
  have hp : strain (dom s) (cut s w) (projected u) x =
      strain (dom s) w (projected u) x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) hs] with y hy
    simp only [cut_eq hx hy]
  rw [density,density,hp,trace,trace,hd,hm,sigma,sigma]
  change _ = _ + (κ x - η x * moment (dom s) w x / 3) * _
  rw [show moment (volume.restrict s) (cut s w) x = moment (dom s) w x from hm]

theorem cut_class (hs : MeasurableSet s) (κ η : V → ℝ) :
    EnergyClass s (cut s w) κ η = EnergyClass s w κ η := by
  funext u
  apply propext
  have hr : FiniteRows s (cut s w) u ↔ FiniteRows s w u := by
    unfold FiniteRows
    apply eventually_congr
    filter_upwards [ae_restrict_mem (μ:=volume) hs] with x hx
    apply integrable_congr
    filter_upwards [ae_restrict_mem (μ:=volume) hs] with y hy
    simp only [cut_eq hx hy]
  have he := integrable_congr (cut_density (w:=w) hs u κ η)
  exact ⟨fun h => ⟨h.meas,hr.mp h.rows,he.mp h.finite⟩,
    fun h => ⟨h.meas,hr.mpr h.rows,he.mpr h.finite⟩⟩

theorem cut_norm (hs : MeasurableSet s) (κ η : V → ℝ) :
    elasticNorm s (cut s w) κ η = elasticNorm s w κ η := by
  funext u
  exact congrArg Real.sqrt (integral_congr_ae (cut_density hs u κ η))

theorem cut_quotient (hs : MeasurableSet s) (κ η : V → ℝ) :
    quotientNorm s (cut s w) κ η = quotientNorm s w κ η := by
  funext u
  unfold quotientNorm zeroModes
  rw [cut_class hs,cut_norm hs]

#print axioms cut_density
#print axioms cut_class
#print axioms cut_norm
#print axioms cut_quotient

end

end NonLocalLib.Application.P4.Body
