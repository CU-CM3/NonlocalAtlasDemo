module

public import NonLocalLib.Application.P5Inner
public import NonLocalLib.Kernel.RadialCollar
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-!
# P5 · Passing the volume constraint to the closure

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Section 2.2. Work with a larger subspace than the smooth core: energy
limits of fields vanishing almost everywhere outside the chosen interior.
Taking that closure does not lose the zero layer.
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

def Confined (U : Set (V d)) (u : Lp (V d) 2 (fieldMeasure Ω)) :=
  ∀ᵐ x ∂fieldMeasure Ω, x ∉ U → u x = 0

def constrained (U : Set (V d)) (z : EnergySpace Ω ρ) :=
  z ∈ closure {v : EnergySpace Ω ρ | Confined U v.val.fst}

theorem constrained.confined {z : EnergySpace Ω ρ} (hz : constrained U z) :
    Confined U z.val.fst := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hz
  have h' : Tendsto (fun n => (v n).val.fst) atTop (𝓝 z.val.fst) :=
    ((WithLp.continuous_fst 2 _ _).tendsto z.val).comp
      ((continuous_subtypeVal.tendsto z).comp ht)
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp h').exists_seq_tendsto_ae
  have hc : ∀ᵐ x ∂fieldMeasure Ω, ∀ n, x ∉ U → (v n).val.fst x = 0 :=
    ae_all_iff.mpr fun n => hv n
  filter_upwards [hφ,hc] with x hx he ho
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr fun n => (he (φ n) ho).symm)

theorem from_core {z : EnergySpace Ω ρ}
    (hz : z ∈ closure {v : EnergySpace Ω ρ | ∃ f : V d → V d,
      Function.support f ⊆ U ∧ (v.val.fst : V d → V d) =ᵐ[fieldMeasure Ω] f}) :
    constrained U z := by
  apply closure_mono _ hz
  rintro v ⟨f,hf,he⟩
  change Confined U v.val.fst
  filter_upwards [he] with x hx ho
  rw [hx]
  exact not_ne_iff.mp (fun h => ho (hf h))

def zeroField (U : Set (V d)) (u : Lp (V d) 2 (fieldMeasure Ω)) : V d → V d :=
  U.indicator u

theorem Confined.incident {u : Lp (V d) 2 (fieldMeasure Ω)} (hu : Confined U u) :
    zeroField U u =ᵐ[fieldMeasure Ω] (u : V d → V d) := by
  filter_upwards [hu] with x hx
  by_cases h : x ∈ U <;> simp [zeroField,h,hx]

theorem zeroField_mem (hU : MeasurableSet U) (hi : U ⊆ Ω)
    (u : Lp (V d) 2 (fieldMeasure Ω)) : MemLp (zeroField U u) 2 volume :=
  (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr <|
    (Lp.memLp u).mono_measure (Measure.restrict_mono hi le_rfl)

theorem Confined.mass {u : Lp (V d) 2 (fieldMeasure Ω)} (hu : Confined U u)
    (hΩ : MeasurableSet Ω) (hi : U ⊆ Ω) :
    (∫ x, ‖zeroField U u x‖ ^ 2) = ‖u‖ ^ 2 := by
  have he : (fun x => ‖zeroField U u x‖ ^ 2) =
      Ω.indicator (fun x => ‖zeroField U u x‖ ^ 2) := by
    ext x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
    have hx' : x ∉ U := fun h => hx (hi h)
    simp [zeroField,hx,hx']
  rw [he,integral_indicator hΩ,← integral_norm_sq]
  exact integral_congr_ae (hu.incident.mono fun x hx => congrArg (fun v => ‖v‖ ^ 2) hx)

theorem inside_bounds (hΩ : IsOpen Ω) (hU : IsCompact (closure U))
    (hi : closure U ⊆ Ω) :
    ∃ R D : ℝ, 0 < R ∧ 0 < D ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖y-x‖ < R) ∧ ∀ x ∈ U, ∀ y, ‖y-x‖ < D → y ∈ Ω := by
  obtain ⟨B,hB,hb⟩ := hU.isBounded.exists_pos_norm_le
  obtain ⟨D,hD,hd⟩ := hU.exists_thickening_subset_open hΩ hi
  refine ⟨B+B+1,D,by linarith,hD,?_,?_⟩
  · intro x hx y hy
    exact lt_of_le_of_lt ((norm_sub_le _ _).trans
      (add_le_add (hb _ (subset_closure hy)) (hb _ (subset_closure hx)))) (lt_add_one _)
  intro x hx y hy
  exact hd (mem_thickening_iff.mpr ⟨x,subset_closure hx,by rwa [dist_eq_norm]⟩)

#print axioms constrained.confined
#print axioms Confined.mass

end NonLocalLib.Application.P5
