module

public import NonLocalLib.Kernel.RadialShift
public import NonLocalLib.Kernel.BoundedJumps
import Mathlib.Tactic.Ring

/-!
# Projected increments in a domain with a zero collar

For shifts shorter than the collar thickness the full-space integral
of the zero extension equals the restricted two-point integral. The bound
retains the mass at the chosen scale and therefore its dependence on the collar.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialMoment

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel.BondHistory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {w : E → ℝ} {v u : E} {d : ℕ}

variable {Ω : Set E} {k : E → ℝ} {f : E → E} {R D : ℝ}

def short (k : E → ℝ) (D : ℝ) (z : E) := if ‖z‖ < D then k z else 0

def pairDensity (k : E → ℝ) (f : E → E) (p : E × E) : ℝ :=
  k (p.2 - p.1) * ⟪f p.1 - f p.2,axis (p.1-p.2)⟫ ^ 2

def Collar (Ω : Set E) (D : ℝ) (f : E → E) : Prop :=
  ∀ x, f x ≠ 0 → ∀ y, ‖y-x‖ < D → y ∈ Ω

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Collar.localize (hc : Collar Ω D f) (k : E → ℝ) :
    pairDensity (short k D) f = (Ω ×ˢ Ω).indicator (pairDensity (short k D) f) := by
  funext p
  by_cases hp : p ∈ Ω ×ˢ Ω
  · exact (indicator_of_mem hp _).symm
  rw [indicator_of_notMem hp,pairDensity,short]
  split
  · next hs =>
    have h0 : 0 < D := lt_of_le_of_lt (norm_nonneg _) hs
    have hx : f p.1 = 0 := by
      by_contra hx
      exact hp ⟨hc _ hx _ (by simpa using h0),hc _ hx _ hs⟩
    have hy : f p.2 = 0 := by
      by_contra hy
      exact hp ⟨hc _ hy _ (by rw [norm_sub_rev]; exact hs),hc _ hy _ (by simpa using h0)⟩
    simp [hx,hy]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shear (k : E → ℝ) (f : E → E) :
    shifted k f = (pairDensity k f) ∘ (fun p => (p.2,p.2 + p.1)) := by
  funext p
  simp only [shifted,Function.comp_apply,pairDensity,add_sub_cancel_left,
    show p.2 - (p.2+p.1) = -p.1 by abel]
  rw [← neg_sub (f (p.2+p.1)) (f p.2),axis,axis,norm_neg,smul_neg,
    inner_neg_left,inner_neg_right,neg_neg]

theorem localized (hΩ : MeasurableSet Ω) (hc : Collar Ω D f)
    (hk : ∀ z, 0 ≤ k z)
    (hi : Integrable (pairDensity k f) ((volume.restrict Ω).prod (volume.restrict Ω))) :
    Integrable (shifted (short k D) f) (volume.prod volume) ∧
    (∫ p, shifted (short k D) f p ∂volume.prod volume) ≤
      ∫ p, pairDensity k f p ∂(volume.restrict Ω).prod (volume.restrict Ω) := by
  rw [Measure.prod_restrict] at hi ⊢
  have hh : MeasurableSet (Ω ×ˢ Ω) := hΩ.prod hΩ
  let U : Set (E × E) := {p | ‖p.2 - p.1‖ < D}
  have hU : MeasurableSet U :=
    measurableSet_lt (measurable_snd.sub measurable_fst).norm measurable_const
  have ht : pairDensity (short k D) f = U.indicator (pairDensity k f) := by
    ext p
    by_cases h : ‖p.2 - p.1‖ < D <;> simp [U,indicator,pairDensity,short,h]
  have hif : Integrable (pairDensity (short k D) f) (volume.prod volume) := by
    rw [hc.localize k,integrable_indicator_iff hh,ht]
    exact hi.indicator hU
  have hm := measurePreserving_prod_add_swap (volume : Measure E) volume
  rw [shear]
  refine ⟨hm.integrable_comp_of_integrable hif,?_⟩
  have hm' : AEStronglyMeasurable (pairDensity (short k D) f)
      ((volume.prod volume).map (fun p => (p.2,p.2+p.1))) := by
    rw [hm.map_eq]
    exact hif.1
  rw [show (∫ p, (pairDensity (short k D) f ∘ (fun q => (q.2,q.2+q.1))) p
      ∂volume.prod volume) = ∫ p, pairDensity (short k D) f p ∂volume.prod volume by
    simpa only [hm.map_eq,Function.comp_apply] using (integral_map hm.measurable.aemeasurable hm').symm]
  rw [hc.localize k,integral_indicator hh,ht]
  apply integral_mono (hi.indicator hU) hi
  intro p
  by_cases h : p ∈ U
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,pairDensity]
  exact mul_nonneg (hk _) (sq_nonneg _)

#print axioms localized

end NonLocalLib.Kernel.RadialMoment
