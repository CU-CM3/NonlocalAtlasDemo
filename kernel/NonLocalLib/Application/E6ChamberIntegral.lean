module

public import NonLocalLib.Application.E6ChamberAccretive
public import NonLocalLib.Application.E6ChamberRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A strong solution satisfies the integral comparison inequalities
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Continue.Spectral Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
open E6Mild (Resolver width)
open E6EulerGrid E6EulerContinuity
open E6Continue.Clock (mu mu_pos)
open E6TimePairing (lin)
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
variable {R : Flow (bounded (volume.restrict Ω))}
    {U Q : ℝ → Lp ℝ 1 (volume.restrict Ω)}
    {J : Resolver (volume.restrict Ω)}
    {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
    {V : ℝ → chamber volume Ω hσ} {a b t ε : ℝ}

theorem StrongPath.comparison (h : StrongPath hb m U V) (ho : IsOpen Ω) (hm : 0 < m)
    (hJ : Resolves volume hb hσ m J Z) (hr : 0 < r) (w : bounded (volume.restrict Ω))
    (ha : 0 < a) (hab : a ≤ b) :
    dist (U b) (J r w).val - dist (U a) (J r w).val ≤
      ∫ t in Ioc a b, (dist (U t) w.val - dist (U t) (J r w).val)/r := by
  have hac := distances_ac (h.velocity a ha) hab (J r w).val
  obtain ⟨Q,_,_,hd⟩ := h.velocity a ha
  have hc : Continuous (fun t => (dist (U t) w.val - dist (U t) (J r w).val)/r) :=
    ((h.time.dist continuous_const).sub (h.time.dist continuous_const)).div_const _
  rw [← hac.integral_deriv_eq_sub,intervalIntegral.integral_of_le hab]
  apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    hac.intervalIntegrable_deriv)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hc.intervalIntegrable a b))
  filter_upwards [h.slices ha hab hd,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hd,
    hac.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self)]
    with t ht hx hd' hD
  have h' : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hx
  exact distance_rate hr hd' (hD h') fun _ hε => backward_step ho hm ht.1 ht.2 hJ hr w hε

end NonLocalLib.Application.E6Cylinder.Trajectories
