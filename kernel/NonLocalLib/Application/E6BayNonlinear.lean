module

public import NonLocalLib.Application.E6BayAmplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling in time of the extended L¹ flow
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Continue.Spectral Module E6Continue.Entropy
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
open E6Mild (Resolver width)
open E6EulerGrid E6EulerContinuity
open E6Continue.Clock (mu mu_pos)
open E6TimePairing (lin)
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
variable {R : Flow (bounded (volume.restrict Ω))}
    {U : ℝ → Lp ℝ 1 (volume.restrict Ω)}
    {J : Resolver (volume.restrict Ω)}
    {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
    {V : ℝ → chamber volume Ω hσ} {a b t ε : ℝ}

variable {P F G W : chamber volume Ω hσ} {u v y g f : Lp ℝ 1 (volume.restrict Ω)}
local notation "H₀" => chamber volume Ω hσ

variable {k : ℝ}

theorem scale_flow (ho : IsOpen Ω) (hm : 0 < m)
    (hJ : Resolves volume hb hσ m J Z) (hT : Limit J R.run)
    {s r : ℝ≥0} (hs : 0 < s) (hr : 0 < r) (ha : 0 ≤ a)
    (he : (r:ℝ)*a^m = a*(s:ℝ)) (f : Lp ℝ 1 (volume.restrict Ω)) :
    R.evolve r (a • f) = a • R.evolve s f := by
  have hw (n : ℕ) : width r n * a^m = a * width s n := by
    rw [width,width,div_mul_eq_mul_div,he,mul_div_assoc]
  have hbd (v : bounded (volume.restrict Ω)) : R.evolve r (a • v.val) = a • R.evolve s v.val := by
    let g : bounded (volume.restrict Ω) := ⟨a • v.val,MemLp.ae_eq (Lp.coeFn_smul a v.val).symm
      (MemLp.const_smul (show MemLp v.val ∞ (volume.restrict Ω) from v.property) a)⟩
    change R.evolve r g.val = _
    rw [R.agree,R.agree]
    apply tendsto_nhds_unique (hT.endpt r hr g)
    apply ((hT.endpt s hs v).const_smul a).congr'
    exact Eventually.of_forall fun n => (rescale_grid ho hm hJ
      (E6EulerGrid.width_pos hs n) (E6EulerGrid.width_pos hr n) ha (hw n) v g rfl (n+1)).symm
  have eq : (fun u => R.evolve r (a • u)) = fun u => a • R.evolve s u := by
    apply R.denseRange.equalizer
    · exact (R.lipschitz r).continuous.comp (continuous_id.const_smul a)
    · exact (R.lipschitz s).continuous.const_smul a
    funext v
    exact hbd v
  exact congrFun eq f

theorem scale_law (ho : IsOpen Ω) (hm : 0 < m)
    (hJ : Resolves volume hb hσ m J Z) (hT : Limit J R.run) (hn : m ≠ 1) (f : Lp ℝ 1 (volume.restrict Ω)) :
    TimeScaling.Law (fun t => R.evolve t.toNNReal) f m := by
  constructor
  · intro s hs
    have hs' := Real.toNNReal_pos.mpr hs
    simpa only [zero_smul] using scale_flow ho hm hJ hT hs' hs' (a := 0) le_rfl
      (by rw [zero_rpow hm.ne',mul_zero,zero_mul]) f
  · intro s _ u v
    simpa only [dist_eq_norm] using R.nonexpansive s.toNNReal u v
  intro t ht h hh
  have hp : 0 < 1 + h/t := by
    rw [show 1+h/t = (t+h)/t by field_simp]
    exact div_pos hh ht
  let b := TimeScaling.factor m t h
  have hb : 0 < b := rpow_pos_of_pos hp _
  have hd : b^(1-m) = 1+h/t :=
    rpow_inv_rpow hp.le (sub_ne_zero.mpr (Ne.symm hn))
  apply scale_flow ho hm hJ hT (Real.toNNReal_pos.mpr ht) (Real.toNNReal_pos.mpr hh) hb.le
  rw [Real.coe_toNNReal _ hh.le,Real.coe_toNNReal _ ht.le]
  have eq : t+h = (1+h/t)*t := by field_simp
  rw [eq,← hd]
  change b^(1-m)*t*b^m = b*t
  rw [mul_right_comm,← rpow_add hb,sub_add_cancel,rpow_one]

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
