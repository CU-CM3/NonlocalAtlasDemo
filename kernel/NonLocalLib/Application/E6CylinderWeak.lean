module

public import NonLocalLib.Application.E6CylinderSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elliptic weak solutions in the bounded cylinder
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : Space E → ℝ}
local notation "ν₀" => μ.restrict Ω

open NonLocalLib.Kernel SignTest
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {h B c : ℝ} {U V : chamber μ Ω hσ}
  {f g r s : E → ℝ}

open OrderGap ImplicitFlow E6StepMoment
variable [Nontrivial E] {hb : Bornology.IsBounded Ω} {m : ℝ}

/-- Weak formulation (7.3) in the energy completion with integrable
nonlinear trace. No comparison tests or boundedness of the solution
are part of this definition. -/
structure Weak (hb : Bornology.IsBounded Ω) (m h : ℝ) (g : E → ℝ)
    (U : chamber μ Ω hσ) : Prop where
  data : Integrable g ν₀
  finite : Integrable (response (tr μ hb hσ) m U) ν₀
  balance : Balance h U (response (tr μ hb hσ) m U - g)

theorem exists_weak (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) (hh : 0 < h)
    (hg : Integrable g ν₀) (hB : Cap ν₀ g B) :
    ∃ U : chamber μ Ω hσ, Weak hb m h g U := by
  let _ : IsFiniteMeasure ν₀ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨U,hu,he⟩ := minimize (tr μ hb hσ) hm hh hg hB
  refine ⟨U,hg,hu,hu.sub hg,fun a => ?_⟩
  have ha : Core Ω a.val := a.property
  have he' := tr_test_ae (μ := μ) ho hb hσ a
  have eq := he (embed μ Ω hσ a) ((foot_mem hb ha _).ae_eq he'.symm)
  simp only [Pi.sub_apply,sub_mul,integral_sub (against hu a) (against hg a)]
  refine Eq.trans ?_ eq
  congr 1 <;> apply integral_congr_ae <;> filter_upwards [he'] with x hx <;> rw [hx]

theorem Weak.contract (hu : Weak hb m h f U) (hv : Weak hb m h g V)
    (ho : IsOpen Ω) (hm : 0 < m) (hh : 0 < h) :
    gap ν₀ (response (tr μ hb hσ) m U) (response (tr μ hb hσ) m V) ≤ gap ν₀ f g := by
  have ht := hu.balance.sub hv.balance
  rw [sub_sub_sub_comm] at ht
  refine ht.positive hh ho hb (le_refl (0:ℝ))
    (hu.finite.sub hv.finite) (hu.data.sub hv.data) ?_
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (tr μ hb hσ U) (tr μ hb hσ V)] with x hx
  rw [hx,Pi.sub_apply,sub_zero,Pi.sub_apply,sub_pos,sub_pos,response,response,
    (pressure_strict (inv_pos.mpr hm)).lt_iff_lt]

theorem Weak.ordered (hu : Weak hb m h f U) (hv : Weak hb m h g V)
    (ho : IsOpen Ω) (hm : 0 < m) (hh : 0 < h) (he : f ≤ᵐ[ν₀] g) :
    response (tr μ hb hσ) m U ≤ᵐ[ν₀] response (tr μ hb hσ) m V :=
  (OrderGap.ordered hu.finite hv.finite).mp
    (le_antisymm ((hu.contract hv ho hm hh).trans_eq ((OrderGap.ordered hu.data hv.data).mpr he))
      (nonnegative _ _ _))

theorem annihilator {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : D → H} (hd : DenseRange F) {W : H} (hh : 0 < h)
    (hz : ∀ a, (0:ℝ) = -⟪h • W,F a⟫) : W = 0 := by
  have H₀ : ∀ x : H, (0:ℝ) = -⟪h • W,x⟫ :=
    fun x => hd.induction_on x (isClosed_eq continuous_const
      (continuous_const.inner continuous_id).neg) hz
  have he := H₀ W
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,eq_neg_iff_add_eq_zero,zero_add] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hh.ne'))

theorem Weak.unique (hu : Weak hb m h g U) (hv : Weak hb m h g V)
    (ho : IsOpen Ω) (hm : 0 < m) (hh : 0 < h) : U = V := by
  have he := (hu.ordered hv ho hm hh (Eventually.of_forall fun _ => le_rfl)).antisymm (hv.ordered hu ho hm hh (Eventually.of_forall fun _ => le_rfl))
  apply sub_eq_zero.mp
  apply annihilator (dense μ Ω hσ) hh
  intro a
  rw [← (hu.balance.sub hv.balance).eqn a]
  apply Eq.symm
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [he] with x hx
  simp only [Pi.sub_apply,hx,sub_self,zero_mul]

end NonLocalLib.Application.E6Cylinder
