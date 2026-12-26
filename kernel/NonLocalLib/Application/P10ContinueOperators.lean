module

public import NonLocalLib.Application.P10ContinueBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operators on equivalence classes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {k : S → S → ℝ}

def Bound.op (h : Bound μ k C) [IsFiniteMeasure μ] (hp : p ≠ ∞) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ := by
  let B := fun u : Lp ℝ p μ => (h.integral_lp hp u).2.1.toLp _
  have coe (u : Lp ℝ p μ) : ⇑(B u) =ᵐ[μ] kernel μ k u := MemLp.coeFn_toLp _
  let L : Lp ℝ p μ →ₗ[ℝ] Lp ℝ p μ := {
    toFun := B
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [coe (u+v), coe u, coe v, Lp.coeFn_add (B u) (B v),
        (h.integral_lp hp u).1,(h.integral_lp hp v).1] with x hw hu hv hf hi hj
      rw [hw,hf,Pi.add_apply,hu,hv]
      unfold kernel
      rw [← integral_add hi hj]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add u v] with y hy
      simp only [hy, Pi.add_apply,mul_add]
    map_smul' := by
      intro b u
      apply Lp.ext
      filter_upwards [coe (b • u),coe u,Lp.coeFn_smul b (B u)] with x hw hu hf
      change B (b • u) x = (b • B u : Lp ℝ p μ) x
      rw [hw,hf,Pi.smul_apply,hu]
      unfold kernel
      rw [←integral_smul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul b u] with y hy
      simp only [hy,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  }
  apply L.mkContinuous C
  intro u
  have hc := h.positive
  have hr := ENNReal.toReal_pos (index_pos p).ne' hp
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hr).mp
  rw [Real.mul_rpow hc.le (norm_nonneg _),norm_power hp,norm_power hp]
  apply LE.le.trans _ (h.integral_lp hp u).2.2
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [coe u] with x hx
  exact congrArg (fun t : ℝ => ‖t‖ ^ p.toReal) hx

theorem Bound.op_apply (h : Bound μ k C) [IsFiniteMeasure μ] (hp : p ≠ ∞)
    (u : Lp ℝ p μ) : ⇑(h.op hp u) =ᵐ[μ] kernel μ k u :=
  (h.integral_lp hp u).2.1.coeFn_toLp

theorem Bound.op_norm (h : Bound μ k C) [IsFiniteMeasure μ] (hp : p ≠ ∞) :
    ‖h.op hp‖ ≤ C := by
  unfold op
  exact LinearMap.mkContinuous_norm_le _ h.positive.le _

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Multiplication, taking a cell average and point evaluation all
act fibrewise. Boundedness is uniform outside a null set. -/
structure Fibre (μ : Measure S) (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (C : ℝ) where
  map : S → V →ₗ[ℝ] W
  pos : 0 ≤ C
  bound : ∀ᵐ x ∂μ, ∀ v, ‖map x v‖ ≤ C * ‖v‖
  meas : ∀ u : S → V, StronglyMeasurable u → AEStronglyMeasurable (fun x => map x (u x)) μ

namespace Fibre
variable (F : Fibre μ V W C)

omit [Fact (1 ≤ p)] in
theorem mem (u : Lp V p μ) : MemLp (fun x => F.map x (u x)) p μ :=
  ((Lp.memLp u).const_smul C).mono (F.meas _ (Lp.stronglyMeasurable u)) (by
    filter_upwards [F.bound] with x hx
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg F.pos]
    exact hx _)

def applyLp : Lp V p μ →L[ℝ] Lp W p μ := by
  let B := fun u : Lp V p μ => (F.mem u).toLp _
  have coe (u : Lp V p μ) : ⇑(B u) =ᵐ[μ] fun x => F.map x (u x) := MemLp.coeFn_toLp _
  let L : Lp V p μ →ₗ[ℝ] Lp W p μ := {
    toFun := B
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [coe (u+v),coe u,coe v,Lp.coeFn_add (B u) (B v),Lp.coeFn_add u v]
        with x hw hu hv hf hj
      simp only [hw,hf,hj,Pi.add_apply,hu,hv,map_add]
    map_smul' := by
      intro b u
      apply Lp.ext
      filter_upwards [coe (b • u),coe u,Lp.coeFn_smul b (B u),Lp.coeFn_smul b u] with x hw hu hf hj
      change B (b • u) x = (b • B u : Lp W p μ) x
      simp only [hw,hf,hj,Pi.smul_apply,hu,map_smul]
  }
  apply L.mkContinuous C
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [F.bound,coe u] with x hx he
  change ‖B u x‖ ≤ C * ‖u x‖
  rw [he]
  exact hx _

theorem coe (u : Lp V p μ) : ⇑(F.applyLp u) =ᵐ[μ] fun x => F.map x (u x) :=
  (F.mem u).coeFn_toLp

theorem boundLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖F.applyLp (p := p)‖ ≤ C := by
  unfold applyLp
  exact LinearMap.mkContinuous_norm_le _ F.pos _

end Fibre

end NonLocalLib.Application.P10.Periodic
