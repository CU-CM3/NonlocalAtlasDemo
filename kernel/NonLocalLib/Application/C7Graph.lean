module

public import NonLocalLib.Kernel.Variational
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# C7 · A Hilbert realization of the constrained projected-bond space

Use the graph in L² of the displacement and the weighted bond difference.
The measure of the kernel itself need not be finite. The graph is closed
by passing to common almost-everywhere convergent subsequences.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7Graph
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The vector system uses projection on the line joining x and y. -/
def axis (z : E × E) : E := ‖z.1-z.2‖⁻¹ • (z.1-z.2)

theorem measurable_axis : Measurable (axis : E × E → E) := by unfold axis; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_axis (z : E × E) : ‖axis z‖ ≤ 1 := by
  unfold axis
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)

/-- The general projection is also useful for scalar increments. -/
structure Data (E V : Type*) where
  Ω : Set E
  k : E × E → ℝ
  a : E × E → ℝ
  t : E × E → ℝ
  e : E × E → V

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp V 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))
local notation "Z" => WithLp 2 (X × Y)

namespace Data
variable (d : Data E V) {u v : E → V}

def inc (u : E → V) (z : E × E) := ⟪u z.1 - u z.2, d.e z⟫

def grad (k : E × E → ℝ) (u : E → V) (z : E × E) :=
  Real.sqrt (k z) * d.inc u z

theorem grad_congr (k : E × E → ℝ) (hu : u =ᵐ[volume] v) :
    d.grad k u =ᵐ[ν] d.grad k v := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
    Measure.quasiMeasurePreserving_snd.ae hu] with z h₁ h₂
  simp only [grad, inc, h₁, h₂]

/-- The zero-exterior space, with its full graph norm. -/
def space : Submodule ℝ Z where
  carrier := {z | (∀ᵐ x ∂volume, x ∉ d.Ω → z.fst x = 0) ∧
      ⇑z.snd =ᵐ[ν] d.grad d.k z.fst}
  zero_mem' := by
    constructor
    · change ∀ᵐ x ∂volume, x ∉ d.Ω → (0:X) x = 0
      filter_upwards [Lp.coeFn_zero V 2 (volume : Measure E)] with x hx
      exact fun _ => hx
    change ⇑(0:Y) =ᵐ[ν] d.grad d.k (0:X)
    refine (Lp.coeFn_zero _ _ _).trans (EventuallyEq.trans ?_
      (d.grad_congr d.k (Lp.coeFn_zero _ _ _)).symm)
    filter_upwards with z
    simp [grad,inc]
  add_mem' := by
    intro a b ha hb
    constructor
    · change ∀ᵐ x ∂volume, x ∉ d.Ω → ⇑(a.fst+b.fst) x = 0
      filter_upwards [ha.1,hb.1,Lp.coeFn_add a.fst b.fst] with x hx hy he
      intro h
      simp only [he,Pi.add_apply,hx h,hy h,add_zero]
    change ⇑(a.snd+b.snd) =ᵐ[ν] d.grad d.k ⇑(a.fst+b.fst)
    refine (Lp.coeFn_add _ _).trans (EventuallyEq.trans ?_
      (d.grad_congr d.k (Lp.coeFn_add a.fst b.fst)).symm)
    filter_upwards [ha.2,hb.2] with z hz hz'
    simp only [Pi.add_apply,hz,hz',grad,inc,add_sub_add_comm,inner_add_left,mul_add]
  smul_mem' := by
    intro c a ha
    constructor
    · change ∀ᵐ x ∂volume, x ∉ d.Ω → ⇑(c • a.fst) x = 0
      filter_upwards [ha.1,Lp.coeFn_smul c a.fst] with x hx he
      intro h
      simp only [he,Pi.smul_apply,hx h,smul_zero]
    change ⇑(c • a.snd) =ᵐ[ν] d.grad d.k ⇑(c • a.fst)
    refine (Lp.coeFn_smul _ _).trans (EventuallyEq.trans ?_
      (d.grad_congr d.k (Lp.coeFn_smul c a.fst)).symm)
    filter_upwards [ha.2] with z hz
    simp only [Pi.smul_apply,hz,grad,inc,← smul_sub,real_inner_smul_left,smul_eq_mul]
    ring

theorem closed : IsClosed (d.space : Set Z) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a b ha h
  have hx := ((WithLp.fstL 2 ℝ X Y).continuous.tendsto b).comp h
  have hy := ((WithLp.sndL 2 ℝ X Y).continuous.tendsto b).comp h
  change Tendsto (fun n => (a n).fst) atTop (𝓝 b.fst) at hx
  change Tendsto (fun n => (a n).snd) atTop (𝓝 b.snd) at hy
  obtain ⟨φ,hφ,hu⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,hg⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hy.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  constructor
  · filter_upwards [hu,ae_all_iff.mpr (fun n => (ha n).1)] with x h₁ h₂
    intro hn
    exact tendsto_nhds_unique h₁ (by simpa only [fun n => h₂ n hn] using
      (tendsto_const_nhds (x := (0:V)) (f := atTop (α := ℕ))))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
    Measure.quasiMeasurePreserving_snd.ae hu, hg, ae_all_iff.mpr (fun n => (ha n).2)]
    with z h₁ h₂ h₃ h₄
  refine tendsto_nhds_unique h₃ ?_
  change Tendsto (fun n => (a (φ (ψ n))).snd z) atTop (𝓝 (d.grad d.k b.fst z))
  simp_rw [h₄, grad, inc]
  exact (((h₁.sub h₂).inner tendsto_const_nhds).const_mul _).comp hψ.tendsto_atTop

instance complete [CompleteSpace V] : CompleteSpace d.space := d.closed.completeSpace_coe

def state : d.space →L[ℝ] X := (WithLp.fstL 2 ℝ X Y).comp d.space.subtypeL

def field : d.space →L[ℝ] Y := (WithLp.sndL 2 ℝ X Y).comp d.space.subtypeL

theorem field_eq (u : d.space) : ⇑(d.field u) =ᵐ[ν] d.grad d.k (d.state u) := u.property.2

theorem outside (u : d.space) : ∀ᵐ x ∂volume, x ∉ d.Ω → d.state u x = 0 := u.property.1

theorem norm_eq (u : d.space) :
    ‖u‖^2 = ‖d.state u‖^2 + ‖d.field u‖^2 := WithLp.prod_norm_sq_eq_of_L2 u.val

end Data

end NonLocalLib.Application.C7Graph
