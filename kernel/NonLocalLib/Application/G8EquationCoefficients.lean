module

public import NonLocalLib.Application.G8EquationHolder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Drift regularity from the C¹ density and its Hölder derivative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Interior Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [FiniteDimensional ℝ E]
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E}
local notation "J" => LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E)

theorem drift_add (hγ : DifferentiableAt ℝ γ x) (hρ : DifferentiableAt ℝ ρ x)
    (ha : 0 < γ x) (hb : 0 < ρ x) :
    drift (weight γ ρ) x = drift γ x + (2:ℝ) • drift ρ x := by
  have hd : fderiv ℝ (weight γ ρ) x =
      γ x • ((2*ρ x) • fderiv ℝ ρ x) + (ρ x)^2 • fderiv ℝ γ x := by
    simpa only [Nat.reduceSub,pow_one,nsmul_eq_mul,Nat.cast_ofNat] using!
      (hγ.hasFDerivAt.mul (hρ.hasFDerivAt.pow 2)).fderiv
  rw [drift,hd,weight,drift,drift,map_add,map_smul,map_smul,map_smul,smul_add,
    smul_smul,smul_smul,smul_smul,smul_smul,add_comm]
  congr 2 <;> field_simp

theorem drift_holder (hw : ContDiffAt ℝ 1 W x) (hp : 0 < W x)
    (hh : Around (fderiv ℝ W) x σ) (hs : 0 < σ) (hs' : σ < 1) :
    Around (drift W) x σ := by
  have hi : ContDiffAt ℝ 1 (fun y => -(W y)⁻¹) x := (hw.inv hp.ne').neg
  have ht : Around (fun y => J (fderiv ℝ W y)) x σ := by
    obtain ⟨r,hr,K,hK,hk⟩ := hh
    refine ⟨r,hr,K,hK,fun y hy z hz => ?_⟩
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact hk y hy z hz
  exact (from_C1 hi hs').smul ht hs

structure SmoothData (Ω : Set E) (γ ρ : E → ℝ) (p₀ : ι → E) (σ : ℝ) : Prop where
  exponent : 0 < σ
  below : σ < 1
  weight_pos : ∀ x ∈ Ω \ range p₀, 0 < γ x
  weight_smooth : ∀ x ∈ Ω \ range p₀, ContDiffAt ℝ ∞ γ x
  density_pos : ∀ x ∈ Ω, 0 < ρ x
  density : ∀ x ∈ Ω, ContDiffAt ℝ 1 ρ x
  modulus : ∀ x ∈ Ω, Around (fderiv ℝ ρ) x σ

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem region (ho : IsOpen Ω) (p₀ : ι → E) : IsOpen (Ω \ range p₀) :=
  ho.sdiff (finite_range p₀).isClosed

namespace SmoothData
variable (h : SmoothData Ω γ ρ p₀ σ)
include h

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem regularity (hx : x ∈ Ω \ range p₀) :
    ContDiffAt ℝ 1 (weight γ ρ) x ∧ 0 < weight γ ρ x :=
  ⟨((h.weight_smooth x hx).of_le (by simp)).mul ((h.density x hx.1).pow 2),
    mul_pos (h.weight_pos x hx) (pow_pos (h.density_pos x hx.1) _)⟩

omit [Fintype ι] in
theorem formula (hx : x ∈ Ω \ range p₀) :
    drift (weight γ ρ) x = drift γ x + (2:ℝ) • drift ρ x :=
  drift_add ((h.weight_smooth x hx).differentiableAt (by simp))
    ((h.density x hx.1).differentiableAt (by simp)) (h.weight_pos x hx) (h.density_pos x hx.1)

omit [Fintype ι] in
theorem density_drift (hx : x ∈ Ω) : Around (drift ρ) x σ :=
  drift_holder (h.density x hx) (h.density_pos x hx) (h.modulus x hx) h.exponent h.below

theorem local_drift (ho : IsOpen Ω) (hx : x ∈ Ω \ range p₀) :
    Around (drift (weight γ ρ)) x σ := by
  have hγ := h.weight_smooth x hx
  have hg : Around (drift γ) x σ := drift_holder (hγ.of_le (by simp)) (h.weight_pos x hx)
    (from_C1 (hγ.fderiv_right (by simp)) h.below) h.exponent h.below
  obtain ⟨r,hr,hρ⟩ := h.density_drift hx.1
  have h₂ : Around (fun y => (2:ℝ) • drift ρ y) x σ :=
    ⟨r,hr,hρ.scale (by norm_num)⟩
  refine (hg.add h₂).congr ?_
  filter_upwards [(region ho p₀).eventually_mem hx] with y hy
  exact (h.formula hy).symm

theorem drift_continuous (ho : IsOpen Ω) : ContinuousOn (drift (weight γ ρ)) (Ω \ range p₀) := by
  intro x hx
  obtain ⟨r,hr,ht⟩ := h.local_drift ho hx
  exact ((ht.continuous h.exponent).continuousAt (ball_mem_nhds x hr)).continuousWithinAt

end SmoothData

end NonLocalLib.Application.G8.WeightedEq
