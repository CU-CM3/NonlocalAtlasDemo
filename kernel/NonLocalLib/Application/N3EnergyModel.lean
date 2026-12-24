module

public import NonLocalLib.Application.N3EnergyHilbert
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The energy space as a concrete Hilbert space

Tao, Tian and Du (2017), §§2.3–2.5. The identification
is onto precisely the mean-zero finite-energy states in
L²((0,1)), and the Hilbert pairing is the double integral
(8) on their actual spatial representatives.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Energy
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel
open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Neumann NonLocalLib.Kernel.Isotropic
open scoped Classical ContDiff RealInnerProductSpace

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J
local notation "X" => Lp ℝ 2 (volume : Measure ℝ)
local notation "Y" => Lp ℝ 2 μ


open NonLocalLib.Kernel.BondGraph

variable {k : ℝ → ℝ} {δ : ℝ}

def state (k : ℝ → ℝ) (δ : ℝ) : graphSpace k δ →L[ℝ] Y :=
  restrictL ∘L observe (graphSpace k δ)

theorem state_rep (p : Profile ℝ k) (hd : 0 < δ) (x : graphSpace k δ) :
    ∃ f : ℝ → ℝ, Trial k δ f ∧ ⇑(observe _ x) =ᵐ[volume] f ∧ ⇑(state k δ x) =ᵐ[μ] f := by
  obtain ⟨f,hf,hx⟩ := to_admissible measurableSet_Ioo measurableSet_Ioo p hd x
  exact ⟨f, trial_iff.mpr hf, hx,
    (onBar_ae _).trans (hx.filter_mono (ae_mono Measure.restrict_le_self))⟩

theorem state_iff (p : Profile ℝ k) (hd : 0 < δ) (u : Y) :
    Member k δ u ↔ ∃ x, state k δ x = u := by
  constructor
  · intro hu
    have h := trial_iff.mp ((trial_cut p hd u).mpr hu)
    obtain ⟨x,hx⟩ := of_admissible measurableSet_Ioo p hd measure_Ioo_lt_top.ne h
    refine ⟨x, Lp.ext ?_⟩
    exact (onBar_ae _).trans
      ((hx.filter_mono (ae_mono Measure.restrict_le_self)).trans (cut_ae u))
  · rintro ⟨x,rfl⟩
    obtain ⟨f,hf,_,hx⟩ := state_rep p hd x
    exact ⟨(bonds_congr hx).mpr ((finite_iff_bonds p hd hf.square).mp hf.finite),
      (integral_congr_ae hx).trans hf.zero⟩

theorem state_inner (p : Profile ℝ k) (hd : 0 < δ) (x y : graphSpace k δ) :
    ⟪field _ x, field _ y⟫ = bilinear J k δ (state k δ x) (state k δ y) := by
  obtain ⟨f,hf,ex,hx⟩ := state_rep p hd x
  obtain ⟨g,hg,ey,hy⟩ := state_rep p hd y
  rw [form_ae hx hy]
  exact form_apply measurableSet_Ioo p hd (trial_iff.mp hf) (trial_iff.mp hg) ex ey

structure Realizes (k : ℝ → ℝ) (δ : ℝ) (R : gradSpace k δ →L[ℝ] Y) : Prop where
  injective : Injective R
  states : ∀ u : Y, Member k δ u ↔ ∃ x, R x = u
  pairing : ∀ x y, ⟪x, y⟫ = bilinear J k δ (R x) (R y)

theorem energy_model (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1)) (hd : 0 < δ) :
    ∃ R : gradSpace k δ →L[ℝ] Y, Realizes k δ R := by
  obtain ⟨T,hT⟩ := existence_equiv p mono hd
  let R := state k δ ∘L T.symm.toContinuousLinearMap
  have hpair (x y : gradSpace k δ) :
      ⟪x, y⟫ = bilinear J k δ (R x) (R y) := by
    have h := state_inner p hd (T.symm x) (T.symm y)
    rw [← hT, ← hT, T.apply_symm_apply, T.apply_symm_apply] at h
    exact h
  refine ⟨R,?_,?_,hpair⟩
  · intro x y h
    have he := hpair (x-y) (x-y)
    rw [map_sub,h,sub_self,form_ae (Lp.coeFn_zero _ _ _) (Lp.coeFn_zero _ _ _),
      real_inner_self_eq_norm_sq] at he
    simp only [bilinear,Pi.zero_apply,sub_zero,mul_zero,integral_zero] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))
  · intro u
    rw [state_iff p hd]
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨T x,?_⟩
      change state k δ (T.symm (T x)) = _
      rw [T.symm_apply_apply]
    · rintro ⟨x,rfl⟩
      exact ⟨T.symm x,rfl⟩

#print axioms energy_model

end NonLocalLib.Application.N3.Energy
