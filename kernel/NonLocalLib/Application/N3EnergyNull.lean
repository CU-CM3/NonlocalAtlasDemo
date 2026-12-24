module

public import NonLocalLib.Application.N3EnergyWeak
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Null sets in a physical row

A row at fixed x sees neither a Lebesgue null set of
interior neighbors nor any exceptional endpoint values.
In particular, an essential comparison bound suffices
at all other points when testing a possible strict maximum.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {δ x a A σ : ℝ} {k v u du f g w : ℝ → ℝ}

theorem excess_nonpos (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (first : a = 0 ∨ MomentOne (kernel k δ)) (hA : 0 ≤ A)
    (r : FluxData A a u du f g) (hu : ∀ x ∈ Icc (1:ℝ) 2, u x = 0)
    (sol : WeakEquation δ k v (load δ (kernel k δ) a f)) (hσ : |σ| = 1) :
    ∀ᵐ x ∂volume, x ∈ body δ → σ*v x + comparison σ (amplitude A δ) u x ≤ 0 := by
  have hK : 0 ≤ amplitude A δ := by unfold amplitude;positivity
  have test := comparison_test p hd r hK σ sol.toZeroTest hu
  have h := excess_zero p hd first hA r hσ sol test rfl
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico] at h
  filter_upwards [(ae_restrict_iff' measurableSet_Ico).mp h] with x hx
  intro hb
  rw [← restrict_val (comparison σ (amplitude A δ) u) hb]
  by_cases hL : x ∈ L
  · exact clip_zero.mp (hx hL)
  exact comparison_out hd.2 hK sol.zero hu σ x hL

theorem translated_order {q : ℝ → ℝ≥0} (p : Radial q δ) (w : ℝ → ℝ)
    (h : ∀ᵐ y ∂volume, y ∈ body δ → w y ≤ 0) (x : ℝ) :
    ∀ᵐ s ∂increments q,
      (x+s ∈ body δ → w (x+s) ≤ 0) ∧ (x-s ∈ body δ → w (x-s) ≤ 0) := by
  have left := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae h
  have right := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae h
  unfold increments
  apply (ae_withDensity_iff p.density.coe_nnreal_ennreal).mpr
  filter_upwards [left.filter_mono (ae_mono Measure.restrict_le_self),
    right.filter_mono (ae_mono Measure.restrict_le_self)] with s l r
  exact fun _ => ⟨r,l⟩

theorem jump_sign_ae {q : ℝ → ℝ≥0} (p : Radial q δ) (hx : x ∈ J)
    (h : ∀ᵐ y ∂volume, y ∈ body δ → w y ≤ 0) (pos : 0 < w x) :
    ∀ᵐ s ∂increments q, 0 ≤ HalfRow.jump w x s := by
  filter_upwards [translated_order p w h x,p.horizon.range] with s t hs
  have a := t.1 ⟨add_nonneg hx.1.le hs.1,add_le_add hx.2.le hs.2⟩
  unfold HalfRow.jump
  apply add_nonneg (sub_nonneg.mpr (a.trans pos.le))
  split
  next le =>
    exact sub_nonneg.mpr ((t.2 ⟨sub_nonneg.mpr le,by linarith [hx.2,hs.1,hs.2]⟩).trans pos.le)
  exact le_rfl

#print axioms excess_nonpos
#print axioms jump_sign_ae

end NonLocalLib.Application.N3.Mixed
