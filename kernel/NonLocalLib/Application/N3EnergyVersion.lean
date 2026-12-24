module

public import NonLocalLib.Application.N3EnergyRepresentative
public import NonLocalLib.Application.N3EnergyCongruence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The continuous interior representative

For a bounded L² class solving the weak mixed equation,
the pointwise values in the open interval are fixed by
the local limits of this very class. The proof does not
take an independently continuous solution for comparison.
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

variable {k v V W F : ℝ → ℝ} {δ M : ℝ}

/-- The representative vanishes outside Ω. Its values inside
Ω are both continuous and recovered from the original class.
No assertion is made about continuity across the endpoints. -/
structure InteriorVersion (δ : ℝ) (k v F V : ℝ → ℝ) : Prop extends WeakEquation δ k V F where
  agrees : v =ᵐ[μ] V
  cont : ContinuousOn V J
  exterior : ∀ x ∉ J, V x = 0
  limit : ∀ x ∈ J, Tendsto v (nearAE x) (𝓝 (V x))

theorem continuous_eq (c : ContinuousOn V J) (d : ContinuousOn W J)
    (e : V =ᵐ[μ] W) : EqOn V W J := by
  have a : ∀ᵐ y ∂μ, |V y - W y| ≤ 0 := by
    filter_upwards [e] with y hy
    simp [hy]
  intro x hx
  have h := lift_bound (c.sub d).abs a x hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem InteriorVersion.unique (h : InteriorVersion δ k v F V)
    (c : ContinuousOn W J) (eq : v =ᵐ[μ] W) : EqOn V W J :=
  continuous_eq h.cont c (h.agrees.symm.trans eq)

theorem InteriorVersion.ext (h : InteriorVersion δ k v F V)
    (j : InteriorVersion δ k v F W) : V = W := by
  funext x
  by_cases hx : x ∈ J
  · exact h.unique j.cont j.agrees hx
  exact (h.exterior x hx).trans (j.exterior x hx).symm

theorem weak_continuous (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : δ ∈ Ioc (0:ℝ) 1) (sol : WeakEquation δ k v F)
    (cont : ContinuousOn F J) (bound : ∃ C : ℝ, ∀ y ∈ J, |F y| ≤ C)
    (hv : ∀ᵐ x ∂μ, |v x| ≤ M) (hm : 0 ≤ M) :
    ∃! V, InteriorVersion δ k v F V := by
  obtain ⟨w,sw,e,h⟩ := bounded_version sol hv hm
  obtain ⟨U,c,eq,out,l⟩ := continuous_version
    (fun _ hx => oscillation p mono hd sw cont bound h hx)
  have m : Measurable U := by
    have i : Measurable ((J).piecewise U 0) :=
      c.measurable_piecewise continuous_zero.continuousOn measurableSet_Ioo
    have b : (J).piecewise U 0 = U := by
      funext x
      simp only [Set.piecewise]
      split
      · rfl
      next hx => exact (out x hx).symm
    rw [b] at i
    exact i
  have s := sol.congr m (fun x hx => out x (fun y => hx (Ioo_subset_Ico_self y))) (e.trans eq)
  have t (x : ℝ) (hx : x ∈ J) : Tendsto v (nearAE x) (𝓝 (U x)) := by
    refine (l x hx).congr' ?_
    exact (zero_congr sol.zero sw.zero e).symm.filter_mono inf_le_right
  have u : InteriorVersion δ k v F U := ⟨s,e.trans eq,c,out,t⟩
  exact ⟨U,u,fun _ b => b.ext u⟩

#print axioms weak_continuous
#print axioms InteriorVersion.unique

end NonLocalLib.Application.N3.Mixed
