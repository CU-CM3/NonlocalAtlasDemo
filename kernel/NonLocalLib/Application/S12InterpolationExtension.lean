module

public import NonLocalLib.Application.S12InterpolationZeroData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Smooth zero extension from the volume collar

For Theorem 4.8 the exact displacement is represented by
its zero extension. Smoothness and fourth derivative bounds
are required only on the open 2δ-neighborhood of Ω.
This is contained in the physical interaction domain
from §2.1, and includes a neighborhood of the boundary.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

def collar (Ω : Set (ι → ℝ)) (δ : ℝ) :=
  {x : ι → ℝ | ∃ y ∈ Ω, Real.sqrt (lengthSq (x-y)) < 2*δ}

def FourthOn (Ω : Set (ι → ℝ)) (U : Displacement ι) (B : ℝ) : Prop :=
  ∀ j i k l p, ∀ x ∈ Ω, |PD p (PD l (PD k (PD i (U j)))) x| ≤ B

omit [DecidableEq ι] in
theorem collar_nhds (hd : 0 < δ) (e : x ∈ closure Ω) : collar Ω δ ∈ 𝓝 x := by
  have op : IsOpen {y | Real.sqrt (lengthSq (x-y)) < 2*δ} :=
    isOpen_lt (by unfold lengthSq;fun_prop) continuous_const
  have mx : x ∈ {y | Real.sqrt (lengthSq (x-y)) < 2*δ} := by
    simp [lengthSq,hd]
  obtain ⟨y,hxy,hy⟩ := mem_closure_iff.mp e _ op mx
  have a : IsOpen {z | Real.sqrt (lengthSq (z-y)) < 2*δ} :=
    isOpen_lt (by unfold lengthSq;fun_prop) continuous_const
  exact mem_of_superset (a.mem_nhds (show x ∈ _ from hxy)) fun z hz => ⟨y,hy,hz⟩

omit [DecidableEq ι] [Fintype ι] in
theorem exterior_off (z : ExteriorZero Ω U) (j : ι) :
    EqOn (U j) 0 (closure Ω)ᶜ :=
  fun x hx => z j x (fun h => hx (subset_closure h))

theorem exterior_PD (a : EqOn u 0 (closure Ω)ᶜ) (i : ι) :
    EqOn (PD i u) 0 (closure Ω)ᶜ := by
  intro x hx
  have c := (update_deriv i x (x i)).continuousAt
  have e : line i u x =ᶠ[𝓝 (x i)] fun _ => (0 : ℝ) := by
    have b : update x i (x i) ∈ (closure Ω)ᶜ := by simpa using hx
    filter_upwards [c.eventually (isClosed_closure.isOpen_compl.mem_nhds b)] with t ht
    exact a ht
  unfold PD
  rw [e.deriv_eq,deriv_const]
  rfl

theorem extend_jet (hd : 0 < δ) (z : ExteriorZero Ω U)
    (d : ∀ j, ContDiffOn ℝ 4 (U j) (collar Ω δ))
    (b : FourthOn (collar Ω δ) U B) (hb : 0 ≤ B) : ∀ j, Jet (U j) B := by
  intro j
  have a := exterior_off z j
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ closure Ω
    · exact (d j).contDiffAt (collar_nhds hd hx)
    have h : U j =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact a hy
    exact contDiffAt_const.congr_of_eventuallyEq h
  intro i k l p x
  by_cases hx : x ∈ closure Ω
  · exact b j i k l p x (mem_of_mem_nhds (collar_nhds hd hx))
  have zero := exterior_PD (exterior_PD (exterior_PD (exterior_PD a i) k) l) p
  rw [zero hx,Pi.zero_apply,abs_zero]
  exact hb

#print axioms extend_jet

end NonLocalLib.Application.S12.Interpolation
