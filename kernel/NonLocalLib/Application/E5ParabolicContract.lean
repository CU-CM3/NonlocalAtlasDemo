module

public import NonLocalLib.Application.E5ParabolicGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A strict contraction on backward cylinders for sufficiently fine grids
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1
local notation "bond" => jumps μ 1 c
variable {G P T : Energy (jumps μ 1 c)} {D₁ W₀ W₁ : E → ℝ}

variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable {b' t₀ t₁ α₀ ξ : ℝ}

variable (hd : Reduction μ q ε δ)

variable (hc : Plan μ c K p q (leftMass μ p) κ ε)
    (hw : Cutoffs μ c K) (hr : 0 < R) (hh : 0 < h)
    (hA : 0 < A) (hu : Track μ p c h U V)

include hd hc hw hr hh hA hu

theorem contract (hb : A ≤ b) (ht : span p b κ R ≤ t) (hf : h ≤ span p b κ R / 4)
    (hC : Cylinder μ z p κ ε R b A t h V) :
    ∃ b', (1-δ)*A ≤ b' ∧
      span p b' κ (R/8) ∈ Icc (fraction p * span p b κ R) (span p b κ R / 4) ∧
      Cylinder μ z p κ ε (R/8) b' ((1-δ)*A) t h V := by
  obtain ⟨φ,ψ,hφ,hψ⟩ := hw.nested z hr
  let k := first h (t-span p b κ R)
  obtain ⟨e,j,hs,hI⟩ := choose_side hφ hr (hu.profile k).state hc.exponents.1 hA hb
  obtain ⟨hb',ha'⟩ := hs.bounds hd.pos hd.cap hA hb
  have hT := span_shrink hc.exponents.1 hc.length hr (hA.trans_le hb) hb'
  refine ⟨_,ha',hT,?_⟩
  intro i hi
  have hi' : i*h ∈ Icc (t-span p b κ R/4) t :=
    ⟨(sub_le_sub_left hT.2 t).trans hi.1,hi.2⟩
  obtain ⟨n,he,hn,hj⟩ := grid_slice hh ht hf hi'
  have hV : ∀ l ≤ n, Band μ z R b A ε (V (k+l)) := fun l hl => hC _ (hj l hl)
  subst i
  have hv := hV n le_rfl
  exact hv.recenter hd hc.gain hr hA (hu.profile (k+n)).pressure_bound hs
    (hc.improve (U:=fun l => U (k+l)) (V:=fun l => V (k+l)) (n:=n)
      hφ hr hh hA hb hs (hu.drop k) hV hI hψ hn)

#print axioms contract

end NonLocalLib.Application.E5Parabolic
