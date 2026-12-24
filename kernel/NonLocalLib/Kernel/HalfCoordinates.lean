module

public import NonLocalLib.Kernel.HalfMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Returning from displacement to the physical integration variable

The body uses [0,1+δ] and the reflected correction uses (0,1+δ].
Changing one endpoint in either Lebesgue integral leaves it unchanged.
The convention also makes the displacement formula pointwise at s=x.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.HalfRow
open MeasureTheory Set Filter
open scoped NNReal

def spatial (δ : ℝ) (k : ℝ → ℝ≥0) (v : ℝ → ℝ) (x : ℝ) :=
  (Icc 0 (1+δ)).indicator (fun y => 2*(k |y-x| : ℝ)*(v x-v y))

def reflected (δ : ℝ) (k : ℝ → ℝ≥0) (f : ℝ → ℝ) (x : ℝ) :=
  (Ioc 0 (1+δ)).indicator (fun y => (k (x+y) : ℝ)*(y^2-x^2)*(f x+f y)/2)

variable {k : ℝ → ℝ≥0} {δ x s : ℝ} {v f : ℝ → ℝ}

theorem coordinates (p : Radial k δ) (v f : ℝ → ℝ)
    (hx : x ∈ Ico 0 1) (hs : 0 < s) :
    2 * (k s : ℝ) * (jump v x s + correction f x s) =
      spatial δ k v x (x+s) + spatial δ k v x (x-s) + reflected δ k f x (s-x) := by
  have h₁ := hx.1
  have h₂ := hx.2
  simp only [spatial,reflected,Set.indicator_apply,add_sub_cancel_left,
    show x-s-x = -s by ring, abs_neg, abs_of_pos hs, show x+(s-x) = s by ring]
  by_cases hd : δ < s
  · simp [p.supported _ hd]
  have small := le_of_not_gt hd
  have inside : x+s ∈ Icc 0 (1+δ) := ⟨by linarith,by linarith⟩
  rw [ite_eq_left inside]
  rcases le_or_gt s x with h|h
  · have i : x-s ∈ Icc 0 (1+δ) := ⟨by linarith,by linarith⟩
    have j : s-x ∉ Ioc 0 (1+δ) := fun m => by linarith [m.1]
    simp only [jump,correction,ite_eq_left h,ite_eq_left i,ite_eq_right j]
    ring
  · have i : x-s ∉ Icc 0 (1+δ) := fun m => by linarith [m.1]
    have j : s-x ∈ Ioc 0 (1+δ) := ⟨by linarith,by linarith⟩
    simp only [jump,correction,ite_eq_right h.not_ge,ite_eq_right i,ite_eq_left j]
    ring

theorem reflect_integral (hx : 0 ≤ x) (δ : ℝ) (k : ℝ → ℝ≥0) (f : ℝ → ℝ) :
    (∫ s in Ioi (0:ℝ), reflected δ k f x (s-x)) = ∫ y, reflected δ k f x y := by
  rw [← integral_indicator measurableSet_Ioi,
    ← integral_sub_right_eq_self (reflected δ k f x) x]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  by_cases hs : 0 < s
  · exact Set.indicator_of_mem hs _
  · have bad : s-x ∉ Ioc 0 (1+δ) := fun m => by linarith [m.1]
    rw [Set.indicator_of_notMem (show s ∉ Ioi (0:ℝ) from hs)]
    exact (Set.indicator_of_notMem bad _).symm

/-- Pointwise mixed equation for a compactly supported even kernel.
The row assumptions are on the original variable y. -/
structure MixedEquation (δ : ℝ) (k : ℝ → ℝ≥0) (v f : ℝ → ℝ)
    (Ω : Set ℝ := Ico 0 1) : Prop where
  finite : ∀ x ∈ Ω, Integrable (spatial δ k v x)
  correction : ∀ x ∈ Ω, Integrable (reflected δ k f x)
  equation : ∀ x ∈ Ω, (∫ y, spatial δ k v x y) = f x - ∫ y, reflected δ k f x y

theorem MixedEquation.to_increments {Ω : Set ℝ}
    (e : MixedEquation δ k v f Ω) (p : Radial k δ) (sub : Ω ⊆ Ico 0 1) :
    Solves (increments k) v f Ω := by
  let convertRow (x : ℝ) (hx : x ∈ Ω) :=
    p.transfer (g := fun s => jump v x s + HalfRow.correction f x s)
      (F := fun s => spatial δ k v x (x+s) + spatial δ k v x (x-s) + reflected δ k f x (s-x))
      ((((e.finite x hx).comp_add_left x).add ((e.finite x hx).comp_sub_left x)).add
        ((e.correction x hx).comp_sub_right x)).integrableOn (fun _ hs => coordinates p v f (sub hx) hs)
  refine ⟨fun x hx => (convertRow x hx).1, ?_⟩
  intro x hx
  have i := e.finite x hx
  have j := e.correction x hx
  have main : IntegrableOn (fun s => spatial δ k v x (x+s) + spatial δ k v x (x-s))
      (Ioi 0) := ((i.comp_add_left x).add (i.comp_sub_left x)).integrableOn
  rw [(convertRow x hx).2, integral_add main (j.comp_sub_right x).integrableOn,
    halves i x,reflect_integral (sub hx).1 δ k f,e.equation x hx,
    sub_add_cancel]

end NonLocalLib.Kernel.HalfRow
