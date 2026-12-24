module

public import NonLocalLib.Application.N3EnergyAverage
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The long displacements in the mixed equation

Separate the two terms in each paired row at displacements
of length at least r. The remaining coefficient of v(x)
and the remaining integral against the state are continuous
throughout the open interval.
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

variable {q : ℝ → ℝ≥0} {r x b δ : ℝ} {v : ℝ → ℝ}

def coefficient (δ : ℝ) (q : ℝ → ℝ≥0) (r : ℝ) (x : ℝ) :=
  2*averaged q r (body δ) (fun _ => 1) x

def farValue (δ : ℝ) (q : ℝ → ℝ≥0) (r : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  2*averaged q r (body δ) v x

def travel (v : ℝ → ℝ) (b x s : ℝ) :=
  b - v (x+s) + if s ≤ x then b - v (x-s) else 0

def farDensity (δ : ℝ) (q : ℝ → ℝ≥0) (r : ℝ) (v : ℝ → ℝ) (b x : ℝ) :=
  (body δ).indicator (fun y => 2*cutoff q r (y-x)*(b-v y))

theorem density_integral (p : Radial q δ) (mono : AntitoneOn q (Ioi 0))
    (hr : 0 < r) (iv : IntegrableOn v (body δ)) (b x : ℝ) :
    Integrable (farDensity δ q r v b x) ∧
    (∫ y, farDensity δ q r v b x y) =
      coefficient δ q r x * b - farValue δ q r v x := by
  have i : IntegrableOn (fun _ => (1:ℝ)) (body δ) := integrableOn_const measure_Icc_lt_top.ne
  have a := (weighted_integrable p mono hr i x).const_mul (2*b)
  have d := (weighted_integrable p mono hr iv x).const_mul 2
  have e : (fun y => 2*cutoff q r (y-x)*(b-v y)) =
      fun y => 2*b*(cutoff q r (y-x)*1) - 2*(cutoff q r (y-x)*v y) := by
    funext y
    ring
  unfold farDensity coefficient farValue averaged
  rw [e,integral_indicator (body_meas _),integral_sub a d,
    integral_const_mul,integral_const_mul]
  exact ⟨(integrable_indicator_iff (body_meas δ)).mpr (a.sub d),by ring⟩

theorem shifted_density (p : Radial q δ) (hx : x ∈ J) (r b : ℝ) (v : ℝ → ℝ)
    (s : ℝ) (hs : 0 < s) :
    2*(q s : ℝ)*((Ici r).indicator (travel v b x) s) =
      farDensity δ q r v b x (x+s) + farDensity δ q r v b x (x-s) := by
  simp only [farDensity,indicator_apply,cutoff,add_sub_cancel_left,mem_Ici,
    show x-s-x = -s by ring,abs_neg,abs_of_pos hs]
  by_cases h : r ≤ s
  · simp only [h,↓reduceIte]
    by_cases small : s ≤ δ
    · have right : x+s ∈ body δ := ⟨add_nonneg hx.1.le hs.le,add_le_add hx.2.le small⟩
      have left : x-s ∈ body δ ↔ s ≤ x :=
        ⟨fun t => sub_nonneg.mp t.1,
          fun t => ⟨sub_nonneg.mpr t,by linarith [hx.2]⟩⟩
      simp only [right,left,↓reduceIte,travel]
      split <;> ring
    simp [p.supported _ (lt_of_not_ge small)]
  simp [h]

theorem far_formula (p : Radial q δ) (mono : AntitoneOn q (Ioi 0))
    (hr : 0 < r) (hx : x ∈ J) (iv : IntegrableOn v (body δ)) (b : ℝ) :
    IntegrableOn (travel v b x) (Ici r) (increments q) ∧
    (∫ s in Ici r, travel v b x s ∂increments q) =
      coefficient δ q r x * b - farValue δ q r v x := by
  obtain ⟨i,e⟩ := density_integral p mono hr iv b x
  obtain ⟨j,h⟩ := p.transfer (g := (Ici r).indicator (travel v b x))
    (((i.comp_add_left x).add (i.comp_sub_left x)).integrableOn)
    (shifted_density p hx r b v)
  rw [integral_indicator measurableSet_Ici] at h
  exact ⟨(integrable_indicator_iff measurableSet_Ici).mp j,h.trans ((halves i x).trans e)⟩

#print axioms far_formula

end NonLocalLib.Application.N3.Mixed
