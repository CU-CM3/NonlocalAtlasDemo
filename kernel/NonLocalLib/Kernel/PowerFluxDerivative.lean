module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# First derivative of the real power flux including the origin
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerFlux

open Filter Topology Metric Set Real
open scoped Classical

def psi (p t : ℝ) := |t|^(p-2) * t
def dp (p t : ℝ) := (p-1) * |t|^(p-2)

variable {p : ℝ}

theorem odd (p t : ℝ) : psi p (-t) = -psi p t := by simp [psi]

theorem continuous_power (hp : 3 ≤ p) : Continuous (fun t : ℝ => |t|^(p-2)) :=
  continuous_abs.rpow_const (fun _ => .inr (by linarith))

theorem continuous_dp (hp : 3 ≤ p) : Continuous (dp p) :=
  continuous_const.mul (continuous_power hp)

theorem continuous_psi (hp : 3 ≤ p) : Continuous (psi p) := (continuous_power hp).mul continuous_id

theorem derivative (hp : 3 ≤ p) (t : ℝ) : HasDerivAt (psi p) (dp p t) t := by
  have h1 : 0 < p-2 := by linarith
  have hpos (s : ℝ) (hs : 0 < s) : HasDerivAt (psi p) (dp p s) s := by
    have hd := Real.hasDerivAt_rpow_const (x:=s) (p:=p-1) (.inl hs.ne')
    rw [show p-1-1=p-2 by ring] at hd
    rw [dp,abs_of_pos hs]
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with y hy
    rw [psi,abs_of_pos hy,← Real.rpow_add_one hy.ne',show p-2+1=p-1 by ring]
  rcases lt_trichotomy 0 t with ht|rfl|ht
  · exact hpos _ ht
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have he := ((continuous_power hp).continuousAt (x:=0)).continuousWithinAt (s:={0}ᶜ)
    have hz : dp p 0 = |(0:ℝ)|^(p-2) := by simp [dp,Real.zero_rpow h1.ne']
    rw [hz]
    apply he.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hn : y ≠ 0 := hy
    simp [psi,smul_eq_mul]
    field_simp
  have he := (hpos (-t) (by linarith)).comp t (hasDerivAt_id' t).neg
  have hh := he.neg
  have eq : - (psi p ∘ fun x => -x) = psi p := by
    funext x
    simp [odd]
  rw [eq] at hh
  simpa [dp] using hh

end NonLocalLib.Kernel.PowerFlux
