module

public import NonLocalLib.Application.F5LimitProbe
public import NonLocalLib.Application.F5LimitFubini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of truncated kernels including the cut sphere
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}

variable [FiniteDimensional ℝ H]

theorem Frame.cut_limit {Z : ℕ → X} (h : Frame e L) (y : H)
    (hz : Tendsto Z atTop (𝓝 (L y))) (hb : ∀ i, ‖y‖ ≤ ‖Z i‖)
    (s : ℝ) (ht : 0 < t) :
    Tendsto (fun j => cut s t (Z j)) atTop (𝓝 (Planar.weight s t y)) := by
  have hn : Tendsto (fun i => ‖Z i‖) atTop (𝓝 ‖y‖) := by
    simpa only [L.norm_map] using hz.norm
  by_cases hu : t ≤ ‖y‖
  · have hlim := hn.rpow_const (p:=Planar.exponent H s)
      (Or.inl (ht.trans_le hu).ne')
    simpa only [cut,Planar.weight,ite_eq_left hu,ite_eq_left (hu.trans (hb _)),h.power] using hlim
  have hh : ∀ᶠ j in atTop, ‖Z j‖ < t := hn.eventually (eventually_lt_nhds (not_le.mp hu))
  rw [Planar.weight,ite_eq_right hu]
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
  exact hh.mono fun j hj => by simp [cut,not_le.mpr hj]

theorem Frame.shell_limit {v : ℕ → X} {b : ℕ → ℝ} (h : Frame e L)
    (hv : Tendsto v atTop (𝓝 e)) (hb : Tendsto b atTop (𝓝 0))
    (s : ℝ) (ht : 0 < t) (hr : 0 < R) (y : H) (l : ℝ) :
    Tendsto (fun j => shell s t R (probe L e (v j) (b j) y l)) atTop
      (𝓝 (Planar.weight s t y - Planar.weight s R y)) :=
  (h.cut_limit y (h.probe_limit hv hb y l) (fun _ => h.shorter _ _ _ _) s ht).sub
    (h.cut_limit y (h.probe_limit hv hb y l) (fun _ => h.shorter _ _ _ _) s hr)

end NonLocalLib.Application.F5.Passage
