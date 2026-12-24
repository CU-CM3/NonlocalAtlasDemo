module

public import NonLocalLib.Application.N3EnergyPhysical
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Interior translated comparison tests

Fix a small interval around a point of the open bar.
A positive quadratic penalty forces the test comparing a
field with its translate to vanish away from that interval.
The translated test vanishes there up to the same shift.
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

variable {x R y h b s ε M B δ : ℝ} {v η : ℝ → ℝ}

structure Window (x R : ℝ) : Prop where
  radius : 0 < R
  interior : ∀ y, |y-x| ≤ 5*R → y ∈ J

theorem has_window (hx : x ∈ J) : ∃ R, Window x R := by
  let R := min x (1-x) / 6
  refine ⟨R,by unfold R;exact div_pos (lt_min hx.1 (sub_pos.mpr hx.2)) (by norm_num),?_⟩
  intro y hy
  unfold R at hy
  obtain ⟨a,b⟩ := abs_le.mp hy
  exact ⟨by linarith [min_le_left x (1-x),hx.1],
    by linarith [min_le_right x (1-x),hx.2]⟩

def penalty (x ε B y : ℝ) := ε + B*(y-x)^2

def excess (v : ℝ → ℝ) (x ε B h y : ℝ) :=
  v (y+h) - v y - penalty x ε B y

def probe (v : ℝ → ℝ) (x ε B h y : ℝ) := clip (excess v x ε B h y)

def move (b : ℝ) (η : ℝ → ℝ) := fun y => η (y-b)

def Supported (η : ℝ → ℝ) (x R : ℝ) : Prop :=
  ∀ y : ℝ, R ≤ |y-x| → η y = 0

structure Setup (v : ℝ → ℝ) (x R ε B M : ℝ) : Prop extends Window x R where
  bounded : ∀ y, |v y| ≤ M
  tolerance : 0 < ε
  curvature : 0 < B
  edge : 2*M ≤ B*R^2

theorem setup_exists (hx : x ∈ J) (hv : ∀ y, |v y| ≤ M) (he : 0 < ε) :
    ∃ R B, Setup v x R ε B M := by
  obtain ⟨r,hr⟩ := has_window hx
  have hm := (abs_nonneg _).trans (hv x)
  have hp := hr.radius
  refine ⟨r,2*M/r^2+1,hr,hv,he,by positivity,?_⟩
  rw [add_mul,div_mul_cancel₀ _ (sq_pos_of_pos hp).ne']
  linarith [sq_nonneg r]

theorem Setup.support (a : Setup v x R ε B M) (h : ℝ) :
    Supported (probe v x ε B h) x R := by
  intro y hy
  have l := (abs_le.mp (a.bounded y)).1
  have u := (abs_le.mp (a.bounded (y+h))).2
  have b := pow_le_pow_left₀ a.radius.le hy 2
  rw [sq_abs] at b
  apply clip_zero.mpr
  unfold excess penalty
  linarith only [l,u,a.tolerance,a.edge,mul_le_mul_of_nonneg_left b a.curvature.le]

theorem probe_meas (hv : Measurable v) (x ε B h : ℝ) : Measurable (probe v x ε B h) := by
  unfold probe clip excess penalty
  fun_prop

theorem Supported.move (hη : Supported η x R) (hb : |b| ≤ R) :
    Supported (move b η) x (2*R) := by
  intro y hy
  apply hη
  rcases le_abs.mp hy with h|h
  · exact le_abs.mpr (.inl (by linarith [(abs_le.mp hb).2]))
  exact le_abs.mpr (.inr (by linarith [(abs_le.mp hb).1]))

theorem Window.outside (w : Window x R) (hη : Supported η x (2*R))
    (y : ℝ) (hy : y ∉ L) : η y = 0 :=
  hη y (le_of_not_gt fun lt => hy (Ioo_subset_Ico_self (w.interior _ (by linarith [w.radius]))))

theorem Setup.square (a : Setup v x R ε B M) (m : Measurable v)
    (hb : |b| ≤ R) (h : ℝ) : Square (move b (probe v x ε B h)) := by
  have e : Measurable (move b (probe v x ε B h)) :=
    (probe_meas m x ε B h).comp (measurable_id.sub_const _)
  refine ⟨e,?_⟩
  have i : Integrable ((L).indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
  apply i.mono' (e.pow_const (2:ℕ)).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases ht : t ∈ L
  · rw [indicator_of_mem ht]
    exact pow_le_one₀ (clip_nonneg _) (clip_le _)
  rw [indicator_of_notMem ht,a.toWindow.outside ((a.support h).move hb) t ht]
  norm_num

#print axioms Setup.square

end NonLocalLib.Application.N3.Mixed
