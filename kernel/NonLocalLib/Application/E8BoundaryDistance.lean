module

public import NonLocalLib.Application.E8BoundaryTube
public import NonLocalLib.Application.E8BoundaryProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A plateau cutoff built from the distance function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

def cut (S : Set X) (δ : ℝ) (x : X) := min 1 (max 0 (2-infDist x S/δ))

theorem cut_one (hd : 0 < δ) (hn : S.Nonempty) (hx : x ∈ thickening δ S) :
    cut S δ x = 1 := by
  apply min_eq_left
  have h := (div_lt_one hd).mpr ((mem_thickening_iff_infDist_lt hn).mp hx)
  exact le_max_of_le_right (by linarith)

theorem cut_taper (hd : 0 < δ) (hn : S.Nonempty) :
    Taper δ (thickening (2*δ) S) (cut S δ) := by
  constructor
  · exact (continuous_const.min (continuous_const.max
      (continuous_const.sub ((continuous_infDist_pt S).div_const δ)))).measurable
  · intro x
    exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  · intro x y
    have hl := (lipschitz_infDist_pt S).dist_le_mul x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hl
    unfold cut
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_
      ((abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)))
    · simpa using div_nonneg dist_nonneg hd.le
    · simpa using div_nonneg dist_nonneg hd.le
    rw [sub_sub_sub_cancel_left,abs_sub_comm,← sub_div,abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_right hl hd.le
  · intro x hx
    rw [mem_thickening_iff_infDist_lt hn,not_lt] at hx
    have hh := (le_div_iff₀ hd).mpr hx
    rw [cut,max_eq_left (by linarith),min_eq_right zero_le_one]

theorem cut_abs (hd : 0 < δ) (hn : S.Nonempty) (x : X) : |cut S δ x| ≤ 1 := by
  have hx := (cut_taper hd hn).values x
  rw [abs_of_nonneg hx.1]; exact hx.2

theorem constant_domain [NeZero n] (hs : 0 < s) (hl : s < 1) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : Ω.Nonempty) : (fun _ : X => (1:ℝ)) ∈ H s Ω := by
  refine ⟨cut Ω 1,((cut_taper one_pos hn).global hs hl one_pos isOpen_thickening.measurableSet
    hb.thickening.measure_lt_top.ne).1,?_⟩
  have he : ∀ x ∈ Ω, cut Ω 1 x = 1 :=
    fun _ hx => cut_one one_pos hn (self_subset_thickening one_pos Ω hx)
  exact ae_restrict_of_forall_mem ho.measurableSet he

end NonLocalLib.Application.E8.Boundary
