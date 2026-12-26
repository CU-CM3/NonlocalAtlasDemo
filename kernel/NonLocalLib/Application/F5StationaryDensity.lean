module

public import NonLocalLib.Application.F5StationaryDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, uniform density at every two-phase point

If one phase occupies too little volume, apply a geometric decay
on nested closed balls retaining a common positive inner radius.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

open NonLocalLib.Application.F5Density (Boundary)

def ratio (n : ℕ) (L : ℝ) := min (1:ℝ) ((1/2:ℝ)^n / (4*L))

def lowerVolume (n : ℕ) (L : ℝ) := (ratio n L / 16)^n * unitVolume n / 2

theorem ratio_bounds (n : ℕ) (hL : 0 < L) : ratio n L ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold ratio; positivity,min_le_left _ _⟩

theorem lowerVolume_pos (n : ℕ) (hL : 0 < L) : 0 < lowerVolume n L := by
  have hv := unitVolume_pos n
  have hη := (ratio_bounds n hL).1
  unfold lowerVolume
  positivity

theorem Approx.iterate_small (m : Approx b Ω E) (he : MeasurableSet E)
    (hL : 0 < L) (hb : slopeBound L) (hr : 0 < r) (hR : 0 < R)
    (hx : closedBall x (r+R/4) ⊆ Ω)
    (hsmall : diskMass E x (r+R/4) ≤ lowerVolume n L * R^n) :
    diskMass E x r ≤ lowerVolume n L * (R/2)^n := by
  have hη := ratio_bounds n hL
  have ht : 4*L*ratio n L ≤ (1/2:ℝ)^n :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  have heq : r+4*(R/16) = r+R/4 := by ring
  have hu : diskMass E x (r+4*(R/16)) ≤ (ratio n L*(R/16))^n * unitVolume n / 2 := by
    rw [heq,show ratio n L*(R/16) = ratio n L /16 * R by ring,mul_pow]
    unfold lowerVolume at hsmall
    linarith
  have hv := m.decay he hL hb hr (by positivity : 0 < R/16)
    (by rw [heq]; exact hx) hη hu
  rw [heq] at hv
  refine hv.trans ((mul_le_mul ht hsmall (disk_nonneg _ _ _) (by positivity)).trans ?_)
  rw [show R/2 = (1/2:ℝ)*R by ring,mul_pow]
  exact le_of_eq (by ring)

theorem Approx.phase_volume [NeZero n] (m : Approx b Ω E) (he : MeasurableSet E)
    (hL : 0 < L) (hb : slopeBound L) (hR : 0 < R)
    (hx : closedBall x R ⊆ Ω) (hxe : Boundary x E) :
    lowerVolume n L * R^n ≤ diskMass E x R := by
  by_contra! hh
  let T (i : ℕ) := R*(1/2:ℝ)^i
  have hp (i : ℕ) : 0 < T i := by unfold T; positivity
  have hq (i : ℕ) : T i ≤ R := mul_le_of_le_one_right hR.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hl : Tendsto T atTop (𝓝 0) := by
    unfold T
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul R
  have hs (i : ℕ) : diskMass E x (R/2+T i/2) ≤ lowerVolume n L * (T i)^n := by
    induction i with
    | zero => simpa [T,add_halves] using hh.le
    | succ i ih =>
      rw [show T (i+1) = T i/2 by unfold T; rw [pow_succ]; ring]
      apply m.iterate_small he hL hb (by linarith [hp i]) (hp i)
      · exact (closedBall_subset_closedBall (by linarith [hq i])).trans hx
      rwa [show R/2+T i/2/2+T i/4 = R/2+T i/2 by ring]
  have hm : diskMass E x (R/2) ≤ 0 := by
    have ht := (hl.pow n).const_mul (lowerVolume n L)
    rw [zero_pow (NeZero.ne n),mul_zero] at ht
    exact ge_of_tendsto ht (Eventually.of_forall fun i =>
      (disk_mono E x (show R/2 ≤ R/2 + T i/2 by linarith [hp i])).trans (hs i))
  have hpos := (hxe _ (half_pos hR)).1.trans_le
    (measure_mono (inter_subset_inter_right E ball_subset_closedBall))
  exact (not_lt.mpr hm) (ENNReal.toReal_pos hpos.ne' (disk_finite _ _ _))

#print axioms Approx.phase_volume

end NonLocalLib.Application.F5.ClassicalArea
