module

public import NonLocalLib.Application.I6MatrixLoad
public import NonLocalLib.Application.I6DenseTrials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · One shift for the whole dense family

The shift absorbs the first derivative of the matrix and the bounded potential. All constants are fixed before the trial is chosen.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form.Entries
variable {D : Form T B A} (M : D.Entries) {E : Axes d}
    {f : Field d} (p : E.Test f.u) (hx : E.region T)

def price := A * ((d:ℝ)^2*M.l + (d:ℝ)^3 * (2*M.l))
def shift := 1 + 4*M.price^2 + 4*(A^2)^2
def upperCost := (d:ℝ)^2*M.R₀ + (d:ℝ)^2*M.l + A + 1

theorem shift_one : 1 ≤ M.shift := by
  unfold shift
  linarith only [sq_nonneg M.price,sq_nonneg (A^2)]

theorem shift_pos : 0 < M.shift := zero_lt_one.trans_le M.shift_one

theorem absorb (ha : 1 ≤ A) (u g t s r : ℝ)
    (h : t^2 ≤ A * r + M.price*g*t + A^2*u*t) :
    t^2 + 2*M.shift*g^2 + M.shift^2*u^2 ≤
      (4*A)*(r + M.shift*s^2 + M.shift*g^2 + M.shift^2*u^2) := by
  have hg : 0 ≤ (M.shift-4*M.price^2)*g^2 := by
    apply mul_nonneg _ (sq_nonneg _)
    unfold shift
    linarith [sq_nonneg (A^2)]
  have hu : 0 ≤ (M.shift^2-4*(A^2)^2)*u^2 := by
    apply mul_nonneg _ (sq_nonneg _)
    have hm : 4*(A^2)^2 ≤ M.shift := by unfold shift; linarith [sq_nonneg M.price]
    exact sub_nonneg.mpr (hm.trans (le_self_pow₀ M.shift_one (by decide)))
  have hh := mul_nonneg (sub_nonneg.mpr ha) (add_nonneg
    (mul_nonneg M.shift_pos.le (sq_nonneg g)) (mul_nonneg (sq_nonneg M.shift) (sq_nonneg u)))
  have hs := mul_nonneg (mul_nonneg (zero_le_one.trans ha) M.shift_pos.le) (sq_nonneg s)
  linarith only [h,hg,hu,hh,hs,sq_nonneg (t-2*M.price*g),sq_nonneg (t-2*A^2*u),
    sq_nonneg t,mul_nonneg M.shift_pos.le (sq_nonneg g),mul_nonneg (sq_nonneg M.shift) (sq_nonneg u)]

theorem energy (v : F) (hb : B.inc v = readField T f.cont)
    (hg : D.grad v = readField T f.cgrad) :
    mass T (traceD f.u)^2 + 2*M.shift*‖D.grad v‖^2 + M.shift^2*‖B.inc v‖^2 =
      ‖Axes.imageD M.shift T f‖^2 := by
  have he := D.lap_energy (Axes.image_weak (m:=M.shift) D hb hg)
  have hh : Axes.imageD M.shift T f - M.shift • B.inc v = -(readField T (lap_cont f)) := by
    rw [Axes.imageD,hb,sub_right_comm,sub_self,zero_sub]
  rw [hh,norm_neg,mass_read] at he
  rw [trace_lap]
  exact he

#print axioms absorb
#print axioms energy

end Form.Entries

end NonLocalLib.Application.I6.Graded.Fifth
