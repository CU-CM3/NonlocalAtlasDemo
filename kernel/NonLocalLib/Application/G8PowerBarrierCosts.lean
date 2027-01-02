module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierChain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · energy cost of a single step through the dense neighborhood
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

variable [Fintype ι]

open Barrier

variable {c m : ℝ}

def floor (p α K : ℝ) := cutoffFloor p α / (2*K)^α

theorem floor_pos (hp : 0 < p) (hK : 1 ≤ K) (α : ℝ) : 0 < floor p α K := by
  have hk : 0 < K := by linarith
  exact div_pos (cutoffFloor_pos hp _) (by positivity)

theorem charged (H : Local L i γ f R p α b F D) (hK : 1 ≤ K) (hh : 0 < h)
    (hr : 2*K*h ≤ R) (hz : ENNReal.ofReal (1+h^(-α)) ≤ ζ)
    (hx : dist x (L i) ≤ K*h) :
    ENNReal.ofReal (floor p α K / h^α) ≤ capped L γ ζ x := by
  have hk : 0 < K := by linarith
  have ht : h ≤ 2*K*h := by linarith [mul_le_mul_of_nonneg_right hK hh.le]
  have ha : ENNReal.ofReal (1+(2*K*h)^(-α)) ≤ ζ := by
    apply le_trans _ hz
    exact ENNReal.ofReal_le_ofReal (add_le_add_right
      (Real.rpow_le_rpow_of_nonpos hh ht (neg_nonpos.mpr H.exponent)) _)
  rw [floor,show cutoffFloor p α / (2*K)^α / h^α =
    cutoffFloor p α / (2*K*h)^α by rw [Real.mul_rpow (by positivity) hh.le]; ring]
  exact weight_lower i H.scale H.exponent H.weight (by positivity) hr ha (by linarith)

theorem difference (H : Local L i γ f R p α b F D) (hη : Voids.Profile η) (hK : 1 ≤ K)
    (hh : 0 < h) (hr : 2*K*h ≤ R) (hz : ENNReal.ofReal (1+h^(-α)) ≤ ζ)
    (hn : 0 < n) (hc : 0 < c)
    (hm : 0 ≤ m) (he : graph z L n d η h (capped L γ ζ) u ≤ ENNReal.ofReal m)
    (j k : Fin n ⊕ ι) (hx : dist (node z L n j) (L i) ≤ K*h)
    (hy : dist (node z L n k) (L i) ≤ K*h)
    {S : Set (Vec d)} (hs : S ⊆ closedBall (node z L n j) h)
    (hs' : S ⊆ closedBall (node z L n k) h) (ht : c*n*h^d ≤ hits z n S) :
    |u (node z L n j)-u (node z L n k)| ≤
      constant m c (floor p α K)*Real.sqrt n*h^((1:ℝ)+α/2) := by
  have hf := floor_pos H.scale hK α
  have hb : 0 < floor p α K / h^α := by positivity
  have hw := rows_real hh hn hη (i := j) (j := k) rfl rfl hb.le
    (charged H hK hh hr hz hx) (charged H hK hh hr hz hy) hs hs' hm he
  exact rate hm hc hf hh (by positivity) (reduction (by positivity) hh hb.le ht hw)

end NonLocalLib.Application.G8.PowerBarrier
