module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierOperator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · the two comparison inequalities on a possibly disconnected graph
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

variable {w : Vec d → ℝ≥0∞} {M T J : ℝ}

def outer (M δ β : ℝ) := (2*M+1)/δ^β

theorem maximum (hη : Radial η B) (hh : 0 < h) (hb : 0 < β) (hd : 0 < δ)
    (hm : 0 ≤ M) (hu : Barrier.solves z L g n η h w u)
    (hr : ∀ k, |u (node z L n k)| ≤ M) (ht : 0 ≤ T)
    (near : ∀ k, dist (node z L n k) (L i) ≤ J → |u (node z L n k)-g i| ≤ T)
    (strict : ∀ k, J < dist (node z L n k) (L i) → dist (node z L n k) (L i) < δ →
      node z L n k ∉ range L ∧ row z L n η h w (radial (L i) β) (node z L n k) < 0) :
    ∀ k, |u (node z L n k)-g i| ≤ outer M δ β * dist (node z L n k) (L i)^β + T := by
  let K := outer M δ β
  have hk : 0 < K := by unfold K outer; positivity
  let v := radial (L i) β
  let X := node z L n
  have hg : |g i| ≤ M := by rw [← hu.1 i]; exact hr (.inr i)
  intro k
  have one (m : ℝ) (hs : |m| = 1) : m*(u (X k)-g i) ≤ K*v (X k)+T := by
    obtain ⟨j,_,hmax⟩ := Finset.exists_max_image Finset.univ
      (fun j => m*u (X j)-K*v (X j)) ⟨k,Finset.mem_univ _⟩
    have he : |u (X j)-g i| ≤ K*v (X j)+T := by
      by_cases hn : dist (X j) (L i) ≤ J
      · have h0 : 0 ≤ v (X j) := Real.rpow_nonneg dist_nonneg _
        exact (near j hn).trans (le_add_of_nonneg_left (mul_nonneg hk.le h0))
      by_cases hf : δ ≤ dist (X j) (L i)
      · have hp : δ^β ≤ v (X j) := Real.rpow_le_rpow hd.le hf hb.le
        have hq := mul_le_mul_of_nonneg_left hp hk.le
        rw [show K*δ^β = 2*M+1 from div_mul_cancel₀ _ (by positivity)] at hq
        exact (abs_sub _ _).trans (by linarith only [hr j,hg,hq,ht])
      obtain ⟨hj,hv⟩ := strict j (lt_of_not_ge hn) (lt_of_not_ge hf)
      exact (comparison hη hh hu j hj hv m hk fun a => hmax a (Finset.mem_univ _)).elim
    have hj := le_abs_self (m*(u (X j)-g i))
    rw [abs_mul,hs,one_mul] at hj
    linarith only [he,hj,hmax k (Finset.mem_univ _)]
  apply abs_le.mpr
  constructor
  · change -(K*v (X k)+T) ≤ u (X k)-g i
    linarith only [one (-1) (by norm_num)]
  · simpa [X,K,v,radial] using one 1 (by norm_num)

end NonLocalLib.Application.G8.PowerBarrier
