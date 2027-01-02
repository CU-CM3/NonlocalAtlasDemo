module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierChain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · a finite scale independent net for all the intermediate centers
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

def center (o : Vec d) (h : ℝ) (v : Vec d) := o+h • v

def Grid (d : ℕ) (K : ℝ) (t : Finset (Vec d)) :=
  (∀ v ∈ t, ‖v‖ ≤ K) ∧ ∀ a : Vec d, ‖a‖ ≤ K → ∃ v ∈ t, dist a v < 1/8

theorem grid (d : ℕ) (K : ℝ) : ∃ t, Grid d K t := by
  obtain ⟨t,ht,hf,hu⟩ := (isCompact_closedBall (0:Vec d) K).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/8)
  refine ⟨hf.toFinset,?_,?_⟩
  · intro v hv
    simpa [mem_closedBall] using ht (hf.mem_toFinset.mp hv)
  · intro a ha
    obtain ⟨v,hv,he⟩ := mem_iUnion₂.mp (hu (by simpa [mem_closedBall] using ha : a ∈ _))
    exact ⟨v,hf.mem_toFinset.mpr hv,mem_ball.mp he⟩

theorem shift (o : Vec d) (hh : 0 < h) (v : Vec d) : dist (center o h v) o = h*‖v‖ := by
  rw [dist_eq_norm,center,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hh.le]

theorem fill {t : Finset (Vec d)} {c : ℝ} (ht : Grid d K t) (hh : 0 < h)
    (hl : ∀ v ∈ t, c*n*h^d ≤ Barrier.hits z n (ball (center o h v) (h/4/2))) :
    Dense z n o h K c := by
  intro a ha
  let y := Debias.delta h o a
  have hy : ‖y‖ ≤ K := by rw [show ‖y‖ = _ from Debias.norm_delta hh o a,div_le_iff₀ hh]; exact ha
  obtain ⟨v,hv,hav⟩ := ht.2 y hy
  have he : a = o+h • y := by
    unfold y Debias.delta
    rw [smul_smul,mul_inv_cancel₀ hh.ne',one_smul,add_sub_cancel]
  have hc : dist a (center o h v) < h/8 := by
    rw [he,center,dist_add_left,dist_smul₀,Real.norm_of_nonneg hh.le]
    linarith [mul_lt_mul_of_pos_left hav hh]
  refine ⟨_,?_,hl v hv⟩
  intro x hx
  rw [mem_ball] at hx ⊢
  linarith only [hx,hc,dist_triangle x (center o h v) a,dist_comm a (center o h v)]

end NonLocalLib.Application.G8.PowerBarrier
