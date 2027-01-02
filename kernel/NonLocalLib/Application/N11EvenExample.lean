module

public import NonLocalLib.Application.N11EvenUpper
public import NonLocalLib.Kernel.CornerPartition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — two opposite behaviors on the same domain

Take depth zero in the same grid used for the counterexample. All
diameters coincide and both spectral ratios now have order N^s. The
domain, boundary formula, exponent and basis convention are unchanged.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Refined

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Corner NonLocalLib.Kernel.Corner.Grid Triangulation

variable {s : ℝ} {m : ℕ}

theorem grid_reproduces (hm : 1 ≤ m) (n : ℕ) :
    Reproduces (functionAt (n:=n) hm) (center .tip 1) (1/160) := by
  intro x hx
  have hd : x ∈ closedBall (center .tip 1) (2*1/64) :=
    mem_closedBall.mpr (by linarith [mem_ball.mp hx])
  exact Grid.partition n ((expand_mem hm).mpr (tile_inball .tip zero_lt_one hd))

theorem outer_count (k : ℕ) : k ≤ Fintype.card (Label (k+1) 0) := by
  let f (i : Fin k) : Label (k+1) 0 := .inr ⟨i.val+2,0,by omega,by omega⟩
  have hi : Function.Injective f := by
    intro i j h
    have he : i.val+2 = j.val+2 := congrArg Extra.i (Sum.inr.inj h)
    exact Fin.ext (by omega)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi

def domainCap := 1 + volume.real (tile .tip 1)

theorem even_bounds (hp : 0 < s) (ht : 2*s < 1) (hm : 1 ≤ m) :
    let N := (Fintype.card (Label m 0):ℝ)^s
    let L := lowerGain 2 (2*s) 64 (1/160) 1 domainCap * N
    let U := evenCost 2 s 64 * N
    spectralRatio (matrix s hm 0) ∈ Icc L U ∧
    spectralRatio (preconditioned s hm 0) ∈ Icc L U := by
  have hl : s < 1 := by linarith
  have hs : 2*s < ((2:ℕ):ℝ) := by norm_num; linarith
  have hc := half_pos (normalizer_pos (d:=2) hp hl)
  let M := triangulation hm 0 ht
  have hV : volume.real M.body ≤ domainCap := by
    rw [show M.body = tile .tip 1 from fixed_domain hm _ ht]
    exact le_add_of_nonneg_left zero_le_one
  have hv : 0 < domainCap := by unfold domainCap; positivity
  have hQ : 2/(m:ℝ) ≤ 1 * (2*scale 0/m) := by simp
  have he := M.lower_ratios hp hs hl hc (by norm_num : (0:ℝ) < 1/160)
    zero_lt_one hv hQ hV (fun _ => ⟨_,grid_reproduces hm 0⟩)
  have M' := M
  simp only [scale_zero,mul_one] at M'
  have hf := even_upper M' hp hs hl hc
  have hi := M.mesh.entries_positive (show 0 < 2*s by positivity) hs (by linarith) hc
  have hR : spectralRatio (preconditioned s hm 0) =
      spectralRatio (symmetricStiffness (2*s) (normalizer 2 s/2) (functionAt (n:=0) hm)) := by
    unfold spectralRatio preconditioned
    rw [left_spectrum hi]
  rw [hR]
  simp only [Nat.cast_ofNat,show 2*s/2=s by ring] at he hf
  exact ⟨⟨he.1,hf.1⟩,⟨he.2,hf.2⟩⟩

-- claim: N11-t5@2
/-- On the unit triangle with no extra corner layers, both inequalities
are sharp in order. This is the depth-zero subfamily of the same explicit
construction as the graded obstruction. -/
theorem even_orders (hp : 0 < s) (ht : 2*s < 1) :
    Tendsto (fun k => largest (k+1)) atTop (𝓝 0) ∧
    Tendsto (fun k => Fintype.card (Label (k+1) 0)) atTop atTop ∧
    (∀ k, let M := triangulation (valid k) 0 ht
      M.body = tile .tip 1 ∧ ∀ i, diam (M.T i) = largest (k+1)) ∧
    ∃ L > (0:ℝ), ∃ U > (0:ℝ), ∀ k,
      let N := (Fintype.card (Label (k+1) 0):ℝ)^s
      spectralRatio (matrix s (valid k) 0) ∈ Icc (L*N) (U*N) ∧
      spectralRatio (preconditioned s (valid k) 0) ∈ Icc (L*N) (U*N) := by
  refine ⟨level_limit √2,tendsto_atTop_mono outer_count tendsto_id,?_,
    _,lowerGain_pos 2 (2*s) (by norm_num : (0:ℝ)<64) (by norm_num : (0:ℝ)<1/160)
      zero_lt_one (by unfold domainCap; positivity : 0 < domainCap),
    _,evenCost_pos 2 s (by norm_num : (0:ℝ)<64),fun k => even_bounds hp ht (valid k)⟩
  intro k
  refine ⟨fixed_domain (valid k) 0 ht,fun i => ?_⟩
  obtain ⟨hl,hu⟩ := exact_sizes (valid k) 0 ht
  simp only [scale_zero,mul_one] at hl
  exact le_antisymm (hu.2 ⟨i,rfl⟩) (hl.2 ⟨i,rfl⟩)

#print axioms grid_reproduces
#print axioms even_orders

end NonLocalLib.Application.N11.Critical.Refined
