module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7WindowChain
public import NonLocalLib.Kernel.WindowExtrema
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · All free values stay close to the same local average
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

open Window GraphGame

variable {n : ℕ} (z : Fin n → UnitAddCircle) {h : ℝ} {u : Vert n → ℝ}

def spread (n : ℕ) (h : ℝ) := (1+(count h:ℝ))*cost n h

theorem spread_bound (hn : 0 < n) (hh : 0 < h) (ht : h ≤ 1) (hp : populated z h)
    (hu : equation z h u) (i : Fin n) : |free u i - mean z h u 0| ≤ spread n h := by
  let _ : Nonempty (Fin n) := ⟨i⟩
  have hc := joins z hn hh ht hp
  have hm (l : ℕ) (hl : l < count h) :
      |mean z h u l - mean z h u 0| ≤ count h * cost n h :=
    (chain_bound z hn hh ht hp hu l hl).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hl.le) (cost_pos hn hh).le)
  unfold spread
  rw [add_mul,one_mul]
  apply abs_le.mpr
  constructor
  · obtain ⟨j,hj⟩ := min_hit (free u)
    have hmin (s : Fin n) : free u j ≤ free u s := by
      rw [← hj]; exact lo_le _ _
    obtain ⟨l,hl,he⟩ := covering hh ht (z j)
    have hs := nonempty z hn hh hp hl
    have he' := bottom (positive z hh) hmin hs (fun _ hk => near_center z hh he hk)
    have hb := he'.trans ((show -out (conduct z h) (free u) j ≤ 8 by
      linarith [(load_bound z hh hc hu j).1]).trans (card_paid z hn hh hp hl))
    have hc' : mean z h u l-free u j ≤ cost n h :=
      (mul_le_mul_iff_right₀ (show 0 < ((window z h l).card:ℝ) by
        exact_mod_cast Finset.card_pos.mpr hs)).mp hb
    linarith [hmin i,(abs_le.mp (hm l hl)).1]
  obtain ⟨j,hj⟩ := max_hit (free u)
  have hmax (s : Fin n) : free u s ≤ free u j := by
    rw [← hj]; exact le_hi _ _
  obtain ⟨l,hl,he⟩ := covering hh ht (z j)
  have hs := nonempty z hn hh hp hl
  have he' := Window.top (positive z hh) hmax hs (fun _ hk => near_center z hh he hk)
  have hb := he'.trans ((load_bound z hh hc hu j).2.trans (card_paid z hn hh hp hl))
  have hc' : free u j-mean z h u l ≤ cost n h :=
    (mul_le_mul_iff_right₀ (show 0 < ((window z h l).card:ℝ) by
      exact_mod_cast Finset.card_pos.mpr hs)).mp hb
  linarith [hmax i,(abs_le.mp (hm l hl)).2]

end NonLocalLib.Application.G7.Endpoint
