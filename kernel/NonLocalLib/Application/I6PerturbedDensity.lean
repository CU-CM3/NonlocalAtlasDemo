module
public import NonLocalLib.Application.I6MassDamping
public import NonLocalLib.Application.I6ReverseDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Uniform comparison on the shifted strong loads
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form.Entries

variable {D : Form T B A} (M : D.Entries) [CompleteSpace F]
variable {c δ m ε : ℝ}

theorem shifted_error (ha : 1 ≤ A) (he : Elliptic D) (hd : D.nearScalar c δ)
    (hδ : 0 ≤ δ) (ht : 0 ≤ c*m) (hε : 0 < ε)
    (hg : ((d:ℝ)^2*M.l)^2*A ≤ ε^2*(2*(c*m))) (hb : A ≤ ε*(c*m))
    {v : F} (hv : v ∈ D.strong) {x y : Lp ℝ 2 (baseVol T)}
    (hx : D.poisson (x - m • B.inc v) v) (hy : B.inc.adjoint y = v) :
    ‖(y + (c*m) • B.inc v) - c • x‖ ≤
      ((d:ℝ)^2*δ*Real.sqrt A + 2*ε)*‖y + (c*m) • B.inc v‖ := by
  obtain ⟨q,hq⟩ := hv
  obtain ⟨h₁,h₂,h₃⟩ := D.damped ha he ht hε hg hb hq hy
  rw [show y + (c*m) • B.inc v - c • x = y - c • (x-m • B.inc v) by
    rw [smul_sub,smul_smul]; abel]
  apply (M.load_error ha hd hδ hq hx hy).trans
  have h₀ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sq_nonneg (d:ℝ)) hδ)
  linarith only [h₀,h₂,h₃]

include M in
theorem perturbed_density (hmat : D.regularMatrix) (ha : 1 ≤ A) (he : Elliptic D) (hd : D.nearScalar c δ)
    (hδ : 0 ≤ δ) (hc : 0 < c) (hs : (d:ℝ)^2*δ*Real.sqrt A < 1)
    (hdense : Dense (D.shifted : Set (Lp ℝ 2 (baseVol T)))) : D.completeTests := by
  let ε := (1 - (d:ℝ)^2*δ*Real.sqrt A)/3
  have hε : 0 < ε := div_pos (sub_pos.mpr hs) (by norm_num)
  let b := (d:ℝ)^2*δ*Real.sqrt A + 2*ε
  have hb : b < 1 := by unfold b ε; linarith only [hs]
  have hn : 0 ≤ b := by unfold b; positivity
  have hs' : b^2 < 1 := by nlinarith
  obtain ⟨m,hm,hg,hr⟩ := choose_mass A ((d:ℝ)^2*M.l) hc hε
  have ht := mul_pos hc ((zero_lt_one.trans_le ha).trans_le hm)
  apply D.dual.mpr
  apply D.remove_shift ht
  apply reverse_density _ _ (sq_nonneg b) hs' (D.larger ha hm hdense)
  rintro x ⟨v,hv,hx⟩
  obtain ⟨y,hy⟩ := D.strong_load ha hmat v hv
  refine ⟨_,(D.raised (c*m)).smul_mem c⁻¹ (D.raised_mem y v hv hy),reverse_scaled hc ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (M.shifted_error ha he hd hδ ht.le hε hg hr hv hx hy) 2

#print axioms shifted_error
#print axioms perturbed_density

end Form.Entries

end NonLocalLib.Application.I6.Graded.Fifth
