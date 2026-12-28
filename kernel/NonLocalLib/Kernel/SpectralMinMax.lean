module

public import NonLocalLib.Kernel.SpectralCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Convergence of fixed spectral levels, including repeated ones -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.VariationalSpectrum
open Filter Topology Set Module NormedSpace

open scoped RealInnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Type*} {k : ℕ} {a b : ℝ}
variable {F : ℕ → Form H Y} {G : Form H Z} {r : ℕ → ℝ}

theorem bound_from_recovery (V : Converges F G)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : ℕ → H} {u : H}
    (hx : Tendsto x atTop (𝓝 u)) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 a))
    (hl : ∀ᶠ n in atTop, ∀ v : Y,
      ENNReal.ofReal (t n * ⟪(F (φ n)).lift v,x n⟫^2) ≤ (F (φ n)).cost v) (z : Z) :
    ENNReal.ofReal (a * ⟪G.lift z,u⟫^2) ≤ G.cost z := by
  obtain ⟨w,hw,he⟩ := V.recovery z
  have h₀ := hφ.tendsto_atTop
  have h₁ := ht.mul ((((hw.comp h₀).inner hx)).pow 2)
  have h₂ := ENNReal.tendsto_ofReal h₁
  have h₃ := h₀.limsup_comp_le_limsup (u := fun n => (F n).cost (w n))
  exact h₂.limsup_eq.symm.trans_le
    ((limsup_le_limsup (hl.mono fun n hn => hn (w (φ n)))).trans (h₃.trans he))

theorem Converges.from_above (V : Converges F G) (B : Level G k b)
    (hA : ∀ᶠ n in atTop, Nonempty (Level (F n) k (r n))) {c : ℝ} (hc : b < c) :
    ∀ᶠ n in atTop, r n < c := by
  by_contra he
  have hf : ∃ᶠ n in atTop, c ≤ r n := by
    simpa only [not_lt] using (show ∃ᶠ n in atTop, ¬ r n < c from not_eventually.mp he)
  obtain ⟨φ,hφ,hn⟩ := extraction_of_frequently_atTop (hf.and_eventually hA)
  let A := fun n => Classical.choice (hn n).2
  choose y hy htest _ ho using fun n => B.witness (A n)
  let _ := B.finTest
  let v : ℕ → B.test := fun n => ⟨G.lift (y n),htest n⟩
  obtain ⟨z,hz,ψ,hψ,hv⟩ := (isCompact_sphere (0 : B.test) 1).tendsto_subseq
    (x := v) (fun n => by rw [Metric.mem_sphere,dist_zero_right]; exact hy n)
  rw [Metric.mem_sphere,dist_zero_right] at hz
  have hu : ‖(z:H)‖ = 1 := hz
  have hx : Tendsto (fun n => G.lift (y (ψ n))) atTop (𝓝 (z:H)) :=
    (continuous_subtypeVal.tendsto z).comp hv
  obtain ⟨w,hw,he'⟩ := B.trial (z:H) z.property
  have hl := bound_from_recovery V (hφ.comp hψ) hx (tendsto_const_nhds (x := c))
    (Eventually.of_forall fun n u =>
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hn (ψ n)).1 (sq_nonneg _))).trans
        ((A (ψ n)).lower _ (ho (ψ n)) (hy (ψ n)) u)) w
  rw [hw,real_inner_self_eq_norm_sq,hu,one_pow,one_pow,mul_one] at hl
  rw [hu,one_pow,mul_one] at he'
  exact (not_le_of_gt hc) ((ENNReal.ofReal_le_ofReal_iff B.nonneg).mp (hl.trans he'))

theorem Converges.levels (V : Converges F G) (B : Level G k b)
    (hA : ∀ᶠ n in atTop, Nonempty (Level (F n) k (r n))) :
    Tendsto r atTop (𝓝 b) :=
  tendsto_order.mpr ⟨fun _ => V.from_below B hA,fun _ => V.from_above B hA⟩

#print axioms bound_from_recovery
#print axioms Converges.levels
end NonLocalLib.Kernel.VariationalSpectrum
