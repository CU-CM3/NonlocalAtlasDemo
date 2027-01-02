module

public import NonLocalLib.Application.A7BallParity
public import NonLocalLib.Application.A7BallPolynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Fubini and parity for continuous kernels
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

variable {f g : Space → ℝ} {k : Space → Space → ℝ}

def pair (k : Space → Space → ℝ) (f g : Space → ℝ) (z : Space × Space) :=
  k z.1 z.2 * f z.1 * g z.2

def applyRow (k : Space → Space → ℝ) (f : Space → ℝ) (x : Space) :=
  ∫ y, k x y * f y ∂μ

def bilinear (k : Space → Space → ℝ) (f g : Space → ℝ) :=
  ∫ x, applyRow k g x * f x ∂μ

theorem pair_int (hc : Continuous (Function.uncurry k))
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (pair k f g) (μ.prod μ) := by
  obtain ⟨M,hM⟩ := (bounded.isCompact_closure.prod bounded.isCompact_closure).exists_bound_of_continuousOn
    hc.continuousOn
  have hi := (hf.mul_prod hg).bdd_mul hc.aestronglyMeasurable (c:=M) (by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae inside,
      Measure.quasiMeasurePreserving_snd.ae inside] with z hx hy
    exact hM z ⟨subset_closure hx,subset_closure hy⟩)
  exact hi.congr (Eventually.of_forall fun _ => (mul_assoc _ _ _).symm)

theorem pair_fubini (hc : Continuous (Function.uncurry k))
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => applyRow k g x * f x) μ ∧
      bilinear k f g = ∫ z, pair k f g z ∂μ.prod μ := by
  have he : (fun x => applyRow k g x * f x) = fun x => ∫ y, pair k f g (x,y) ∂μ := by
    funext x
    rw [applyRow,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    simp only [pair]
    ring
  unfold bilinear
  rw [he]
  exact ⟨(pair_int hc hf hg).integral_prod_left,(integral_prod _ (pair_int hc hf hg)).symm⟩

theorem pair_symm (hc : Continuous (Function.uncurry k)) (hs : ∀ x y, k x y = k y x)
    (hf : Integrable f μ) (hg : Integrable g μ) : bilinear k f g = bilinear k g f := by
  rw [(pair_fubini hc hf hg).2,(pair_fubini hc hg hf).2,← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with z
  simp only [pair,Prod.fst_swap,Prod.snd_swap]
  rw [hs z.1 z.2]
  ring

theorem pair_parity (hc : Continuous (Function.uncurry k)) (hs : ∀ x y, k x y = k y x)
    (hf : Integrable f μ) (hg : Integrable g μ) (he : ∀ x, applyRow k f x = applyRow k g x) :
    bilinear k f f = bilinear k g g := by
  have h (v) : bilinear k v f = bilinear k v g := by unfold bilinear; rw [funext he]
  rw [h f,pair_symm hc hs hf hg,h g]

end NonLocalLib.Application.A7.Threshold
