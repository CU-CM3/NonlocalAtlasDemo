module

public import NonLocalLib.Application.C9EmbeddingSource
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Lp bound for the reconstructed source by the Euclidean gradient norm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Embedding
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Scale Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}

variable [Fact (1 ≤ ENNReal.ofReal r)]


theorem bound_sum {F : Fin n → Field n} (hi : ∀ i, InP r (F i))
    (hb : ∀ i, size r (F i) ≤ C) (h : f =ᵐ[volume] fun x => ∑ i, F i x) :
    InP r f ∧ size r f ≤ (n:ℝ)*C := by
  let G := fun i => packP (F i) (hi i)
  let Y := ∑ i, G i
  have he : (Y : X → ℝ) =ᵐ[volume] f := by
    apply EventuallyEq.trans _ h.symm
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ G,
      ae_all_iff.mpr (fun i => pack_ae (F i) (hi i))] with x hx ha
    rw [hx]
    exact Finset.sum_congr rfl fun i _ => ha i
  refine ⟨(Lp.memLp _).ae_eq he,?_⟩
  rw [← size_congr _ he]
  change ‖Y‖ ≤ _
  have hG (i : Fin n) (_ : i ∈ Finset.univ) : ‖G i‖ ≤ C := (pack_norm _ _).trans_le (hb i)
  exact (norm_sum_le _ G).trans (by simpa using Finset.sum_le_sum hG)

theorem bound_component (i : Fin n) (V : LpV n r)
    (hU : (U : X → ℝ) =ᵐ[volume] (readV i V : X → ℝ)) :
    InP r U ∧ size r U ≤ ‖V‖ := by
  refine ⟨(Lp.memLp _).ae_eq hU.symm,?_⟩
  rw [Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp V).eLpNorm_lt_top.ne
  apply eLpNorm_mono_ae ((Lp.memLp _).ae_eq hU.symm).aestronglyMeasurable
  filter_upwards [hU,read_ae i V] with x hx he
  rw [hx,he]
  exact PiLp.norm_apply_le _ _

theorem source_bound [NeZero n] (hs : 0 < s) (hl : s < 1) (hr : 1 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : X → ℝ) (V : LpV n r),
    ContDiff ℝ ∞ f → HasCompactSupport f → (V : X → X) =ᵐ[volume] C10.grad s f →
      InP r (source s f) ∧ size r (source s f) ≤ B * ‖V‖ := by
  obtain ⟨C,hC,h⟩ := riesz_bound n hr
  have hn : 0 < n := NeZero.pos n
  refine ⟨n*C,by positivity,?_⟩
  intro f V hd hc hv
  let F := fun i => (partial_integrable hs hl hd hc i).2.toLp _
  have he (i) : (F i : X → ℝ) =ᵐ[volume] partialRiesz s f i :=
    (partial_integrable hs hl hd hc i).2.coeFn_toLp
  have hb (i) := bound_component i V ((he i).trans (read_grad.mp hv i).symm)
  rw [mul_assoc]
  exact bound_sum (F:=fun i => R i (F i)) (fun i => (h i _ (hb i).1).1)
    (fun i => (h i _ (hb i).1).2.trans (mul_le_mul_of_nonneg_left (hb i).2 hC.le))
    (source_eq hs hl hd hc F he)

end NonLocalLib.Application.C9.Embedding
