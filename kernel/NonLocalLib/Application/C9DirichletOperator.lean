module

public import NonLocalLib.Application.C9DirichletMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bessel map on Lp and a.e. representatives
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {Ω : Set (Space n)}

open C10.Average
variable {p : ℝ≥0∞}


abbrev Scalar (n : ℕ) (p : ℝ≥0∞) := Lp ℝ p (volume : Measure (Space n))

theorem convolve_congr (s : ℝ) (he : u =ᵐ[volume] v) :
    convolve s u = convolve s v := by
  funext x
  apply integral_congr_ae
  filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae he] with z hz
  rw [hz]

theorem sections (hs : 0 < s) (hp : 1 ≤ p) (ht : p ≠ ⊤) (hu : MemLp u p volume) :
    ∀ᵐ x ∂volume, Integrable (fun z => g s z * u (x-z)) := by
  have := probG n hs
  filter_upwards [sectionIntegrable _ hp ht (moved (movePoint n) (lawG n s) hu)] with x hx
  change Integrable (fun z => u (x-z)) (lawG n s) at hx
  rw [lawG,integrable_withDensity_iff_integrable_smul'
    (g_meas n s).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hx
  simpa only [ENNReal.toReal_ofReal (g_pos hs _),smul_eq_mul] using hx

variable [Fact (1 ≤ p)]

def Gmap (n : ℕ) (hs : 0 < s) (ht : p ≠ ⊤) : Scalar n p →ₗ[ℝ] Scalar n p where
  toFun U := (convolve_est hs (Fact.out : 1 ≤ p) ht (Lp.memLp U)).1.toLp _
  map_add' U V := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    rw [convolve_congr s (Lp.coeFn_add U V)]
    refine EventuallyEq.trans ?_ (EventuallyEq.add (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)).symm
    filter_upwards [sections hs Fact.out ht (Lp.memLp U),sections hs Fact.out ht (Lp.memLp V)]
      with x h k
    simp only [Pi.add_apply,convolve,mul_add,integral_add h k]
  map_smul' c U := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    rw [convolve_congr s (Lp.coeFn_smul c U)]
    filter_upwards [(convolve_est hs Fact.out ht (Lp.memLp U)).1.coeFn_toLp] with x hx
    simp only [Pi.smul_apply,hx,smul_eq_mul,convolve,mul_left_comm _ c,integral_const_mul]
    rfl

def Gop (n : ℕ) (hs : 0 < s) (ht : p ≠ ⊤) : Scalar n p →L[ℝ] Scalar n p :=
  (Gmap n hs ht).mkContinuous 1 fun U => by
    change ‖(convolve_est hs Fact.out ht (Lp.memLp U)).1.toLp _‖ ≤ _
    rw [Lp.norm_toLp,one_mul,Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp U).eLpNorm_ne_top (convolve_est hs Fact.out ht (Lp.memLp U)).2

theorem Gop_ae (hs : 0 < s) (ht : p ≠ ⊤) (U : Scalar n p) :
    (Gop n hs ht U : X → ℝ) =ᵐ[volume] convolve s U :=
  (convolve_est hs Fact.out ht (Lp.memLp U)).1.coeFn_toLp

end NonLocalLib.Application.C9.Dirichlet
