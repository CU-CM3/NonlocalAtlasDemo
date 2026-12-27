module

public import NonLocalLib.Application.F5ScaleClean
public import NonLocalLib.Application.F5ScaleMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairing opposite increments of the curvature kernel
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


def signAt (E : Set X) (q z : X) := Curvature.phase E (q+z)

def symm (E : Set X) (q z : X) := signAt E q z + signAt E q (-z)

theorem symm_neg (E : Set X) (q z : X) : symm E q (-z) = symm E q z := by
  rw [symm,symm,neg_neg,add_comm]

theorem symm_lb (E : Set X) (q z : X) : -2 ≤ symm E q z := by
  have h (w : X) : -1 ≤ signAt E q w := by
    unfold signAt Curvature.phase
    split <;> norm_num
  unfold symm
  linarith [h z,h (-z)]

theorem symm_hit {z : X} (h : q+z ∈ E) : 0 ≤ symm E q z := by
  simp only [symm,signAt,Curvature.phase,ite_eq_left h]
  split <;> norm_num

theorem shell_out (s : ℝ) (hr : t ≤ R) (z : X) (hz : R ≤ ‖z‖) :
    shell s t R z = 0 := by
  simp [shell,cut,hz,hr.trans hz]

theorem shell_nn (s : ℝ) (hr : t ≤ R) (z : X) : 0 ≤ shell s t R z :=
  sub_nonneg.mpr (cut_mono s hr z)

variable [NeZero n]

theorem sign_int (hs : 0 < s) (ht : 0 < t) (he : MeasurableSet E) (q : X) :
    Integrable (fun z => signAt E q z * cut s t z) vol := by
  simpa [signAt] using (int_signed hs ht he q).comp_add_left q

theorem shell_int (hs : 0 < s) (ht : 0 < t) (hr : 0 < R) (he : MeasurableSet E) (q : X) :
    Integrable (fun z => signAt E q z * shell s t R z) vol := by
  simp only [shell,mul_sub]
  exact (sign_int hs ht he q).sub (sign_int hs hr he q)

theorem integral_symm (hs : 0 < s) (ht : 0 < t) (hr : 0 < R)
    (he : MeasurableSet E) (q : X) :
    (∫ z, symm E q z * shell s t R z) =
      2 * (truncated s t E q - truncated s R E q) := by
  let f := fun z => signAt E q z * shell s t R z
  have h : Integrable f vol := shell_int hs ht hr he q
  have eq : (fun z => symm E q z * shell s t R z) = fun z => f z + f (-z) := by
    ext z
    simp [f,symm,add_mul,shell,cut]
  have val (r : ℝ) : truncated s r E q = ∫ z, signAt E q z * cut s r z := by
    unfold truncated
    rw [← integral_add_left_eq_self (fun y => Curvature.phase E y * cut s r (y-q)) q]
    simp [signAt]
  rw [eq,integral_add h h.comp_neg,integral_neg_eq_self,val,val,
    ← integral_sub (sign_int hs ht he q) (sign_int hs hr he q),two_mul]
  simp only [f,shell,mul_sub]

theorem compare (hs : 0 < s) (ht : 0 < t) (hr : 0 < R)
    (he : MeasurableSet E) {g f : X → ℝ} (hg : Integrable g vol)
    (hf : Integrable f vol)
    (h : ∀ z, 2*(g z - f z) ≤ symm E q z * shell s t R z) :
    (∫ z, g z) - (∫ z, f z) ≤ truncated s t E q - truncated s R E q := by
  have ha := shell_int hs ht hr he q
  have hb : Integrable (fun z => symm E q z * shell s t R z) vol := by
    refine (ha.add ha.comp_neg).congr (Eventually.of_forall fun z => ?_)
    simp [symm,shell,cut,add_mul]
  have hh := integral_mono ((hg.sub hf).const_mul 2) hb h
  rw [integral_const_mul,integral_symm hs ht hr he] at hh
  simp only [Pi.sub_apply,integral_sub hg hf] at hh
  linarith only [hh]

end NonLocalLib.Application.F5.FlatScale
