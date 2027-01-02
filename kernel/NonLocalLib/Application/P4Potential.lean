module

public import NonLocalLib.Application.P4Strong
public import NonLocalLib.Application.P4Strain
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# P4 — first variation of (11) and constrained minima

Use the absolute potential from (9), (11), without subtracting a lift.
Stationarity and minimality are equivalent on every affine test space.
For the pure problems the load is the actual volume integral.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

/-- Total potential (11) for the indicated external work. -/
def total11 (w : V → V → ℝ) (κ η : V → ℝ) (F : Fields s → ℝ) (u : Fields s) :=
  (∫ x in s, strain9 w κ η u x) - F u

theorem total_line (H : Coefficients s w κ η) (hs : s.Nonempty)
    (F : Fields s →ₗ[ℝ] ℝ) (u v : Fields s) (t : ℝ) :
    total11 w κ η F (u + t • v) = total11 w κ η F u +
      t * (work18 w κ η u v - F v) + t ^ 2 * (work18 w κ η v v / 2) := by
  have symm (x y : Fields s) : bilinear18 H hs x y = bilinear18 H hs y x :=
    work_symm w κ η x y
  simp only [total11,(strain_energy H hs _).2,← bilinear_work H hs,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,symm v u]
  ring

/-- Lemma 1 with the first two integrals combined as the load of (12). -/
theorem total_derivative (H : Coefficients s w κ η) (hs : s.Nonempty)
    (F : Fields s →ₗ[ℝ] ℝ) (u v : Fields s) :
    HasDerivAt (fun t : ℝ => total11 w κ η F (u + t • v))
      (loadOn s (negativeL s w κ η u) v - F v) 0 := by
  rw [(green_identity H hs u v).2]
  simp_rw [total_line H hs]
  have d := (((hasDerivAt_id' (0 : ℝ)).mul_const (work18 w κ η u v - F v)).const_add
    (total11 w κ η F u)).add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const
      (work18 w κ η v v / 2))
  simpa [Pi.add_def] using d

/-- The minimum is taken over the translate u + W of the test space. -/
theorem minimum_iff (H : Coefficients s w κ η) (hs : s.Nonempty)
    (F : Fields s →ₗ[ℝ] ℝ) (u : Fields s) (W : Submodule ℝ (Fields s)) :
    (∀ y : Fields s, y - u ∈ W → total11 w κ η F u ≤ total11 w κ η F y) ↔
      ∀ v ∈ W, work18 w κ η u v = F v := by
  constructor
  · intro min v hv
    have p (t : ℝ) : 0 ≤ work18 w κ η v v / 2 * (t * t) +
        (work18 w κ η u v - F v) * t + 0 := by
      have hi := min (u + t • v) (by simpa using W.smul_mem t hv)
      rw [total_line H hs] at hi
      linarith only [hi]
    have hd := discrim_le_zero p
    unfold discrim at hd
    nlinarith only [hd,sq_nonneg (work18 w κ η u v - F v)]
  intro sol y hy
  have he := total_line H hs F u (y-u) 1
  rw [one_smul,add_sub_cancel,sol _ hy,sub_self,mul_zero,add_zero,one_pow,one_mul] at he
  rw [he]
  exact le_add_of_nonneg_right (div_nonneg (work_nonneg H hs _) (by norm_num))

/-- Testing only fields that vanish on the constraint already suffices to
make the body work integrable on all lifts. -/
theorem body_all {I : Set V} {b : V → V} (hi : I ⊆ s) (hm : MeasurableSet I)
    (ht : ∀ v : Fields s, fixedOn I v → testable (s \ I) b v) (v : Fields s) :
    testable (s \ I) b v := by
  have hp := MemLp.indicator (s:=Iᶜ) hm.compl.nullMeasurableSet (Lp.memLp v)
  let y := hp.toLp _
  have he : (y : V → V) =ᵐ[dom s] Iᶜ.indicator (v : V → V) := MemLp.coeFn_toLp hp
  have hy : fixedOn I y := by
    filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono_set _ hi)),
      ae_restrict_mem (μ:=volume) hm] with x hx hx'
    rw [hx,indicator_of_notMem (show x ∉ Iᶜ from fun h => h hx')]
  refine Integrable.congr (ht y hy) ?_
  have sub : s \ I ⊆ Iᶜ := fun _ h => h.2
  filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono_set _ sdiff_subset)),
    (ae_restrict_mem (μ:=volume) hm.compl).filter_mono
      (ae_mono (Measure.restrict_mono_set _ sub))] with x hx hx'
  rw [hx,indicator_of_mem hx']

def bodyLinear {I : Set V} {b : V → V} (hi : I ⊆ s) (hm : MeasurableSet I)
    (ht : ∀ v : Fields s, fixedOn I v → testable (s \ I) b v) : Fields s →ₗ[ℝ] ℝ where
  toFun := loadOn (s \ I) b
  map_add' u v := load_add sdiff_subset b (body_all hi hm ht u) (body_all hi hm ht v)
  map_smul' t v := load_scale sdiff_subset b t v

variable {I : Set V} {b g : V → V}

/-- A minimum among fields with the same volume data as u. -/
def FixedMinimum (w : V → V → ℝ) (κ η : V → ℝ) (I : Set V) (b : V → V) (u : Fields s) :=
  ∀ y : Fields s, (y : V → V) =ᵐ[dom I] (u : V → V) →
    total11 w κ η (loadOn (s \ I) b) u ≤ total11 w κ η (loadOn (s \ I) b) y

def FreeMinimum (w : V → V → ℝ) (κ η : V → ℝ) (I : Set V) (b g : V → V) (u : Fields s) :=
  ∀ y : Fields s, total11 w κ η (freeLoad I b g) u ≤ total11 w κ η (freeLoad I b g) y

theorem fixed_minimum_iff (H : Coefficients s w κ η) (hs : s.Nonempty)
    (hi : I ⊆ s) (hm : MeasurableSet I) (u : Fields s)
    (hb : ∀ v : Fields s, fixedOn I v → testable (s \ I) b v) :
    FixedMinimum w κ η I b u ↔ negativeL s w κ η u =ᵐ[dom (s \ I)] b := by
  rw [← displacement_iff H hs hi hm u hb]
  have he := minimum_iff H hs (bodyLinear hi hm hb) u (fixedSpace hi)
  simp only [same_data] at he
  simp only [fixed_mem] at he
  exact he

theorem free_minimum_iff (H : Coefficients s w κ η) (hs : s.Nonempty)
    (d : FreeData s I b g) (hm : MeasurableSet I) (u : Fields s) :
    FreeMinimum w κ η I b g u ↔
      negativeL s w κ η u =ᵐ[dom (s \ I)] b ∧ negativeL s w κ η u =ᵐ[dom I] g := by
  rw [← traction_iff H hs d hm u]
  have he := minimum_iff H hs d.linear u ⊤
  simp only [Submodule.mem_top,forall_true_left] at he
  exact he

#print axioms fixed_minimum_iff
#print axioms free_minimum_iff
#print axioms total_derivative
#print axioms minimum_iff
#print axioms body_all

end NonLocalLib.Application.P4.Body
