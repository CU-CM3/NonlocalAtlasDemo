module

public import NonLocalLib.Kernel.NeumannForm
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The local mean-zero weak Neumann problem on the interval

The one-dimensional energy space is described by absolutely continuous
representatives, using a constant plus the primitive of an L² function.
Fubini on a triangle is the integration by parts identity. It supplies
an explicit solution for every compatible load and identifies that
solution from the pairings with all centered smooth tests.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical ContDiff

namespace NonLocalLib.Kernel.Neumann

open BondScale

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J

/-- Integral from zero up to x on the interval. It is extended by constants. -/
def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ y in Iio x, f y ∂μ

/-- The continuous representative of u is c plus the primitive of d. -/
structure Sobolev (u d : ℝ → ℝ) : Prop where
  derivative : MemLp d 2 μ
  representative : ∃ c : ℝ, ∀ᵐ x ∂μ, u x = c + primitive d x

/-- Weak Neumann problem tested on all mean-zero Sobolev representatives. -/
structure LocalSolution (f u : ℝ → ℝ) : Prop where
  square : Square u
  outside : ∀ x ∉ J, u x = 0
  zero : (∫ x in J, u x) = 0
  weak : ∃ d, Sobolev u d ∧ ∀ v e, Sobolev v e → (∫ x in J, v x) = 0 →
    (∫ x in J, d x * e x) = ∫ x in J, f x * v x

def flux (f : ℝ → ℝ) (x : ℝ) := -primitive f x

def localInverse (f : ℝ → ℝ) := (J).indicator (center (primitive (flux f)))

variable {f u v d q : ℝ → ℝ}

theorem primitive_eq (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ J) :
    primitive f x = ∫ y in (0 : ℝ)..x, f y := by
  have eq : Iio x ∩ J = Ioo 0 x := by
    ext y
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hx.2⟩⟩
  rw [primitive, Measure.restrict_restrict measurableSet_Iio, eq,
    intervalIntegral.integral_of_le hx.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

theorem primitive_cont (i : Integrable f μ) : Continuous (primitive f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hi : IntegrableOn f (Iio (x + 1)) μ := i.integrableOn
  exact hi.continuousOn_Iic_primitive_Iio.continuousAt (Iic_mem_nhds (lt_add_one x))

theorem continuous_sq (hv : Continuous v) : MemLp v 2 μ := by
  have i : IntegrableOn (fun x => v x ^ 2) J :=
    (hv.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr i

private theorem tail_flux (i : Integrable f μ) (zero : (∫ x in J, f x) = 0) (y : ℝ) :
    (∫ x in Ioi y, f x ∂μ) = flux f y := by
  rw [← integral_Ici_eq_integral_Ioi, ← compl_Iio, setIntegral_compl measurableSet_Iio i,
    zero, zero_sub]
  rfl

/-- A Fubini identity on a triangle. Both factors need only be integrable. -/
theorem primitive_test (i : Integrable f μ) (zero : (∫ x in J, f x) = 0) (j : Integrable d μ) :
    (∫ x in J, f x * primitive d x) = ∫ y in J, flux f y * d y := by
  let G (z : ℝ × ℝ) := if z.2 < z.1 then f z.1 * d z.2 else 0
  have hi : Integrable G (Measure.prod μ μ) :=
    (i.mul_prod j).indicator (measurableSet_lt measurable_snd measurable_fst)
  have row (x : ℝ) : f x * primitive d x = ∫ y in J, G (x, y) := by
    rw [primitive, ← integral_indicator measurableSet_Iio, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : y < x <;> simp [G, h]
  have col (y : ℝ) : flux f y * d y = ∫ x in J, G (x, y) := by
    rw [← tail_flux i zero, ← integral_indicator measurableSet_Ioi, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : y < x <;> simp [G, h]
  simp_rw [row, col]
  exact integral_integral_swap hi

/-- The compatibility condition eliminates the arbitrary integration constant. -/
theorem integral_against (i : MemLp f 2 μ) (zero : (∫ x in J, f x) = 0) (s : Sobolev u d) :
    (∫ x in J, f x * u x) = ∫ x in J, flux f x * d x := by
  obtain ⟨c, eq⟩ := s.representative
  have fi := i.integrable (by norm_num)
  have di := s.derivative.integrable (by norm_num)
  have hi : Integrable (fun x => f x * primitive d x) μ :=
    i.integrable_mul (continuous_sq (primitive_cont di))
  have row : (fun x => f x * u x) =ᵐ[μ] fun x => f x * c + f x * primitive d x := by
    filter_upwards [eq] with x hx
    rw [hx, mul_add]
  rw [integral_congr_ae row, integral_add (fi.mul_const _) hi, integral_mul_const,
    zero, zero_mul, zero_add, primitive_test fi zero di]

theorem centered_primitive (i : MemLp d 2 μ) :
    Sobolev ((J).indicator (center (primitive d))) d := by
  refine ⟨i, -(∫ x in J, primitive d x), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [indicator_of_mem hx, center, sub_eq_add_neg, add_comm]

theorem local_solution (i : MemLp f 2 μ) (zero : (∫ x in J, f x) = 0) :
    LocalSolution f (localInverse f) := by
  have fd := continuous_sq (primitive_cont (i.integrable (by norm_num))).neg
  have d : MemLp (flux f) 2 μ := fd
  have cont := primitive_cont (d.integrable (by norm_num))
  have m := center_continuous cont
  obtain ⟨A, upper⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    m.continuousOn
  refine ⟨square_on (A := A) m.measurable (fun x hx => ?_), fun _ hx => indicator_of_notMem hx _, ?_,
    flux f, centered_primitive d, fun _ _ s _ => (integral_against i zero s).symm⟩
  · rw [← Real.norm_eq_abs]
    exact upper x (Ioo_subset_Icc_self hx)
  · apply Eq.trans _ (zero_mean cont)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact indicator_of_mem hx _

theorem smooth_probe (hq : Continuous q) : Sobolev (test q) (slope q) := by
  refine ⟨continuous_sq (slope_continuous hq), -(∫ x in J, probe q x), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [test_val q hx, center, sub_eq_add_neg, add_comm, primitive_eq _ hx]
  rfl

theorem smooth_zero (hq : Continuous q) : (∫ x in J, test q x) = 0 := by
  apply Eq.trans _ (zero_mean (probe_continuous hq))
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx => test_val q hx)

theorem LocalSolution.tested (a : LocalSolution f u) (hq : Continuous q) :
    (∫ x in J, u x * center q x) = ∫ x in J, f x * test q x := by
  obtain ⟨d, hd, weak⟩ := a.weak
  have e := integral_against (continuous_sq (center_continuous hq)) (zero_mean hq) hd
  rw [← weak _ _ (smooth_probe hq) (smooth_zero hq)]
  simp_rw [mul_comm (u _) (center q _)]
  rw [e]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [flux, primitive_eq _ hx, slope, mul_comm]

theorem zero_pair (i : MemLp u 2 μ) (zero : (∫ x in J, u x) = 0) (hq : Continuous q) :
    (∫ x in J, q x • u x) = ∫ x in J, u x * center q x := by
  have hi : Integrable (fun x => u x * q x) μ := i.integrable_mul (continuous_sq hq)
  simp_rw [smul_eq_mul, mul_comm (q _) (u _), center, mul_sub]
  rw [integral_sub hi ((i.integrable (by norm_num)).mul_const _), integral_mul_const, zero,
    zero_mul, sub_zero]

/-- Testing all smooth compactly supported source functions identifies
the L² class uniquely, using the prescribed mean and exterior values. -/
theorem LocalSolution.identify (a : LocalSolution f u)
    {g : Lp ℝ 2 (volume : Measure ℝ)}
    (zero : (∫ x in J, g x) = 0) (out : ∀ᵐ x ∂volume, x ∉ J → g x = 0)
    (equation : ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q →
      (∫ x in J, g x * center q x) = ∫ x in J, f x * test q x) : g = a.square.asLp := by
  have i : MemLp (fun x => g x) 2 μ := (Lp.memLp g).mono_measure Measure.restrict_le_self
  have j : MemLp u 2 μ := a.square.memLp.mono_measure Measure.restrict_le_self
  have eq : ∀ᵐ x ∂μ, g x = u x := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (i.integrable (by norm_num)).locallyIntegrable (j.integrable (by norm_num)).locallyIntegrable
    intro q smooth compact
    rw [zero_pair i zero smooth.continuous, zero_pair j a.zero smooth.continuous,
      equation q smooth compact, a.tested smooth.continuous]
  apply Lp.ext
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp eq, out, a.square.coe_asLp] with x h e hx
  rw [hx]
  by_cases inside : x ∈ J
  · exact h inside
  · rw [e inside, a.outside x inside]

theorem LocalSolution.unique (a : LocalSolution f u) (b : LocalSolution f v) :
    a.square.asLp = b.square.asLp := by
  have eq (w : ℝ → ℝ) : (∫ x in J, a.square.asLp x * w x) = ∫ x in J, u x * w x :=
    integral_congr_ae (a.square.coe_asLp.filter_mono (ae_mono Measure.restrict_le_self)
      |>.mono fun _ h => congrArg (· * _) h)
  apply b.identify
  · apply Eq.trans _ a.zero
    exact integral_congr_ae (a.square.coe_asLp.filter_mono (ae_mono Measure.restrict_le_self))
  · filter_upwards [a.square.coe_asLp] with x hx
    intro out
    exact hx.trans (a.outside x out)
  · intro q hq _
    rw [eq, a.tested hq.continuous]

end NonLocalLib.Kernel.Neumann
