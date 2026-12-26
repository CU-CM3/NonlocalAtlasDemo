module

public import NonLocalLib.Kernel.StrongGap
public import NonLocalLib.Kernel.ImplicitFlow

/-!
# De Pablo, Quirós, Rodríguez and Vázquez, Section 6.2, PDF p. 17

The pressure is the signed power. The weak sign inequality is needed
only on positive time slabs approaching the selected starting time.
Use Lebesgue volume on the full space or the measure of the domain.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NonLocalLib.Kernel
open StrongGap ImplicitFlow OrderGap
namespace NonLocalLib.Application.E6

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : ℝ → X → ℝ} {a b m : ℝ}

def difference (u v : ℝ → X → ℝ) (x : X) (t : ℝ) := u t x - v t x

def pressureGap (m : ℝ) (u v : ℝ → X → ℝ) (z : X × ℝ) :=
  pressure m (u z.2 z.1) - pressure m (v z.2 z.1)

structure Tested (μ : Measure X) (m a b : ℝ) (u v : ℝ → X → ℝ) : Prop where
  ac : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (difference u v x) a b
  finite : Integrable (changeRate (difference u v)) (slab μ a b)
  earlier : Integrable (u a - v a) μ
  later : Integrable (u b - v b) μ
  measurable : Measurable (pressureGap m u v)
  inequality : ∀ n, (∫ z, changeRate (difference u v) z *
    SignTest.smooth n (pressureGap m u v z) ∂slab μ a b) ≤ 0

variable [SFinite μ]

theorem Tested.decrease (h : Tested μ m a b u v) (hm : 0 < m) (hab : a ≤ b) :
    gap μ (u b) (v b) ≤ gap μ (u a) (v a) := by
  refine endpoints hab h.ac h.earlier h.later h.finite h.measurable ?_ h.inequality
  intro z
  exact sub_pos.trans ((pressure_strict hm).lt_iff_lt.trans sub_pos.symm)

-- archived version: E6-t6-2@2
/-- From the smooth sign inequalities for the signed power, obtain
(6.1), including an initial time of zero by right continuity. This
requires absolutely continuous time representatives a.e. in space on
the positive slabs, an integrable time derivative there, and the sign
tests. The PDE justification of the inequalities by the fractional
Stroock–Varopoulos estimate is not included. -/
theorem strongOrder (hm : 0 < m) (hab : a < b)
    (tests : ∀ᶠ s in 𝓝[>] a, Tested μ m s b u v)
    (hc : ContinuousWithinAt (fun s => gap μ (u s) (v s)) (Ioi a) a) :
    gap μ (u b) (v b) ≤ gap μ (u a) (v a) := by
  apply ge_of_tendsto hc
  filter_upwards [tests, Ioo_mem_nhdsGT hab] with s h hs
  exact h.decrease hm hs.2.le

#print axioms strongOrder

end NonLocalLib.Application.E6
