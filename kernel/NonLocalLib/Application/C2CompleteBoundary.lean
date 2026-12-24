module

public import NonLocalLib.Application.C2CompleteDirac
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# C2 · Boundary action of the singular divergence

Du, Gunzburger, Lehoucq and Zhou, Oxford manuscript dated
7 September 2011, (5.3), PDF pp. 22–23. We take the scalar
test in the indexed statement. The domain, surface measure and
outward normal are assumed to satisfy the classical divergence
theorem. The nonlocal boundary functional is defined weakly by
(4.5a), using only the Dirac actions from (5.1)–(5.2).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Singular
open MeasureTheory Set Filter NonLocalLib.Kernel.DiracKernel
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {Ω : Set (R n)} {σ : Measure (R n)} {normal : R n → R n}
  {u : R n → ℝ} {x : R n}

/-- Geometric input. Only the ordinary divergence theorem for
compactly supported C¹ fields on the closure is needed. It has
no two-point kernels, adjoints or nonlocal boundary terms. -/
structure GaussDomain (Ω : Set (R n)) (σ : Measure (R n)) (normal : R n → R n) : Prop where
  isOpen : IsOpen Ω
  surface : ∀ᵐ x ∂σ, x ∈ frontier Ω
  unit : ∀ᵐ x ∂σ, ‖normal x‖ = 1
  gauss : ∀ V : R n → R n, (∀ i, ContDiffOn ℝ 1 (fun x => V x i) (closure Ω)) →
    (∀ i, HasCompactSupport (fun x => V x i)) →
    IntegrableOn (div V) Ω ∧ Integrable (fun x => ⟪V x, normal x⟫) σ ∧
      (∫ x in Ω, div V x) = ∫ x, ⟪V x, normal x⟫ ∂σ

/-- Localize inside Ω, so the action of a point-supported
kernel at x only uses the specified interior test. -/
theorem interior_test (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    {f : R n → ℝ} (hf : ContDiffOn ℝ (⊤ : ENat) f Ω) :
    ∃ q : Test (R n), tsupport q ⊆ Ω ∧ ⇑q =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hΩ x hx
  let χ : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  have ht : tsupport χ ⊆ Ω := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show χ.rOut < r from half_lt_self hr)).trans hs
  have hd : ContDiff ℝ (⊤ : ENat) (fun y => f y * χ y) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Ω
    · exact (hf.contDiffAt (hΩ.mem_nhds hy)).mul χ.contDiffAt
    · have hny : y ∉ tsupport χ := fun h => hy (ht h)
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hny] with z hz
      rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport χ from hz), mul_zero]
  let q : Test (R n) := ⟨fun y => f y * χ y, hd,
    χ.hasCompactSupport.mul_left, subset_univ _⟩
  refine ⟨q, ?_, ?_⟩
  · change tsupport (f * ⇑χ) ⊆ Ω
    exact tsupport_mul_subset_right.trans ht
  · filter_upwards [χ.eventuallyEq_one] with y hy
    change f y * χ y = f y
    rw [hy, Pi.one_apply, mul_one]

/-- The tested D∗ term at the second endpoint. -/
def dualInput (u : R n → ℝ) (ν : FieldTest n) (x : R n) (i : Fin n) (y : R n) :=
  (u x - u y) * ν (x,y) i

/-- At every interior point the local derivative action agrees
with evaluation on any test supported in Ω and agreeing near x. -/
theorem interior_action (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ (⊤ : ENat) u Ω)
    (ν : FieldTest n) (hx : x ∈ Ω) (i : Fin n) :
    (∃ q : Test (R n), tsupport q ⊆ Ω ∧ ⇑q =ᶠ[𝓝 x] dualInput u ν x i) ∧
    ∀ q : Test (R n), (⇑q =ᶠ[𝓝 x] dualInput u ν x i) →
      kernel x (basis n i) q = action x (basis n i) (dualInput u ν x i) := by
  refine ⟨interior_test hΩ hx ?_, fun _ h => local_kernel h _⟩
  exact (contDiffOn_const.sub hu).mul
    (((coord ν i).contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn)

/-- In (4.5a) the pairing density is the divergence
term less the interior adjoint term. -/
def weakFlux (u : R n → ℝ) (ν : FieldTest n) (x : R n) :=
  u x * (∑ i, kernel x (basis n i) (symmetricSlice (coord ν i) x)) -
    ∑ i, action x (basis n i) (dualInput u ν x i)

theorem product_identity (h : DifferentiableAt ℝ u x) (ν : FieldTest n) (i : Fin n) :
    u x * kernel x (basis n i) (symmetricSlice (coord ν i) x) -
      action x (basis n i) (dualInput u ν x i) =
    fderiv ℝ (fun y => u y * ν (y,y) i) x (basis n i) := by
  let v := coord ν i
  have hs : DifferentiableAt ℝ (fun y => v (x,y)) x :=
    ((v.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt
  have hd : DifferentiableAt ℝ (fun y => v (y,y)) x :=
    ((v.contDiff.comp (contDiff_id.prodMk contDiff_id)).differentiable (by simp)).differentiableAt
  have he : action x (basis n i) (dualInput u ν x i) =
      -(v (x,x) * fderiv ℝ u x (basis n i)) := by
    change fderiv ℝ (fun y => (u x-u y)*v (x,y)) x (basis n i) = _
    rw [fderiv_fun_mul (h.const_sub _) hs, fderiv_const_sub,
      sub_self, zero_smul, zero_add]
    simp
  rw [diagonal_kernel, he]
  change u x * fderiv ℝ (fun y => v (y,y)) x (basis n i) - _ =
    fderiv ℝ (fun y => u y * v (y,y)) x (basis n i)
  rw [fderiv_fun_mul h hd]
  simp

/-- Recover the ordinary product divergence before using any
theorem about the domain. -/
theorem weakFlux_eq_div (h : DifferentiableAt ℝ u x) (ν : FieldTest n) :
    weakFlux u ν x = div (fun y => u y • ν (y,y)) x := by
  rw [weakFlux, Finset.mul_sum, ← Finset.sum_sub_distrib, div]
  exact Finset.sum_congr rfl (fun i _ => product_identity h ν i)

-- claim: C2-P5.3@1
/-- Proposition 5.3 in its scalar weak interpretation. Both
integrals exist. The boundary pairing vanishes whenever u has
zero trace, in particular on tests supported in the open interior.
The geometric assumption is the classical divergence theorem
for the selected domain and surface measure. -/
theorem distribution_boundary (G : GaussDomain Ω σ normal)
    (hu : ContDiffOn ℝ (⊤ : ENat) u Ω) (hu' : ContDiffOn ℝ 1 u (closure Ω))
    (ν : FieldTest n) :
    (∀ x ∈ Ω, ∀ i : Fin n,
      (∃ q : Test (R n), tsupport q ⊆ Ω ∧ ⇑q =ᶠ[𝓝 x] dualInput u ν x i) ∧
      ∀ q : Test (R n), (⇑q =ᶠ[𝓝 x] dualInput u ν x i) →
        kernel x (basis n i) q = action x (basis n i) (dualInput u ν x i)) ∧
    IntegrableOn (weakFlux u ν) Ω ∧
    Integrable (fun x => u x * ⟪ν (x,x), normal x⟫) σ ∧
    (∫ x in Ω, weakFlux u ν x) = (∫ x, u x * ⟪ν (x,x), normal x⟫ ∂σ) ∧
    ((∀ x ∈ frontier Ω, u x = 0) → (∫ x in Ω, weakFlux u ν x) = 0) := by
  let V := fun y => u y • ν (y,y)
  have hV (i : Fin n) : ContDiffOn ℝ 1 (fun x => V x i) (closure Ω) :=
    hu'.mul ((((coord ν i).contDiff.comp
      (contDiff_id.prodMk contDiff_id)).of_le (by simp)).contDiffOn)
  have hc (i : Fin n) : HasCompactSupport (fun x => V x i) := by
    have hv : HasCompactSupport (fun x => ν (x,x) i) :=
      HasCompactSupport.of_support_subset_isCompact
        ((coord ν i).hasCompactSupport.image continuous_fst)
        (fun y hy => ⟨(y,y), subset_tsupport (coord ν i) hy, rfl⟩)
    exact hv.mul_left (f := u)
  have he : weakFlux u ν =ᵐ[volume.restrict Ω] div V := by
    filter_upwards [ae_restrict_mem G.isOpen.measurableSet] with x hx
    exact weakFlux_eq_div ((hu.contDiffAt (G.isOpen.mem_nhds hx)).differentiableAt
      (by simp)) ν
  obtain ⟨hi,hs,hg⟩ := G.gauss V hV hc
  have hv : (fun x => ⟪V x, normal x⟫) = (fun x => u x * ⟪ν (x,x), normal x⟫) :=
    funext fun _ => real_inner_smul_left _ _ _
  rw [hv] at hs hg
  have eq := (integral_congr_ae he).trans hg
  refine ⟨fun _ hx i => interior_action G.isOpen hu ν hx i, hi.congr he.symm, hs, eq, ?_⟩
  intro hz
  rw [eq]
  apply integral_eq_zero_of_ae
  filter_upwards [G.surface] with x hx
  rw [hz x hx, zero_mul]
  rfl

#print axioms distribution_boundary

end NonLocalLib.Application.C2Complete.Singular
