module
public import NonLocalLib.Application.I6PoissonWeak
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Linear transport between right-hand sides with identical weak solutions

The target and reference equations have the same solution space before any second derivatives are imposed. Closedness of the graph gives a bounded change of load in each direction.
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
namespace Form

variable (D : Form T B A) [CompleteSpace F]

theorem poisson_operator (f : Lp ℝ 2 (baseVol T)) (v : F) :
    D.poisson f v ↔ B.inc.adjoint f = D.grad.adjoint (D.grad v) := by
  simp only [poisson,← B.inc.adjoint_inner_left,← D.grad.adjoint_inner_left]
  exact ⟨ext_inner_right ℝ,fun h w => by rw [h]⟩

theorem poisson_unique_load {f g : Lp ℝ 2 (baseVol T)} {v : F}
    (hf : D.poisson f v) (hg : D.poisson g v) : f = g :=
  uniq_load B (((D.poisson_operator _ _).mp hf).trans ((D.poisson_operator _ _).mp hg).symm)

variable [NeZero d]
/-- A change of data on L². In particular its inverse does not lose derivatives. -/
theorem load_change (ha : 1 ≤ A) (hs : D.scalarDiffusion) :
    ∃ e : Lp ℝ 2 (baseVol T) ≃L[ℝ] Lp ℝ 2 (baseVol T),
      ∀ x, D.poisson (e x) (B.inc.adjoint x) := by
  obtain ⟨G⟩ := D.gap_exists hs ha
  have h (x : Lp ℝ 2 (baseVol T)) : ∃ y, D.poisson y (B.inc.adjoint x) :=
    (G.same_domain ha _).mp ⟨x,rfl⟩
  choose E hE using h
  let J := D.grad.adjoint.comp (D.grad.comp B.inc.adjoint)
  have he (x) : B.inc.adjoint (E x) = J x := (D.poisson_operator _ _).mp (hE x)
  let L : Lp ℝ 2 (baseVol T) →ₗ[ℝ] Lp ℝ 2 (baseVol T) := {
    toFun := E
    map_add' := fun x y => uniq_load B (by rw [he,map_add,map_add,he,he])
    map_smul' := fun r x => uniq_load B (by simp only [RingHom.id_apply,map_smul,he]) }
  have hc : Continuous L := by
    apply L.continuous_of_seq_closed_graph
    intro u x y hu hv
    apply uniq_load B
    have h₁ := (B.inc.adjoint.continuous.tendsto y).comp hv
    have h₂ := (J.continuous.tendsto x).comp hu
    have hh : B.inc.adjoint ∘ L ∘ u = J ∘ u := funext fun n => he (u n)
    rw [hh] at h₁
    exact (tendsto_nhds_unique h₁ h₂).trans (he x).symm
  let P : Lp ℝ 2 (baseVol T) →L[ℝ] Lp ℝ 2 (baseVol T) := ⟨L,hc⟩
  have hi : Function.Injective P := by
    intro x y hx
    apply uniq_load B
    exact (D.weak_poisson ha (E y)).unique (by rw [← show E x = E y from hx]; exact hE x) (hE y)
  have ho : Function.Surjective P := by
    intro y
    obtain ⟨v,hv,_⟩ := D.weak_poisson ha y
    obtain ⟨x,rfl⟩ := (G.same_domain ha v).mpr ⟨y,hv⟩
    exact ⟨x,D.poisson_unique_load (hE x) hv⟩
  exact ⟨ContinuousLinearEquiv.ofBijective P
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr ho),hE⟩

#print axioms poisson_operator
#print axioms poisson_unique_load
#print axioms load_change

end Form

end NonLocalLib.Application.I6.Graded.Fifth
