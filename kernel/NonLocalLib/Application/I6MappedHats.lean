module
public import NonLocalLib.Application.I6MappedPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · isoparametric Q₁ data need only value identities
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Inverse
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

open NonLocalLib.Kernel.PolynomialSample Metric
variable {k l : ℕ} {f w : Plane d → ℝ} {g q : Plane d → Plane d}

variable {a : ℝ} {D : Form T B A} (U : Hats D) {u : F}

structure IsoGrid (T : Board d h C N ι σ) (a : ℝ) where
  W : Shapes T
  m : ∀ i, MapCell (piece T i) a
  shape : ∀ i j, ∃ t : First d, TensorHat t ∧
    EqOn ((W.f i j).u ∘ (m i).φ) t.u (m i).K.cell

namespace IsoGrid
variable (G : IsoGrid T a)

theorem cell (hu : u ∈ U.trial) (i : ι) :
    ∃ f g, Pullback (G.m i) d f g ∧ ∀ᵐ x ∂volume.restrict (piece T i),
    B.inc u x = f x ∧ D.grad u x = g x := by
  unfold Hats.trial at hu
  induction hu using Submodule.span_induction with
  | mem _ hj =>
    obtain ⟨j,rfl⟩ := hj
    obtain ⟨t,ht,he⟩ := G.shape i j
    refine ⟨_,_,Pullback.tensor ht he,?_⟩
    filter_upwards [U.basis i j,ae_restrict_mem (compact_piece T i).measurableSet] with x hx hm
    have h₁ := hx.trans (G.W.local_eq i j x hm).symm
    exact ⟨congrArg Prod.fst h₁,smul_right_injective _ T.positive.ne' (congrArg Prod.snd h₁)⟩
  | zero =>
    refine ⟨_,_,Pullback.zero _ _,?_⟩
    rw [map_zero,map_zero]
    filter_upwards [on_piece (Lp.coeFn_zero ℝ 2 (baseVol T)) i,
      on_piece (Lp.coeFn_zero (Plane d) 2 (baseVol T)) i] with x hz hv
    exact ⟨hz,hv⟩
  | add u v _ _ t₁ t₂ =>
    obtain ⟨f,g,hf,he⟩ := t₁
    obtain ⟨w,q,hw,hh⟩ := t₂
    refine ⟨_,_,hf.add hw,?_⟩
    rw [map_add,map_add]
    filter_upwards [he,hh,on_piece (Lp.coeFn_add (B.inc u) (B.inc v)) i,
      on_piece (Lp.coeFn_add (D.grad u) (D.grad v)) i] with x he hh hb hg
    rw [hb,hg,Pi.add_apply,Pi.add_apply,he.1,he.2,hh.1,hh.2]
    exact ⟨rfl,rfl⟩
  | smul c u _ t₁ =>
    obtain ⟨f,g,hf,he⟩ := t₁
    refine ⟨_,_,hf.smul c,?_⟩
    rw [map_smul,map_smul]
    filter_upwards [he,on_piece (Lp.coeFn_smul c (B.inc u)) i,
      on_piece (Lp.coeFn_smul c (D.grad u)) i] with x he hb hg
    rw [hb,hg,Pi.smul_apply,Pi.smul_apply,he.1,he.2,smul_eq_mul]
    exact ⟨rfl,rfl⟩

include G in
theorem grad (hu : u ∈ U.trial) {A₀ : ℝ} (P : Fifth.Physical T A₀ ρ) :
    a^2 * ‖D.grad u‖^2 ≤ cellCost d d * ‖B.inc u‖^2 := by
  rw [norm_sq_int,norm_sq_int,P.split (l2_sq _),P.split (l2_sq _),
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨f,g,hf,he⟩ := G.cell U hu i
  have h₁ : (fun x => ‖D.grad u x‖^2) =ᵐ[volume.restrict (piece T i)]
      fun x => ‖g x‖^2 := by
    filter_upwards [he] with x hx
    rw [hx.2]
  have h₂ : (fun x => ‖B.inc u x‖^2) =ᵐ[volume.restrict (piece T i)]
      fun x => f x ^ 2 := by
    filter_upwards [he] with x hx
    rw [hx.1,Real.norm_eq_abs,sq_abs]
  rw [integral_congr_ae h₁,integral_congr_ae h₂]
  exact hf.inverse

theorem inverse {J A₀ : ℝ} (G : IsoGrid T (h/J)) (P : Fifth.Physical T A₀ ρ)
    (ha : 1 ≤ A) (hj : 0 < J) (hl : h ≤ L) :
    B.Inverse (U.trial.map B.inc.toLinearMap) (coefficient d d A J L / h) := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u,rfl,scale_algebra ha T.positive hl hj (norm_nonneg _) (D.energy_cost ha u)
    (G.grad U hu P)⟩

end IsoGrid

#print axioms IsoGrid.cell
#print axioms IsoGrid.grad
#print axioms IsoGrid.inverse

end NonLocalLib.Application.I6.Graded.Fifth.Inverse
