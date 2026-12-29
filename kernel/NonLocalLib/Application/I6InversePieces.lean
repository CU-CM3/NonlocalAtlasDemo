module
public import NonLocalLib.Application.I6CellInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · the subspace of piecewise polynomial value and gradient pairs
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

variable {D : Form T B A} {u v : F}

def Piecewise (D : Form T B A) (k : ℕ) (u : F) : Prop :=
  ∀ i, ∃ f g, OnLines k f g ∧ ∀ᵐ x ∂volume.restrict (piece T i),
    B.inc u x = f x ∧ D.grad u x = g x

theorem Piecewise.zero (D : Form T B A) (k : ℕ) : Piecewise D k 0 := by
  intro i
  refine ⟨_,_,OnLines.const k 0,?_⟩
  rw [map_zero,map_zero]
  filter_upwards [on_piece (Lp.coeFn_zero ℝ 2 (baseVol T)) i,
    on_piece (Lp.coeFn_zero (Plane d) 2 (baseVol T)) i] with x hz hv
  exact ⟨hz,hv⟩

theorem Piecewise.add (hu : Piecewise D k u) (hv : Piecewise D k v) : Piecewise D k (u+v) := by
  intro i
  obtain ⟨f,g,hf,he⟩ := hu i
  obtain ⟨w,q,hw,hh⟩ := hv i
  refine ⟨_,_,hf.add hw,?_⟩
  rw [map_add,map_add]
  filter_upwards [he,hh,on_piece (Lp.coeFn_add (B.inc u) (B.inc v)) i,
    on_piece (Lp.coeFn_add (D.grad u) (D.grad v)) i] with x he hh hb hg
  rw [hb,hg,Pi.add_apply,Pi.add_apply,he.1,he.2,hh.1,hh.2]
  exact ⟨rfl,rfl⟩

theorem Piecewise.smul (hu : Piecewise D k u) (c : ℝ) : Piecewise D k (c • u) := by
  intro i
  obtain ⟨f,g,hf,he⟩ := hu i
  refine ⟨_,_,hf.smul c,?_⟩
  rw [map_smul,map_smul]
  filter_upwards [he,on_piece (Lp.coeFn_smul c (B.inc u)) i,
    on_piece (Lp.coeFn_smul c (D.grad u)) i] with x he hb hg
  rw [hb,hg,Pi.smul_apply,Pi.smul_apply,he.1,he.2,smul_eq_mul]
  exact ⟨rfl,rfl⟩

def polynomialSpace (D : Form T B A) (k : ℕ) : Submodule ℝ F where
  carrier := {u | Piecewise D k u}
  add_mem' := fun hu hv => Piecewise.add hu hv
  zero_mem' := Piecewise.zero D k
  smul_mem' := fun c _ hu => Piecewise.smul hu c

theorem Piecewise.grad (hu : Piecewise D k u) {A₀ r : ℝ} (P : Physical T A₀ ρ)
    (hr : 0 ≤ r) (ball : ∀ i, ∃ z, closedBall z r ⊆ piece T i) :
    r^2 * ‖D.grad u‖^2 ≤ cellCost d k * ‖B.inc u‖^2 := by
  rw [norm_sq_int,norm_sq_int,P.split (l2_sq _),P.split (l2_sq _),
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨f,g,hf,he⟩ := hu i
  obtain ⟨z,hz⟩ := ball i
  have h₁ : (fun x => ‖D.grad u x‖^2) =ᵐ[volume.restrict (piece T i)]
      fun x => ‖g x‖^2 := by
    filter_upwards [he] with x hx
    rw [hx.2]
  have h₂ : (fun x => ‖B.inc u x‖^2) =ᵐ[volume.restrict (piece T i)]
      fun x => f x ^ 2 := by
    filter_upwards [he] with x hx
    rw [hx.1,Real.norm_eq_abs,sq_abs]
  rw [integral_congr_ae h₁,integral_congr_ae h₂]
  exact hf.inverse (T.K i).R hr hz

#print axioms Piecewise.zero
#print axioms Piecewise.add
#print axioms Piecewise.smul
#print axioms Piecewise.grad

end NonLocalLib.Application.I6.Graded.Fifth.Inverse
