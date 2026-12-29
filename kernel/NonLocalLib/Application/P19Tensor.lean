module
public import NonLocalLib.Application.P19BasisMeasure
public import NonLocalLib.Application.AmbientBorel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The entries on every Borel set form a symmetric bilinear tensor
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}

theorem component_add (hw : IntegrableOn w U) (h : TestOn U φ)
    (p q r : Body d) :
    component U w (p+q) r φ = component U w p r φ + component U w q r φ := by
  have hi := local_integrable hw h.diff h.compact
  have ha : work U w φ (p+q) r = work U w φ p r + work U w φ q r := by
    rw [work,work,work,← integral_add (hi _ _) (hi _ _)]
    simp_rw [inner_add_right,add_mul]
  have hb : work U w φ r (p+q) = work U w φ r p + work U w φ r q := by
    rw [work,work,work,← integral_add (hi _ _) (hi _ _)]
    simp_rw [map_add,mul_add]
  unfold component
  rw [ha,hb]
  ring

theorem BD.add_entry (h : BD U w) (ho : IsOpen U) (p q r : Body d)
    {A : Set (Body d)} (hA : MeasurableSet A) :
    h.entry (p+q) r A = h.entry p r A + h.entry q r A := by
  have hh := Represents.linear ho (h.acts (p+q) r) (h.acts p r) (h.acts q r) 1 1
  simpa only [one_mul] using hh (by
    intro φ ht
    rw [component_add h.1 ht,one_mul,one_mul]) hA

theorem BD.scale_entry (h : BD U w) (ho : IsOpen U) (p q : Body d) (a : ℝ)
    {A : Set (Body d)} (hA : MeasurableSet A) :
    h.entry (a • p) q A = a * h.entry p q A := by
  have hh := Represents.linear ho (h.acts (a • p) q) (h.acts p q) (h.acts p q) a 0
  simpa only [zero_mul,add_zero] using hh (by
    intro φ _
    have ha := smul_work (U:=U) (w:=w) φ p q a 1
    have hb := smul_work (U:=U) (w:=w) φ q p 1 a
    rw [one_smul,mul_one] at ha
    rw [one_smul,one_mul] at hb
    unfold component
    rw [ha,hb]
    ring) hA

def BD.tensor (h : BD U w) (ho : IsOpen U)
    {A : Set (Body d)} (hA : MeasurableSet A) :
    Body d →ₗ[ℝ] Body d →ₗ[ℝ] ℝ where
  toFun p := {
    toFun := fun q => h.entry p q A
    map_add' := fun q r => by rw [h.symm ho p,h.add_entry ho _ _ _ hA,h.symm ho q p,h.symm ho r p]
    map_smul' := fun a q => by
      rw [h.symm ho p,h.scale_entry ho _ _ _ hA,h.symm ho q p]
      rfl }
  map_add' p q := by
    ext r
    exact h.add_entry ho p q r hA
  map_smul' a p := by
    ext q
    exact h.scale_entry ho p q a hA

theorem BD.tensor_symm (h : BD U w) (ho : IsOpen U)
    {A : Set (Body d)} (hA : MeasurableSet A) (p q : Body d) :
    h.tensor ho hA p q = h.tensor ho hA q p := by
  change h.entry p q A = h.entry q p A
  rw [h.symm ho]

#print axioms component_add
#print axioms BD.add_entry
#print axioms BD.scale_entry
#print axioms BD.tensor_symm

end NonLocalLib.Application.P19.BoundedDeformation
