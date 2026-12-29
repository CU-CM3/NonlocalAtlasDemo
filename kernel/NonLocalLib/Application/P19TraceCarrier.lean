module
public import NonLocalLib.Application.P19Strain
public import NonLocalLib.Application.AmbientSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · State the geometric trace inputs without a strain, a jump budget, or the weak equation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}

/-- The geometric part of the ambient trace theorem. There is no
assumed deformation measure identity, strain or integrability of the
jump amplitude here. The simultaneous choice of orientation and trace
difference is the one used in the surface formula. -/
structure TraceCarrier (k : ℕ) (U : Set (Body d)) (w : Body d → Body d) where
  set : Set (Body d)
  normal : Body d → Body d
  jump : Body d → Body d
  inside : set ⊆ U
  charts : Oriented k set normal
  represents : set =ᵐ[surface k (Body d)] jumpSet U w
  measurable : Measurable jump
  traces : ∀ x ∈ set, ∃ p m : Body d, p ≠ m ∧ traceAt w x (normal x) p ∧
    traceAt w x (-normal x) m ∧ jump x = p - m

def TraceCarrier.read (T : TraceCarrier k U w) (e : Body d) :=
  orientedValue T.normal e (fun x => ⟪T.jump x,e⟫)

def lineOf (w : Body d → Body d) (e : Body d) (z : Screen e) :=
  (fun x => ⟪w x,e⟫) ∘ point e z

/-- On intersections with the proposed surface, differences of
one-sided essential limits agree with its signed trace projections. -/
def MatchesOne (T : TraceCarrier k U w) (e : Body d) :=
  ∀ᵐ z : Screen e ∂volume, ∀ t ∈ chord T.set e z, ∃ l r : ℝ,
    Tendsto (lineOf w e z) (leftSide t) (𝓝 l) ∧
    Tendsto (lineOf w e z) (rightSide t) (𝓝 r) ∧ r - l = T.read e (point e z t)

def Matches (T : TraceCarrier k U w) (B : Module.Basis (Fin d) ℝ (Body d)) :=
  ∀ i j, B i+B j ≠ 0 → MatchesOne T (unitRay (B i+B j))

variable {T : TraceCarrier k U w}

theorem TraceCarrier.null (T : TraceCarrier k U w) (hd : d = k+1) :
    volume T.set = 0 := by
  have : NeZero d := ⟨by omega⟩
  let a := axes d 0
  have ha : ‖a‖ = 1 := (axes d).norm_eq_one 0
  apply zero_volume_of_countable_sections ha T.charts.borel
  exact T.charts.covered.countable_lines (by simpa [Body] using hd) ha

theorem MatchesOne.atoms (hm : MatchesOne T e) (F : SectionsFor U w e) :
    ∀ᵐ z : Screen e ∂volume, ∀ t ∈ chord T.set e z,
      atomValue (F.sites z) (F.atoms z) t = T.read e (point e z t) := by
  filter_upwards [hm,F.law] with z hz hl t ht
  obtain ⟨l,r,hh,hg,he⟩ := hz t ht
  exact (hl.1.value (T.inside ht) hh hg).trans he

theorem TraceCarrier.read_measurable (T : TraceCarrier k U w) (e : Body d) :
    Measurable (T.read e) :=
  sign_measurable T.charts.normal e (dot_measurable T.measurable e)

#print axioms TraceCarrier.null
#print axioms MatchesOne.atoms
#print axioms TraceCarrier.read_measurable

end NonLocalLib.Application.P19.BoundedDeformation
