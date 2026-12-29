module
public import NonLocalLib.Application.I6DefectMesh
public import NonLocalLib.Application.I6FifthCells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · The cells estimate with the exceptional load term retained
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
variable [Fintype σ] {D : Form T B A}
open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
open Mesh Coordinates Cylinder
variable [CompleteSpace F] [Nonempty ι] {s Y γ κ Q : ℝ} {M : ℕ}
    (P : Physical T A ρ) (hh : h ≤ A) (hp : BoundaryPicks T)
    (hell : Elliptic D) (L : Hats D) {U : Submodule ℝ F} [FiniteDimensional ℝ U]
    (hs : L.trial ≤ U) (S : Scale s Y)
open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable {τ : Measure (Plane d)} [IsFiniteMeasure τ]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {J₀ μ R₀ a b : ℝ} {z w u : Lp ℝ 2 (baseVol T)}
    (O : Ordinary T τ G) (hl : collars T τ J₀)

include hh hp hell hs hl in
-- claim: I6-t5-16@1
/-- For the piecewise constant control in (5.28) and the spectral
trace in (5.29) the horizontal state cost includes the exceptional
error. The projection onto cell means does not require an H² lift.
No uniform estimate of the exceptional term is included. -/
theorem defect_cells (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    (hab : a ≤ b)
    (hm : 0 < μ) (sign : s ≤ 1/2 → a ≤ 0 ∧ 0 ≤ b)
    (hu : B.sob (1-s) u R₀)
    (hz : z ∈ box (baseVol T) a b) (hw : w ∈ discreteBox T a b)
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state (cylinder B S (D.injective P.factor)).J) u μ)
      (box (baseVol T) a b) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost
      (discrete (cylinder B S (D.injective P.factor)).J (gridSpace B S (D.injective P.factor) γ M U)) u μ)
      (discreteBox T a b) w) :
    ∃ v : G, O.val v = z ∧ (s ≤ 1/2 → O.trace v = 0) ∧
    let J := (cylinder B S (D.injective P.factor)).J
    let V := gridSpace B S (D.injective P.factor) γ M U
    let K := O.param B s
    let A₀ := totalFactor s γ (Hats.gridCost D U κ M) (meanSize (costFactor A) d * κ) μ B * (Q*K) *
      (countRate Y (2*s) 1 (cellNumber ι M) d * (‖v‖ + B.size (1-s) u))
    let D₀ := cellFactor₀ μ (B.embed s)
    ‖w-z‖ ≤ D₀ * A₀ ∧
      B.sob s (discrete J V w - state J z) ((B.embed s * D₀+1)*A₀) := by
  have mesh := L.defect_mesh P hh hp hell hs S diam height grade layers
  let _ := O.lattice
  let _ : FiniteDimensional ℝ (controls T) := cell_finite P.partition.controls
  let X := O.data D hl P.factor
  let J := (cylinder B S (D.injective P.factor)).J
  let E := cylinder B S (D.injective P.factor)
  have heq : box (baseVol T) a b =
      boxOf (baseVol T) (O.val (O.fixed a)) (O.val (O.fixed b)) := by
    ext r
    change (∀ᵐ x ∂baseVol T, r x ∈ Icc a b) ↔
      ∀ᵐ x ∂baseVol T, r x ∈ Icc (O.val (O.fixed a) x) (O.val (O.fixed b) x)
    apply eventually_congr
    filter_upwards [O.fixed_value a,O.fixed_value b] with x ha hb
    simp only [ha,hb]
  have h₀ : ∀ᵐ x ∂baseVol T, O.val (O.fixed a) x ≤ O.val (O.fixed b) x := by
    filter_upwards [O.fixed_value a,O.fixed_value b] with x ha hb
    rw [ha,hb]
    exact hab
  have h₁ := (minimum_iff (state J) u μ (box_closed (baseVol T) a b)
    (box_convex (baseVol T) a b) hm hz).mp first
  have hz' := hz
  rw [heq] at hz' h₁
  obtain ⟨v,hv,ht⟩ := X.optimal_H1 (D := E) (lo := O.fixed a) (hi := O.fixed b)
    h₀ hm (fun h => O.fixed_sign (sign h)) hu hz' h₁
  refine ⟨v,hv,ht,?_⟩
  have emb := (X.embedding E.order).choose_spec
  have hr := emb.2 v ht
  rw [hv] at hr
  have hk : 0 < κ := by
    have hd : 0 < κ/(M:ℝ) := diam ▸ T.positive
    have hq := (lt_div_iff₀ (by positivity : (0:ℝ) < M)).mp hd
    rwa [zero_mul] at hq
  have pos : 0 ≤ meanSize (costFactor A) d * κ := mul_nonneg (Real.sqrt_nonneg _) hk.le
  have base : B.Means (controls T) (meanSize (costFactor A) d * κ / (M:ℝ)) := by
    rw [mul_div_assoc,← diam]
    exact (L.coordinates P hh).means
  rw [O.param_eq D hl P.factor S.order]
  exact mesh.fully_discrete (n:=d) (number_pos layers) (zero_le_one.trans hq)
    (number_le hq number) emb.1 (norm_nonneg v) pos base hr hu.exact_norm.1 hm
    P.partition.controls P.closed hz hw first second

#print axioms defect_cells

end NonLocalLib.Application.I6.Graded.Fifth
