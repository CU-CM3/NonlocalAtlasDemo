module

public import NonLocalLib.Application.E6ChamberDiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport a finite reference graph across varying spectral orders
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {e : HilbertBasis ℕ ℝ H} {a b : ℕ → ℝ} {x y u v : H}

theorem piece_limit {a' : ℕ → ℕ → ℝ} (ha : ∀ i, Tendsto (fun n => a' n i) atTop (𝓝 (a i)))
    (s : Finset ℕ) (e : HilbertBasis ℕ ℝ H) :
    Tendsto (fun n => modeSum e s (a' n)) atTop (𝓝 (modeSum e s a)) := by
  unfold modeSum
  apply tendsto_finsetSum
  intro i _
  exact (ha i).smul_const (e i)

/-- Approximate any fixed reference pair by a pair in each nearby graph.
There is no uniformity requirement in the mode index. -/
theorem Graph.follow (h : Graph e a x y) {a' : ℕ → ℕ → ℝ}
    (ha : ∀ i, Tendsto (fun n => a' n i) atTop (𝓝 (a i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ u v, Graph e (a' n) u v ∧ dist u x < δ ∧ dist v y < δ := by
  obtain ⟨j,hx,hy⟩ := ((Metric.tendsto_nhds.mp (reconstruct e x) (δ/2) (half_pos hδ)).and
    (Metric.tendsto_nhds.mp (reconstruct e y) δ hδ)).exists
  let s := Finset.range j
  let b := fun i => ⟪e i,y⟫
  let c := fun (n i : ℕ) => -a' n i * b i
  have ht : Tendsto (fun n => modeSum e s (c n)) atTop (𝓝 (modeSum e s fun i => ⟪e i,x⟫)) := by
    apply piece_limit
    intro i
    rw [h i]
    exact (ha i).neg.mul_const _
  filter_upwards [Metric.tendsto_nhds.mp ht (δ/2) (half_pos hδ)] with n hn
  exact ⟨_,_,graph_piece s b, (dist_triangle _ _ x).trans_lt
    ((add_lt_add hn hx).trans_eq (add_halves δ)), hy⟩

end NonLocalLib.Application.E6Cylinder.Trajectories
