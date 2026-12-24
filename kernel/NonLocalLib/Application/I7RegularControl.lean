module

public import NonLocalLib.Application.I7SobolevScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.I7.Approximation

open NonLocalLib.Kernel.Optimality

open NonLocalLib.Kernel.Variational

/-!
# I7 · Regularity of the optimal control

Use (19) as the smooth-domain regularity theorem for a single solve.
The load may be a genuine distribution. For the L² target and control,
order at most zero imposes no extra requirement on representatives.
-/

variable {X Y E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure Y} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗᵢ[ℝ] Lp ℝ 2 ν) (J : E →L[ℝ] Lp ℝ 2 μ)
    {s ε a b α : ℝ} {n : ℕ}

/-- Sobolev loads through order one, paired with the energy space. The
last field is Proposition 1 (19), keeping only the orders used here. -/
structure Scale (s ε : ℝ) (n : ℕ) where
  load : ℝ → Submodule ℝ (StrongDual ℝ E)
  lower : ∀ r t, -s ≤ r → r ≤ t → load t ≤ load r
  embed : ∀ (v : Lp ℝ 2 μ) r, -s ≤ r → r ≤ 1 →
    Orders μ n v r → pivotLoad J v ∈ load r
  regularity : ∀ (d : StrongDual ℝ E) r, -s ≤ r → d ∈ load r → ∀ u : E,
    (∀ v : E, (∫ y, ⟪D u y,D v y⟫ ∂ν) = d v) →
      Orders μ n (J u) (s + min (s+r) (1/2-ε))

variable (G : Scale D J s ε n) (f : StrongDual ℝ E) (y : Lp ℝ 2 μ)

theorem pair_gain (hs : 0 < s) (lt : s < 1) (ep : 0 < ε) (small : ε < 1/2)
    (hα : 0 < α)
    (hf : f ∈ G.load (max (-s) (1/2-3*s-ε)))
    (hy : Orders μ n y (min (1-2*s) (1/2-s-ε)))
    (u p : E) (z : Lp ℝ 2 μ)
    (stateEq : ∀ v, (∫ w, ⟪D u w,D v w⟫ ∂ν) = f v + ⟪z,J v⟫)
    (adjointEq : ∀ v, (∫ w, ⟪D v w,D p w⟫ ∂ν) = ⟪J u-y,J v⟫)
    (proj : ∀ᵐ x ∂μ, z x = min b (max a (-J p x / α))) :
    Orders μ n z (min 1 (1/2+s-ε)) := by
  have mz := (Lp.stronglyMeasurable z).measurable
  refine I7Regularity.bootstrap (Orders μ n) (u := J u) (p := J p) hs lt ep small hα
    mz proj ?_ (fun _ _ _ _ e h => orders_mono h e) ?_ ?_ ?_ (orders_clip hα mz proj)
  · exact ⟨fun _ h _ e => False.elim ((not_le.mpr h) e),
      fun e => False.elim (not_le_of_gt zero_lt_one e)⟩
  · intro r lo hi hz
    have m : r ≤ 1 := hi.trans (max_le (by linarith) (by linarith))
    exact G.regularity (f + pivotLoad J z) r lo
      ((G.load r).add_mem (G.lower _ _ lo hi hf) (G.embed z r lo m hz))
      u stateEq
  · intro r lo hi hu
    have m : r ≤ 1 := (hi.trans (min_le_left _ _)).trans (by linarith)
    have d : pivotLoad J (J u-y) ∈ G.load r := by
      rw [map_sub]
      exact (G.load r).sub_mem (G.embed _ _ lo m hu)
        (G.embed _ _ lo m (orders_mono hy hi))
    apply G.regularity _ r lo d p
    intro v
    rw [← L2.inner_def,real_inner_comm,L2.inner_def,adjointEq]
    rfl
  intro r hr hr'
  exact ⟨weight n r,weight_meas _ _,weight_nonneg _ _,fun h => h.1 _ hr hr' le_rfl,
    orders_of_density mz hr'⟩

-- claim: I7-result-3@2
/-- Theorem 3, pp. 7–8, qualitative regularity preceding (21).
With a general background load, the unique state equation identifies
the state map in the cost. Optimality gives (18). Applying (19) to both
equations repeatedly and proving clipping also at the endpoint yields
the claimed order even for arbitrarily small positive s. -/
theorem regularControl [CompleteSpace E] (hs : 0 < s) (lt : s < 1)
    (ep : 0 < ε) (small : ε < 1/2) (ab : a < b) (hα : 0 < α)
    (hf : f ∈ G.load (max (-s) (1/2-3*s-ε)))
    (hy : Orders μ n y (min (1-2*s) (1/2-s-ε)))
    (S : Lp ℝ 2 μ → E)
    (weak : ∀ z v, (∫ w, ⟪D (S z) w,D v w⟫ ∂ν) = f v + ⟪z,J v⟫)
    {z : Lp ℝ 2 μ} (hz : z ∈ box μ a b)
    (opt : IsMinOn (fun w => ‖J (S w)-y‖^2/2 + α/2*‖w‖^2) (box μ a b) z) :
    Orders μ n z (min 1 (1/2+s-ε)) := by
  obtain ⟨U,P,st,adj,conditions⟩ := Source.characterization D J f y ab hα
  have eq : S = U := by
    funext w
    apply ext_inner_right ℝ
    intro v
    rw [← D.inner_map_map,← D.inner_map_map (U w),L2.inner_def,L2.inner_def,weak,st]
  rw [eq] at opt
  have clip := (conditions z hz).2.mp ((conditions z hz).1.mp opt)
  exact pair_gain D J G f y hs lt ep small hα hf hy (U z) (P z) z (st z) (adj z) clip

#print axioms pair_gain
#print axioms regularControl

end NonLocalLib.Application.I7.Approximation
end
