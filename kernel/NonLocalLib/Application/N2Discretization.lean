module

public import NonLocalLib.Kernel.Variational

/-!
# N2 · Galerkin discretization at a fixed model parameter

Use the mesh set itself as index, with its filter toward zero.
This includes real mesh sizes in (0,h₀] and a prescribed family of meshes.
-/

@[expose] public section

noncomputable section

open Filter Topology NonLocalLib.Kernel.Variational

namespace NonLocalLib.Application.N2

variable {X I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

-- claim: N2-theorem-2-6@1
/-- Theorem 2.6. Choose the fixed energy space, including the terminal one.
The load is any continuous functional on it. In (2.5) the sequence of
mesh sizes tending to zero is prescribed and the approximants may depend
on it. The bound holds at every mesh, and its right side tends to zero. -/
theorem meshLimit (L : Filter I) [L.IsCountablyGenerated]
    (B : X →L[ℝ] X →L[ℝ] ℝ) (co : IsCoercive B)
    (W : I → Submodule ℝ X) [∀ i, CompleteSpace (W i)] (f : StrongDual ℝ X)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (lower : ∀ u, c * ‖u‖ ^ 2 ≤ B u u)
    (upper : ∀ u v, |B u v| ≤ C * ‖u‖ * ‖v‖)
    (approx : ∀ u : X, ∀ k : ℕ → I, Tendsto k atTop L →
      ∃ t : ℕ → X, (∀ n, t n ∈ W (k n)) ∧ Tendsto t atTop (𝓝 u)) :
    (∀ v, B (solve B co f) v = f v) ∧
    (∀ i, ∀ v ∈ W i, B (galerkin B co (W i) f) v = f v) ∧
    (∀ i, ‖(galerkin B co (W i) f : X) - solve B co f‖ ≤
      C / c * ⨅ v : W i, ‖(v : X) - solve B co f‖) ∧
    Tendsto (fun i => C / c * ⨅ v : W i, ‖(v : X) - solve B co f‖) L (𝓝 0) ∧
    Tendsto (fun i => (galerkin B co (W i) f : X)) L (𝓝 (solve B co f)) := by
  have hlim : Tendsto (fun i => Metric.infDist (solve B co f) (W i : Set X)) L (𝓝 0) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro k hk
    obtain ⟨t, ht, h⟩ := approx (solve B co f) k hk
    apply squeeze_zero (fun _ => Metric.infDist_nonneg)
      (fun n => Metric.infDist_le_dist_of_mem (ht n))
    simpa only [dist_self] using (tendsto_const_nhds (x := solve B co f)).dist h
  have eq (i : I) : (⨅ v : W i, ‖(v : X) - solve B co f‖) =
      Metric.infDist (solve B co f) (W i : Set X) := by
    rw [Metric.infDist_eq_iInf]
    exact iInf_congr fun v => by rw [dist_comm, dist_eq_norm]
  refine ⟨solve_apply B co f, fun i => galerkin_apply B co (W i) f, ?_, ?_,
    galerkin_converges B co W f hc hC lower upper hlim⟩
  · intro i
    rw [eq]
    exact galerkin_bound B co (W i) f hc hC lower upper
  · simpa only [eq, mul_zero] using hlim.const_mul (C / c)

#print axioms meshLimit

end NonLocalLib.Application.N2
