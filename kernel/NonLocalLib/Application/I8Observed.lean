module

public import NonLocalLib.Application.I8
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
open NonLocalLib.Kernel.Variational NonLocalLib.Kernel.Optimality

namespace NonLocalLib.Application.I8.Penalty

/-!
# I8 · Robin penalties in the energy space

The penalized datum is the exterior trace of an energy lifting.
The limit prescribes exactly the trace observed by the weight κ.
We use the graph norm of the energy and the observation and impose
no coercivity assumption on just the difference seminorm.
-/

variable {E Z W H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Trace

variable (R : E →L[ℝ] Z)

def form (n : ℕ) : E →L[ℝ] StrongDual ℝ E :=
  (pivotLoad (ContinuousLinearMap.id ℝ E)) + (n : ℝ) • (pivotLoad R).comp R

omit [CompleteSpace E] in
theorem bilinear (n : ℕ) (x y : E) : form R n x y = ⟪x,y⟫ + n * ⟪R x,R y⟫ := rfl

omit [CompleteSpace E] in
theorem coercive (n : ℕ) : IsCoercive (form R n) := by
  refine ⟨1,one_pos,fun x => ?_⟩
  rw [bilinear,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,one_mul,← sq]
  exact le_add_of_nonneg_right (by positivity)

def penalty (n : ℕ) : E →L[ℝ] E :=
  (solve (form R n) (coercive R n)).comp
    (((n:ℝ)+1) • (pivotLoad R).comp R)

theorem equation (n : ℕ) (x y : E) :
    ⟪penalty R n x,y⟫ + n * ⟪R (penalty R n x),R y⟫ = ((n:ℝ)+1)*⟪R x,R y⟫ := by
  rw [← bilinear]
  exact solve_apply (form R n) (coercive R n)
    ((((n:ℝ)+1) • (pivotLoad R).comp R) x) y

theorem symmetric (n : ℕ) (x y : E) :
    ⟪penalty R n x,y⟫ = ⟪x,penalty R n y⟫ := by
  have h := equation R n x (penalty R n y)
  have k := equation R n y (penalty R n x)
  rw [real_inner_comm (penalty R n x) (penalty R n y),
    real_inner_comm (R (penalty R n x)) (R (penalty R n y)),
    real_inner_comm (R (penalty R n x)) (R y)] at k
  have e : ⟪R x,R (penalty R n y)⟫ = ⟪R (penalty R n x),R y⟫ :=
    mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0) (h.symm.trans k)
  have a := equation R n x y
  have b := equation R n y x
  rw [real_inner_comm x (penalty R n y),real_inner_comm (R x) (R (penalty R n y)),
    e,real_inner_comm (R x) (R y)] at b
  exact add_right_cancel (a.trans b.symm)

def limitState : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - R.ker.starProjection

theorem observed (x : E) : R (limitState R x) = R x := by
  change R (x - R.ker.starProjection x) = _
  rw [map_sub,show R (R.ker.starProjection x) = 0 from R.ker.starProjection_apply_mem x,
    sub_zero]

theorem harmonic (x : E) : limitState R x ∈ R.kerᗮ := R.ker.sub_starProjection_mem_orthogonal x

theorem residual (n : ℕ) {x q : E} (h : R q = R x) (v : E) :
    ⟪q - penalty R n x,v⟫ + n * ⟪R (q - penalty R n x),R v⟫ =
      ⟪q,v⟫ - ⟪R q,R v⟫ := by
  rw [map_sub,inner_sub_left,inner_sub_left,h]
  linarith only [equation R n x v]

theorem uniform (hR : ∀ x, ‖R x‖ ≤ ‖x‖) (n : ℕ) (x : E) :
    ‖penalty R n x‖ ≤ 3*‖x‖ := by
  let e := x - penalty R n x
  have h : ‖e‖^2 + n * ‖R e‖^2 = ⟪x,e⟫ - ⟪R x,R e⟫ := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    exact residual R n rfl e
  have l := (real_inner_le_norm (-R x) (R e)).trans
    (mul_le_mul ((norm_neg (R x)).le.trans (hR x)) (hR e) (norm_nonneg _) (norm_nonneg _))
  rw [inner_neg_left] at l
  have u : ‖e‖ ≤ 2*‖x‖ := by
    rcases (norm_nonneg e).eq_or_lt with hz|hp
    · rw [← hz]
      positivity
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [h,real_inner_le_norm x e,l,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖R e‖)]
  have a : ‖penalty R n x‖ ≤ ‖x‖ + ‖e‖ := by
    simpa [e] using norm_sub_le x e
  linarith only [a,u]

variable [CompleteSpace Z]

theorem approximation (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : Z, ‖limitState R x - ContinuousLinearMap.adjoint R z‖ < ε := by
  have h := harmonic R x
  rw [R.orthogonal_ker] at h
  change limitState R x ∈ closure (Set.range (ContinuousLinearMap.adjoint R)) at h
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := Metric.mem_closure_iff.mp h ε hε
  exact ⟨z,by rwa [dist_eq_norm] at hz⟩

private theorem error_bound (contract : ∀ x, ‖R x‖ ≤ ‖x‖) (n : ℕ) (x : E) (z : Z) :
    ‖limitState R x - penalty R n x‖^2 ≤
    4*‖limitState R x - ContinuousLinearMap.adjoint R z‖^2 +
    2 * (‖z - R (limitState R x)‖^2 / ((n:ℝ)+1)) := by
  let u := limitState R x
  let e := u - penalty R n x
  let a := u - ContinuousLinearMap.adjoint R z
  let b := z - R u
  have eq : ‖e‖^2 + n * ‖R e‖^2 = ⟪a,e⟫ + ⟪b,R e⟫ := by
    have h := residual R n (observed R x) e
    change ⟪e,e⟫ + n * ⟪R e,R e⟫ = ⟪u,e⟫ - ⟪R u,R e⟫ at h
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    rw [h]
    unfold a b
    rw [inner_sub_left,inner_sub_left,ContinuousLinearMap.adjoint_inner_left]
    ring
  have h : ‖e‖^2 + n * ‖R e‖^2 ≤ ‖a‖*‖e‖ + ‖b‖*‖R e‖ :=
    eq.le.trans (add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _))
  have hR : ‖R e‖ ≤ ‖e‖ := by
    exact contract e
  have a1 : ‖e‖^2 + ((n:ℝ)+1) * ‖R e‖^2 ≤ 2*‖a‖*‖e‖ + 2*‖b‖*‖R e‖ := by
    nlinarith only [h,(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hR,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖R e‖)]
  have a2 : 2*‖b‖*‖R e‖ ≤ ((n:ℝ)+1)*‖R e‖^2 + ‖b‖^2/((n:ℝ)+1) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (((n:ℝ)+1)*‖R e‖-‖b‖)]
  change ‖e‖^2 ≤ 4*‖a‖^2 + 2*(‖b‖^2/((n:ℝ)+1))
  nlinarith only [a1,a2,sq_nonneg (‖e‖-2*‖a‖)]

theorem strong (contract : ∀ x, ‖R x‖ ≤ ‖x‖) (x : E) :
    Tendsto (fun n => penalty R n x) atTop (𝓝 (limitState R x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hp
  obtain ⟨z,hz⟩ := approximation R x (show 0 < ε/4 by positivity)
  have l : Tendsto (fun n : ℕ => ‖z - R (limitState R x)‖^2 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  filter_upwards [l.eventually (gt_mem_nhds (by positivity : 0 < ε^2/4))] with n hn
  rw [dist_comm,dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hp.le).mp
  refine (error_bound R contract n x z).trans_lt ?_
  have h := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hz
  nlinarith only [h,hn,sq_pos_of_pos hp]

theorem limit_symmetric (contract : ∀ x, ‖R x‖ ≤ ‖x‖) (x y : E) :
    ⟪limitState R x,y⟫ = ⟪x,limitState R y⟫ := by
  have l := (strong R contract x).inner (𝕜 := ℝ) (tendsto_const_nhds (x := y))
  have r := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (strong R contract y)
  exact tendsto_nhds_unique (l.congr' (Eventually.of_forall fun n => symmetric R n x y)) r

theorem strong_moving (contract : ∀ x, ‖R x‖ ≤ ‖x‖) {x : ℕ → E} {y : E}
    (h : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => penalty R n (x n)) atTop (𝓝 (limitState R y)) := by
  have l : Tendsto (fun n => penalty R n (x n) - penalty R n y) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (show Tendsto (fun n => 3*‖x n - y‖) _ _ from ?_)
    · rw [← map_sub]
      exact uniform R contract _ _
    simpa using (h.sub_const y).norm.const_mul 3
  simpa only [sub_add_cancel,zero_add] using l.add (strong R contract y)

end Trace

open Trace

omit [CompleteSpace W] [CompleteSpace H] in
private theorem minimizer_gap (S U : W →L[ℝ] H) {K : Set W} {z w : W}
    {a : ℝ} (ha : 0 < a) (y : H)
    (hz : z ∈ K) (hw : w ∈ K)
    (f : Stationary S y a K z) (g : Stationary U y a K w)
    {p q : W} (hp : ∀ d, ⟪p,d⟫ = ⟪S z - y,S d⟫) (hq : ∀ d, ⟪q,d⟫ = ⟪U z - y,U d⟫) :
    ‖w-z‖ ≤ ‖p-q‖ / a := by
  apply norm_le_div_of_energy _ ha (norm_nonneg _)
  refine le_trans ?_ (real_inner_le_norm (p-q) (w-z))
  have h := f w hw
  have i := g z hz
  rw [← neg_sub w z,map_neg,inner_neg_right,inner_neg_right] at i
  have e : U w - y = (U z - y) + U (w-z) := by rw [map_sub]; abel
  have r : ⟪w,w-z⟫ = ⟪z,w-z⟫ + ‖w-z‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← inner_add_left,add_sub_cancel]
  rw [e,inner_add_left,real_inner_self_eq_norm_sq,r] at i
  rw [inner_sub_left,hp,hq]
  linarith only [h,i,sq_nonneg ‖U (w-z)‖]

variable [CompleteSpace Z] (I : E →L[ℝ] H) (R : E →L[ℝ] Z) (L : W →L[ℝ] E)

def interior (P : E →L[ℝ] E) := I.comp (P.comp L)

private theorem gradient_eq (P : E →L[ℝ] E) (sym : ∀ x y, ⟪P x,y⟫ = ⟪x,P y⟫)
    (y : H) (z d : W) :
    ⟪ContinuousLinearMap.adjoint L (P (ContinuousLinearMap.adjoint I
        (interior I L P z - y))),d⟫ = ⟪interior I L P z - y,interior I L P d⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_left,sym,ContinuousLinearMap.adjoint_inner_left]
  rfl

private theorem optimal_limit (contract : ∀ x, ‖R x‖ ≤ ‖x‖)
    {K : Set W} {z : W} {w : ℕ → W} {a : ℝ} (ha : 0 < a) (y : H)
    (hz : z ∈ K) (hw : ∀ n, w n ∈ K)
    (f : Stationary (interior I L (limitState R)) y a K z)
    (g : ∀ n, Stationary (interior I L (penalty R n)) y a K (w n)) :
    Tendsto w atTop (𝓝 z) ∧
    Tendsto (fun n => penalty R n (L (w n))) atTop (𝓝 (limitState R (L z))) := by
  let Q := fun (P : E →L[ℝ] E) =>
    ContinuousLinearMap.adjoint L (P (ContinuousLinearMap.adjoint I (interior I L P z - y)))
  have l : Tendsto (fun n => Q (penalty R n)) atTop (𝓝 (Q (limitState R))) := by
    have a := (I.continuous.continuousAt.tendsto.comp (strong R contract (L z))).sub_const y
    have b := (ContinuousLinearMap.adjoint I).continuous.continuousAt.tendsto.comp a
    exact (ContinuousLinearMap.adjoint L).continuous.continuousAt.tendsto.comp
      (strong_moving R contract b)
  have c : Tendsto w atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have p (n : ℕ) : ‖w n - z‖ ≤ ‖Q (limitState R) - Q (penalty R n)‖ / a :=
      minimizer_gap _ _ ha y hz (hw n) f (g n)
        (gradient_eq I L _ (limit_symmetric R contract) y z)
        (gradient_eq I L _ (symmetric R n) y z)
    refine squeeze_zero (fun _ => norm_nonneg _) p ?_
    simpa using (l.const_sub (Q (limitState R))).norm.div_const a
  exact ⟨c,strong_moving R contract (L.continuous.continuousAt.tendsto.comp c)⟩

/-- The interior tracking problem for an exterior lifting has a
unique minimizer characterized by the variational inequality. -/
def Optimal (K : Set W) (y : H) (a : ℝ) (P : E →L[ℝ] E) (z : W) :=
  z ∈ K ∧ IsMinOn (cost (interior I L P) y a) K z

def Characterized (K : Set W) (y : H) (a : ℝ) (P : E →L[ℝ] E) :=
  (∃! z, Optimal I L K y a P z) ∧
    ∀ z ∈ K, IsMinOn (cost (interior I L P) y a) K z ↔
      Stationary (interior I L P) y a K z

omit [CompleteSpace E] in
private theorem optimality {K : Set W} (ne : K.Nonempty) (closed : IsClosed K)
    (cv : Convex ℝ K) (y : H) {a : ℝ} (ha : 0 < a) (P : E →L[ℝ] E) :
    Characterized I L K y a P :=
  ⟨existsUnique_minimum _ _ _ ne closed cv ha,fun _ hz => minimum_iff _ _ _ closed cv ha hz⟩

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X}

-- claim: I8-result-1@2
/-- Abstract and §§4–6, in particular (6.16) and (6.33), with the
exterior trace observed by κ and energy-liftable controls. D is the
weighted difference on the interacting pairs. In the standard energy
realization I is the interior restriction and R the exterior restriction
in L²(κ dx). Full exterior Dirichlet data require κ positive a.e.
The conclusion includes both optimality systems and the strong limit for
optimal controls as well as states. No unweighted exterior rate is asserted. -/
theorem robinLimit (D : E →L[ℝ] Lp ℝ 2 ρ)
    (normDef : ∀ u, ‖D u‖^2 + ‖R u‖^2 = ‖u‖^2)
    {K : Set W} (ne : K.Nonempty) (closed : IsClosed K) (cv : Convex ℝ K)
    (y : H) {a : ℝ} (ha : 0 < a) :
    ∃ (U : E →L[ℝ] E) (V : ℕ → E →L[ℝ] E),
    (∀ z, R (U (L z)) = R (L z) ∧
      ∀ v, R v = 0 → (∫ p, ⟪D (U (L z)) p,D v p⟫ ∂ρ) = 0) ∧
    (∀ n z v, (∫ p, ⟪D (V n (L z)) p,D v p⟫ ∂ρ) +
       ((n:ℝ)+1) * ⟪R (V n (L z)),R v⟫ = ((n:ℝ)+1) * ⟪R (L z),R v⟫) ∧
    (∀ z, Tendsto (fun n => V n (L z)) atTop (𝓝 (U (L z)))) ∧
    Characterized I L K y a U ∧
    (∀ n, Characterized I L K y a (V n)) ∧
    ∀ z (w : ℕ → W), Optimal I L K y a U z → (∀ n, Optimal I L K y a (V n) (w n)) →
      Tendsto w atTop (𝓝 z) ∧
      Tendsto (fun n => V n (L (w n))) atTop (𝓝 (U (L z))) := by
  have contract (x : E) : ‖R x‖ ≤ ‖x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (normDef x))
  have e (x v : E) : (∫ p, ⟪D x p,D v p⟫ ∂ρ) + ⟪R x,R v⟫ = ⟪x,v⟫ := by
    rw [← L2.inner_def]
    have h := normDef (x+v)
    rw [map_add,map_add,norm_add_sq_real,norm_add_sq_real,norm_add_sq_real] at h
    linarith only [normDef x,normDef v,h]
  refine ⟨limitState R,penalty R,?_,?_,fun z => strong R contract (L z),
    optimality I L ne closed cv y ha _,fun _ => optimality I L ne closed cv y ha _,?_⟩
  · intro z
    refine ⟨observed R _,?_⟩
    intro v hv
    have h : ⟪limitState R (L z),v⟫ = 0 := by
      rw [real_inner_comm]
      exact harmonic R (L z) v hv
    simpa only [hv,inner_zero_right,add_zero,h] using e (limitState R (L z)) v
  · intro n z v
    linarith only [e (penalty R n (L z)) v,equation R n (L z) v]
  intro z w hz hw
  exact optimal_limit I R L contract ha y hz.1 (fun n => (hw n).1)
    ((minimum_iff _ _ _ closed cv ha hz.1).mp hz.2)
    (fun n => (minimum_iff _ _ _ closed cv ha (hw n).1).mp (hw n).2)

#print axioms robinLimit

end NonLocalLib.Application.I8.Penalty
end
