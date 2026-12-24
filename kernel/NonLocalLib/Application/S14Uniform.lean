module

public import NonLocalLib.Application.S14Fixed
public import NonLocalLib.Application.S14Projection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S14 · Error for kernels with only a finite second moment

For positive degree use a translation inverse estimate in L¹ on the
trial space. For constants on a uniform mesh the translated test is a
whole-cell shift plus a strip of width at most the translation distance.
This makes a second spatial difference appear on the *smooth* side of
the pairing. No inverse power of the horizon or mass of the unweighted
kernel is required.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S14Uniform
open NonLocalLib.Kernel S14Periodic S14Fixed S14.Projection Set MeasureTheory Real
open scoped Topology

variable {L : ℝ} [Fact (0 < L)]
variable {V : Submodule ℝ (Space L)} [V.HasOrthogonalProjection]

def mass (v : Space L) := ∫ z : AddCircle L, |v z|

def MaxAbs (u : Space L) (B : ℝ) : Prop := ∀ᵐ z ∂volume, |u z| ≤ B

theorem test {u : Space L} {B : ℝ} (hu : MaxAbs u B) (v : Space L) :
    |inner ℝ u v| ≤ B * mass v := by
  unfold mass
  rw [L2.inner_def, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  have hv : Integrable (fun z => |v z|) volume := ((Lp.memLp v).integrable (by norm_num)).abs
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) u v).abs (hv.const_mul B)
  filter_upwards [hu] with z hz
  rw [Real.inner_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)

theorem adj (s : ℝ) (v w : Space L) :
    inner ℝ v (jump s w) = inner ℝ (jump (-s) v) w := by
  have h := (shift (L := L) s).inner_map_map (shift (-s) v) w
  rw [shift_cancel] at h
  unfold jump
  rw [inner_sub_left,inner_sub_right,h]

def residual (V : Submodule ℝ (Space L)) [V.HasOrthogonalProjection] (u : Space L) :=
  u - V.starProjection u

theorem orth (u : Space L) {w : Space L} (hw : w ∈ V) :
    inner ℝ (residual V u) w = 0 := Submodule.starProjection_inner_eq_zero _ _ hw

theorem commute (s : ℝ)
    (inv : ∀ v ∈ V, shift s v ∈ V) (back : ∀ v ∈ V, shift (-s) v ∈ V) (u : Space L) :
    V.starProjection (shift s u) = shift s (V.starProjection u) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (inv _ (V.starProjection_apply_mem _))
  intro w hw
  rw [← map_sub]
  have a := (shift (L := L) s).inner_map_map (u - V.starProjection u) (shift (-s) w)
  rw [shift_cancel] at a
  exact a.trans (orth u (back w hw))

variable {h K A : ℝ} {k : ℕ}

/-- An inverse estimate for the test space. When k = 0, a whole-cell
shift lies in the space. The remaining translation is a jump of a
function carried on the crossed strip, of relative width at most |s|/h. -/
structure Tests (V : Submodule ℝ (Space L)) (k : ℕ) (h K : ℝ) : Prop where
  positive : k ≠ 0 → ∀ s (w : Space L), w ∈ V → h * mass (jump s w) ≤ K*|s| *‖w‖
  left : k = 0 → ∀ w ∈ V, shift (-h) w ∈ V
  right : k = 0 → ∀ w ∈ V, shift h w ∈ V
  strip : k = 0 → ∀ s (w : Space L), w ∈ V →
    ∃ v ∈ V, ∃ g : Space L, shift s w = v + jump h g ∧ h * mass g ≤ K*|s| *‖w‖

/-- Supremum-norm part of (4.3). At degree zero also use (4.3) for a
backward first difference. This is a condition on the exact solution
and the trial space only. -/
def Resolved (V : Submodule ℝ (Space L)) [V.HasOrthogonalProjection]
    (k : ℕ) (h A : ℝ) (u : Space L) : Prop :=
  MaxAbs (residual V u) (A*h^(k+1)) ∧
    (k = 0 → MaxAbs (residual V (jump (-h) u)) (A*h^2))

theorem pair {u w : Space L} (t : Tests V k h K) (hw : w ∈ V) (s : ℝ)
    (hh : 0 < h) (h1 : h ≤ 1) (ha : 0 ≤ A) (hk : 0 ≤ K) (hu : Resolved V k h A u) :
    |inner ℝ (residual V u) (jump s w)| ≤ (A*K*rate k h) * |s| * ‖w‖ := by
  by_cases z : k = 0
  · obtain ⟨v,hv,g,d,b⟩ := t.strip z s w hw
    have c : jump (-h) (residual V u) = residual V (jump (-h) u) := by
      have back : ∀ w ∈ V, shift (- -h) w ∈ V := by simpa using t.right z
      unfold jump residual
      rw [map_sub,map_sub,commute (-h) (t.left z) back]
      abel
    rw [jump,d,inner_sub_right,inner_add_right,orth _ hw,orth _ hv,zero_add,sub_zero,adj,c]
    refine (test (hu.2 z) g).trans ?_
    have hroot : h ≤ rate k h := by
      simp only [rate,z,ite_true]
      exact le_sqrt_of_sq_le (by nlinarith)
    calc
      _ = (A*h)*(h * mass g) := by ring
      _ ≤ (A*h)*(K*|s| *‖w‖) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = A*K*h*|s| *‖w‖ := by ring
      _ ≤ _ := by gcongr
  · refine (test hu.1 (jump s w)).trans ?_
    rw [pow_succ, rate, ite_eq_right z]
    calc
      _ = (A*h^k)*(h * mass (jump s w)) := by ring
      _ ≤ (A*h^k)*(K*|s| *‖w‖) := mul_le_mul_of_nonneg_left (t.positive z s w hw) (by positivity)
      _ = _ := by ring

#print axioms pair

theorem pairing {u U Q : Space L} {s : ℝ}
    (tr : Tests V k h K) (hh : 0 < h) (h1 : h ≤ 1) (ha : 0 ≤ A) (hk : 0 ≤ K)
    (hu : Resolved V k h A u) (hf : Resolved V k h (A*s) (jump s u)) (hs : 0 < s)
    (mem : U ∈ V) (hQ : Q ∈ V)
    (aux : ∀ w ∈ V, inner ℝ (jump s U) w = inner ℝ Q w) :
    -inner ℝ (jump s (V.starProjection u - U)) (jump s u - Q) ≤
      s^2 * (‖V.starProjection u - U‖^2 + (A*K*rate k h)^2) := by
  let e := V.starProjection u - U
  let Z := V.starProjection (jump s u) - Q
  let E := residual V u
  let G := residual V (jump s u)
  let R := A*K*rate k h
  have hz : Z ∈ V := V.sub_mem (V.starProjection_apply_mem _) hQ
  have he : e ∈ V := V.sub_mem (V.starProjection_apply_mem _) mem
  have key : inner ℝ (jump s e) Z = ‖Z‖^2 - inner ℝ (jump s E) Z := by
    have d : jump s e + jump s E = jump s u - jump s U := by
      simp only [jump,e,E,residual,map_sub]
      abel
    rw [eq_sub_iff_add_eq, ← inner_add_left,d,inner_sub_left,aux Z hz,
      ← project (x := jump s u) hz, ← inner_sub_left]
    exact real_inner_self_eq_norm_sq Z
  have a : inner ℝ (jump s E) Z ≤ R*s*‖Z‖ := by
    have a := pair tr hz (-s) hh h1 ha hk hu
    rw [adj,neg_neg,abs_neg,abs_of_pos hs] at a
    exact (le_abs_self _).trans a
  have b : -inner ℝ (jump s e) G ≤ R*s^2*‖e‖ := by
    have b := pair tr he s hh h1 (mul_nonneg ha hs.le) hk hf
    rw [abs_of_pos hs] at b
    rw [real_inner_comm]
    exact (neg_le_abs _).trans (b.trans_eq (by unfold R; ring))
  rw [show jump s u - Q = Z + G by dsimp [Z,G,residual]; abel,inner_add_right,key]
  change -(‖Z‖^2 - inner ℝ (jump s E) Z + inner ℝ (jump s e) G) ≤ s^2 * (‖e‖^2 + R^2)
  linarith only [a,b,sq_nonneg (‖Z‖ - R*s/2),sq_nonneg (s*(‖e‖ - R/2)),sq_nonneg (R*s)]

#print axioms pairing

variable {T δ : ℝ} {γ : ℝ → ℝ}

theorem differential {u U du dU : Space L} {Q : ℝ → Space L}
    (tr : Tests V k h K) (hh : 0 < h) (h1 : h ≤ 1) (ha : 0 ≤ A) (hk : 0 ≤ K)
    (hg : IntegrableOn (fun s => s^2 * γ s) (Ioc 0 δ)) (pos : ∀ s ∈ Ioc 0 δ, 0 ≤ γ s)
    (h₀ : Resolved V k h A u)
    (h₁ : ∀ s ∈ Ioc 0 δ, Resolved V k h (A*s) (jump s u))
    (hu : Form V γ δ du (fun s => jump s u))
    (hU : Form V γ δ dU Q) (mem : U ∈ V) (hQ : ∀ s ∈ Ioc 0 δ, Q s ∈ V)
    (aux : ∀ s ∈ Ioc 0 δ, ∀ w ∈ V, inner ℝ (jump s U) w = inner ℝ (Q s) w) :
    2 * inner ℝ (V.starProjection u - U) (V.starProjection du - dU) ≤
      (4 * ∫ s in Ioc 0 δ, s^2 * γ s) * (‖V.starProjection u - U‖^2 + (A*K*rate k h)^2) := by
  let e := V.starProjection u - U
  have he : e ∈ V := V.sub_mem (V.starProjection_apply_mem _) mem
  let C := ‖e‖^2 + (A*K*rate k h)^2
  obtain ⟨iu,eu⟩ := hu e he
  obtain ⟨iU,eU⟩ := hU e he
  have maj :
      (∫ s in Ioc 0 δ, γ s * inner ℝ (jump s e) (Q s) -
        γ s * inner ℝ (jump s e) (jump s u)) ≤ ∫ s in Ioc 0 δ, s^2 * γ s * C := by
    apply integral_mono_ae (iU.sub iu) (hg.mul_const _)
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro s hs
    have q := mul_le_mul_of_nonneg_left
      (pairing tr hh h1 ha hk h₀ (h₁ s hs) hs.1 mem (hQ s hs) (aux s hs)) (pos s hs)
    rw [inner_sub_right,neg_sub,mul_sub] at q
    exact q.trans_eq (by unfold C; ring)
  rw [integral_sub iU iu,integral_mul_const] at maj
  have eq : inner ℝ e (V.starProjection du) = inner ℝ e du := by
    rw [real_inner_comm,project he,real_inner_comm]
  change 2 * inner ℝ e (V.starProjection du - dU) ≤ (4 * ∫ s in Ioc 0 δ, s^2 * γ s) * C
  rw [inner_sub_right,eq,eu,eU]
  linarith only [maj]

#print axioms differential

theorem rate_nonneg (k : ℕ) {h : ℝ} (hh : 0 < h) : 0 ≤ rate k h := by
  unfold rate
  split <;> positivity

theorem order (k : ℕ) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : h^(k+1) ≤ rate k h := by
  by_cases z : k = 0
  · simp only [rate,z,ite_true,zero_add,pow_one]
    exact le_sqrt_of_sq_le (by nlinarith)
  · rw [pow_succ,rate,ite_eq_right z]
    exact mul_le_of_le_one_right (by positivity) h1

/-- Uniform bound for each discrete solution under the stated test
space estimates. In particular we do not integrate γ alone. -/
theorem uniform (tr : Tests V k h K) {D : ℝ}
    (hT : 0 ≤ T) (hh : 0 < h) (h1 : h ≤ 1) (ha : 0 ≤ A) (hk : 0 ≤ K)
    (hg : IntegrableOn (fun s => s^2*γ s) (Ioc 0 δ)) (pos : ∀ s ∈ Ioc 0 δ, 0 ≤ γ s)
    (moment : (∫ s in Ioc 0 δ, s^2*γ s) ≤ D)
    (u du : ℝ → Space L) (U dU : ℝ → V) (q : ℝ → ℝ → V)
    (smooth : ∀ t ∈ Icc 0 T, Resolved V k h A (u t))
    (trans : ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioc 0 δ, Resolved V k h (A*s) (jump s (u t)))
    (uc : ContinuousOn u (Icc 0 T)) (Uc : ContinuousOn U (Icc 0 T))
    (ud : ∀ t ∈ Ioo 0 T, HasDerivAt u (du t) t)
    (Ud : ∀ t ∈ Ioo 0 T, HasDerivAt U (dU t) t)
    (initial : (U 0).val = V.starProjection (u 0))
    (state : ∀ t ∈ Ioo 0 T, Form V γ δ (du t) (fun s => jump s (u t)))
    (scheme : ∀ t ∈ Ioo 0 T, ∀ v : V, Pairing V γ δ (dU t) (q t) v)
    (flux : ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioc 0 δ, ∀ w : V,
      forward s (U t).val w.val = inner ℝ (q t s) w) :
    ‖u T - (U T).val‖ ≤
      (volumeFactor L * A + Real.sqrt (exp ((4*D)*T)) * (A*K)) * rate k h := by
  let G := 4 * ∫ s in Ioc 0 δ, s^2 * γ s
  let R := A*K*rate k h
  have hr : 0 ≤ R := mul_nonneg (mul_nonneg ha hk) (rate_nonneg k hh)
  let e := fun t => V.starProjection (u t) - (U t).val
  have ec : ContinuousOn e (Icc 0 T) :=
    (V.starProjection.continuous.comp_continuousOn uc).sub
      (V.subtypeL.continuous.comp_continuousOn Uc)
  have init : e 0 = 0 := sub_eq_zero.mpr initial.symm
  have b : ‖e T‖^2 + R^2 ≤ (‖e 0‖^2 + R^2) * exp (G*T) := by
    refine Evolution.integratingFactor hT (fun t => ‖e t‖^2 + R^2) (fun t => G*t)
      ((ec.norm.pow 2).add continuousOn_const) (continuousOn_const.mul continuousOn_id)
      (mul_zero _) ?_
    intro t ht
    have ed : HasDerivAt e (V.starProjection (du t) - (dU t).val) t :=
      (V.starProjection.hasFDerivAt.comp_hasDerivAt t (ud t ht)).fun_sub
        (V.subtypeL.hasFDerivAt.comp_hasDerivAt t (Ud t ht))
    refine ⟨_,G,ed.norm_sq.add_const _,?_,?_⟩
    · simpa only [mul_one] using (hasDerivAt_id' t).const_mul G
    · exact differential tr hh h1 ha hk hg pos (smooth t (Ioo_subset_Icc_self ht))
        (trans t ht) (state t ht) (scaled _ _ (scheme t ht)) (U t).property
        (fun s _ => V.smul_mem s (q t s).property) (scaledAux _ _ (flux t ht))
  rw [init,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at b
  have fin : ‖e T‖ ≤ Real.sqrt (exp (4*D*T)) * R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm (exp _)]
    have m : G*T ≤ 4*D*T := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left moment (by norm_num)) hT
    exact (le_add_of_nonneg_right (sq_nonneg R)).trans
      (b.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr m) (sq_nonneg R)))
  have vl := volumeFactor_nonneg L
  have s : ‖u T - V.starProjection (u T)‖ ≤ volumeFactor L * (A*h^(k+1)) := by
    apply Lp.norm_le_of_ae_bound (by positivity)
    filter_upwards [(smooth T (right_mem_Icc.mpr hT)).1] with z hz
    rw [Real.norm_eq_abs]
    exact hz
  rw [add_mul,mul_assoc (volumeFactor L),mul_assoc (Real.sqrt _)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V.starProjection (u T)) _).trans ?_
  exact add_le_add (s.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (order k hh h1) ha) vl)) fin

#print axioms uniform

/-- One instance of the spatial semidiscretization. The uniform
parameters do not include the horizon, the mesh width, or γ. -/
structure Run (L : ℝ) [Fact (0 < L)] (k : ℕ) (A K D T : ℝ) where
  V : Submodule ℝ (Space L)
  [proj : V.HasOrthogonalProjection]
  δ : ℝ
  h : ℝ
  γ : ℝ → ℝ
  u : ℝ → Space L
  du : ℝ → Space L
  U : ℝ → V
  dU : ℝ → V
  q : ℝ → ℝ → V
  width : 0 < h
  small : h ≤ 1
  tests : Tests V k h K
  finite : IntegrableOn (fun s => s^2*γ s) (Ioc 0 δ)
  pos : ∀ s ∈ Ioc 0 δ, 0 ≤ γ s
  moment : (∫ s in Ioc 0 δ, s^2*γ s) ≤ D
  smooth : ∀ t ∈ Icc 0 T, Resolved V k h A (u t)
  trans : ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioc 0 δ, Resolved V k h (A*s) (jump s (u t))
  uc : ContinuousOn u (Icc 0 T)
  Uc : ContinuousOn U (Icc 0 T)
  ud : ∀ t ∈ Ioo 0 T, HasDerivAt u (du t) t
  Ud : ∀ t ∈ Ioo 0 T, HasDerivAt U (dU t) t
  initial : (U 0).val = V.starProjection (u 0)
  state : ∀ t ∈ Ioo 0 T, Form V γ δ (du t) (fun s => jump s (u t))
  scheme : ∀ t ∈ Ioo 0 T, ∀ v : V, Pairing V γ δ (dU t) (q t) v
  flux : ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioc 0 δ, ∀ w : V,
      forward s (U t).val w.val = inner ℝ (q t s) w

open Filter

-- claim: S14-result-3@2
/-- Theorem 4.2 under explicit test-space and approximation conditions.
The estimate and the implication from convergence of the continuous
model are uniform along every path. The estimate itself does not require
a continuum limit to exist. -/
theorem compatible {D : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ A) (hk : 0 ≤ K)
    {ι : Type*} (l : Filter ι) (r : ι → Run L k A K D T) :
    (∀ i, ‖(r i).u T - ((r i).U T).val‖ ≤
      (volumeFactor L * A + Real.sqrt (exp ((4*D)*T)) * (A*K)) * rate k (r i).h) ∧
    (Tendsto (fun i => (r i).h) l (𝓝 0) → ∀ u₀ : Space L,
      Tendsto (fun i => (r i).u T) l (𝓝 u₀) →
      Tendsto (fun i => ((r i).U T).val) l (𝓝 u₀)) := by
  let C := volumeFactor L * A + Real.sqrt (exp ((4*D)*T)) * (A*K)
  have est (i) : ‖(r i).u T - ((r i).U T).val‖ ≤ C * rate k (r i).h := by
    let a := r i
    let _ := a.proj
    exact uniform a.tests hT a.width a.small ha hk a.finite a.pos a.moment
      a.u a.du a.U a.dU a.q a.smooth a.trans a.uc a.Uc a.ud a.Ud a.initial a.state a.scheme a.flux
  refine ⟨est,?_⟩
  intro hh u₀ hu
  have hr : Tendsto (fun i => rate k (r i).h) l (𝓝 0) := by
    by_cases z : k = 0
    · simpa [rate,z,Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp hh
    · simpa [rate,z,zero_pow z] using hh.pow k
  have upper : Tendsto (fun i => C * rate k (r i).h + ‖(r i).u T - u₀‖) l (𝓝 0) := by
    simpa using (hr.const_mul C).add (tendsto_iff_norm_sub_tendsto_zero.mp hu)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun i => ?_)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((r i).u T) _).trans (add_le_add ?_ le_rfl)
  rw [norm_sub_rev]
  exact est i

#print axioms compatible

end NonLocalLib.Application.S14Uniform
