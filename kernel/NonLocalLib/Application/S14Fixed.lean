module

public import NonLocalLib.Application.S14Periodic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S14 · Fixed horizon error with an integrable kernel

Use the scaled forward difference rather than dividing twice by the
offset. The only spatial approximation needed is for translates of
the exact state, including the state itself. No approximation to the
flux and no estimate for a numerical error is a hypothesis.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S14Fixed
open NonLocalLib.Kernel S14Periodic Set MeasureTheory Real

variable {L : ℝ} [Fact (0 < L)]
variable {V : Submodule ℝ (Space L)} [V.HasOrthogonalProjection]

def jump (s : ℝ) (u : Space L) : Space L := shift s u - u

theorem jumpBound (s : ℝ) (u : Space L) : ‖jump s u‖ ≤ 2*‖u‖ := by
  unfold jump
  exact (norm_sub_le _ _).trans_eq (by rw [LinearIsometry.norm_map, two_mul])

theorem project {x v : Space L} (hv : v ∈ V) :
    inner ℝ (V.starProjection x) v = inner ℝ x v := by
  have z := Submodule.starProjection_inner_eq_zero x v hv
  rwa [inner_sub_left,sub_eq_zero,eq_comm] at z

theorem nearest {x v : Space L} (hv : v ∈ V) :
    ‖x - V.starProjection x‖ ≤ ‖x - v‖ := by
  rw [Submodule.starProjection_minimal]
  refine ciInf_le (f := fun y : V => ‖x - y.val‖) ?_ (⟨v,hv⟩ : V)
  exact ⟨0, by rintro _ ⟨y,rfl⟩; exact norm_nonneg _⟩

theorem dual (v w : Space L) :
    inner ℝ v w ≤ ‖v‖^2/4 + ‖w‖^2 := by
  have t := norm_sub_sq_real v ((2:ℝ) • w)
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs, mul_pow, sq_abs] at t
  linarith only [t, sq_nonneg ‖v - (2:ℝ) • w‖]

theorem cross (v w : Space L) :
    -inner ℝ v w ≤ ‖v‖^2/4 + ‖w‖^2 := by
  simpa only [inner_neg_right,norm_neg] using dual v (-w)

/-- The projection residual of a translation difference is controlled
by the two ordinary best-approximation errors. -/
theorem jumpProj {u : Space L} {s R : ℝ}
    (h₀ : ‖u - V.starProjection u‖ ≤ R)
    (h₁ : ‖shift s u - V.starProjection (shift s u)‖ ≤ R) :
    ‖jump s u - V.starProjection (jump s u)‖ ≤ 2*R := by
  unfold jump
  rw [map_sub,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₀)

/-- A pointwise inequality before integration. It uses (3.10) tested
against the projected flux error, not an assumed energy identity. -/
theorem pointwise {u U Q : Space L} {s R : ℝ}
    (h₀ : ‖u - V.starProjection u‖ ≤ R)
    (h₁ : ‖shift s u - V.starProjection (shift s u)‖ ≤ R) (hQ : Q ∈ V)
    (aux : ∀ w ∈ V, inner ℝ (jump s U) w = inner ℝ Q w) :
    -inner ℝ (jump s (V.starProjection u - U)) (jump s u - Q) ≤
      ‖V.starProjection u - U‖^2 + 5*R^2 := by
  let e := V.starProjection u - U
  let Z := V.starProjection (jump s u) - Q
  let E := u - V.starProjection u
  let G := jump s u - V.starProjection (jump s u)
  have hz : Z ∈ V := V.sub_mem (V.starProjection_apply_mem _) hQ
  have key : inner ℝ (jump s e) Z = ‖Z‖^2 - inner ℝ (jump s E) Z := by
    have d : jump s e + jump s E = jump s u - jump s U := by
      simp only [jump,e,E,map_sub]
      abel
    rw [eq_sub_iff_add_eq, ← inner_add_left,d,inner_sub_left,aux Z hz,
      ← project (x := jump s u) hz, ← inner_sub_left]
    exact real_inner_self_eq_norm_sq Z
  have qa : ‖jump s E‖ ≤ 2*R := (jumpBound s E).trans (mul_le_mul_of_nonneg_left h₀ (by norm_num))
  have qb : ‖G‖ ≤ 2*R := jumpProj h₀ h₁
  have qc := jumpBound s e
  rw [show jump s u - Q = Z + G by dsimp [Z,G]; abel,inner_add_right,key]
  change -(‖Z‖^2 - inner ℝ (jump s E) Z + inner ℝ (jump s e) G) ≤ ‖e‖^2 + 5*R^2
  have a := pow_le_pow_left₀ (norm_nonneg _) qa 2
  have b := pow_le_pow_left₀ (norm_nonneg _) qb 2
  have c := pow_le_pow_left₀ (norm_nonneg _) qc 2
  linarith only [a,b,c,dual (jump s E) Z,cross (jump s e) G]

#print axioms pointwise

/-- A cell is addressed by its index and its distance from the left
endpoint. Only an upper bound for its length is used. -/
structure Mesh (V : Submodule ℝ (Space L)) (h : ℝ) (k : ℕ) (J : Type*) where
  cell : AddCircle L → J
  localX : AddCircle L → ℝ
  width : ∀ᵐ z ∂volume, localX z ∈ Icc 0 h
  polys : ∀ c : J → ℕ → ℝ, ∃ v ∈ V, ∀ᵐ z ∂volume,
    v z = ∑ j ∈ Finset.range (k+1), c (cell z) j * (localX z)^j

variable {J : Type*} {k : ℕ} {h M : ℝ}

def Regular (mesh : Mesh V h k J) (M : ℝ) (u : Space L) : Prop :=
  ∃ F : J → ℝ → ℝ, (∀ᵐ z ∂volume, u z = F (mesh.cell z) (mesh.localX z)) ∧
    ∀ j, ContDiffOn ℝ (↑k + 1) (F j) (Icc 0 h) ∧
      ∀ t ∈ Icc (0:ℝ) h, ‖iteratedDerivWithin (k+1) (F j) (Icc 0 h) t‖ ≤ M

def volumeFactor (L : ℝ) [Fact (0 < L)] : ℝ :=
  (measureUnivNNReal (volume : Measure (AddCircle L)) : ℝ) ^ (2:ENNReal).toReal⁻¹

theorem volumeFactor_nonneg (L : ℝ) [Fact (0 < L)] : 0 ≤ volumeFactor L := by
  unfold volumeFactor
  positivity

/-- Ordinary cell polynomials approximate the periodic function in
L². No estimate for a projection, shift or flux is used as an input. -/
theorem approx {mesh : Mesh V h k J} {u : Space L} (hh : 0 < h) (hm : 0 ≤ M)
    (hu : Regular mesh M u) :
    ‖u - V.starProjection u‖ ≤ (volumeFactor L * M / k.factorial) * h^(k+1) := by
  obtain ⟨F,hF,bd⟩ := hu
  obtain ⟨v,hv,hv'⟩ := mesh.polys (fun i j =>
    (j.factorial : ℝ)⁻¹ * iteratedDerivWithin j (F i) (Icc 0 h) 0)
  refine (nearest hv).trans ?_
  have err : ∀ᵐ z ∂volume, ‖(u-v : Space L) z‖ ≤ M*h^(k+1)/k.factorial := by
    filter_upwards [Lp.coeFn_sub u v,hF,hv',mesh.width] with z subeq ueq veq hz
    rw [subeq, Pi.sub_apply, ueq, veq]
    have p := taylor_mean_remainder_bound (n := k) (bd (mesh.cell z)).1 hz (bd (mesh.cell z)).2
    rw [taylor_within_apply, sub_zero] at p
    have q : ∀ j : ℕ,
        ((j.factorial : ℝ)⁻¹ * (mesh.localX z)^j) •
          iteratedDerivWithin j (F (mesh.cell z)) (Icc 0 h) 0 =
        ((j.factorial : ℝ)⁻¹ * iteratedDerivWithin j (F (mesh.cell z)) (Icc 0 h) 0) *
          (mesh.localX z)^j := by
      intro j
      rw [smul_eq_mul]
      ring
    simp only [q] at p
    exact p.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 _) hm) (by positivity))
  refine (Lp.norm_le_of_ae_bound (by positivity) err).trans_eq ?_
  unfold volumeFactor
  ring

#print axioms approx

variable {δ T : ℝ} {γ : ℝ → ℝ}

def Form (V : Submodule ℝ (Space L)) (γ : ℝ → ℝ) (δ : ℝ) (du : Space L)
    (q : ℝ → Space L) : Prop :=
  ∀ v ∈ V, IntegrableOn (fun s => γ s * inner ℝ (jump s v) (q s)) (Ioc 0 δ) ∧
    inner ℝ v du = -2 * ∫ s in Ioc 0 δ, γ s * inner ℝ (jump s v) (q s)

omit [V.HasOrthogonalProjection] in
/-- Passing between the original DG equations and the scaled flux
notation needs no additional symmetry of a quadrature matrix. -/
theorem scaled (du : V) (q : ℝ → V) (pair : ∀ v, Pairing V γ δ du q v) :
    Form V γ δ du.val (fun s => s • (q s).val) := by
  intro v hv
  obtain ⟨i,eq⟩ := pair ⟨v,hv⟩
  have key : EqOn (fun s => γ s * inner ℝ (jump s v) (s • (q s).val))
      (fun s => -(s^2 * γ s * backward s (q s).val v)) (Ioc 0 δ) := by
    intro s hs
    have hn : s ≠ 0 := hs.1.ne'
    dsimp only
    rw [summation_by_parts,real_inner_smul_right]
    unfold jump forward
    field_simp
  refine ⟨i.neg.congr_fun key.symm measurableSet_Ioc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc key,integral_neg,mul_neg,neg_mul,neg_neg]
  exact eq

omit [V.HasOrthogonalProjection] in
theorem scaledAux (u : V) (q : ℝ → V)
    (aux : ∀ s ∈ Ioc 0 δ, ∀ w : V, forward s u.val w.val = inner ℝ (q s) w) :
    ∀ s ∈ Ioc 0 δ, ∀ w ∈ V, inner ℝ (jump s u.val) w = inner ℝ (s • (q s).val) w := by
  intro s hs w hw
  rw [real_inner_smul_left]
  have eq : inner ℝ (jump s u.val) w / s = inner ℝ (q s).val w := aux s hs ⟨w,hw⟩
  rw [← eq,mul_div_cancel₀ _ hs.1.ne']

/-- Test the two evolution equations against the *same* projected
error. The constant contains only the total mass on the half-horizon. -/
theorem differential {R : ℝ} {u U du dU : Space L} {Q : ℝ → Space L}
    (hg : IntegrableOn γ (Ioc 0 δ)) (pos : ∀ s ∈ Ioc 0 δ, 0 ≤ γ s)
    (h₀ : ‖u - V.starProjection u‖ ≤ R)
    (h₁ : ∀ s ∈ Ioc 0 δ, ‖shift s u - V.starProjection (shift s u)‖ ≤ R)
    (hu : Form V γ δ du (fun s => jump s u))
    (hU : Form V γ δ dU Q) (mem : U ∈ V) (hQ : ∀ s ∈ Ioc 0 δ, Q s ∈ V)
    (aux : ∀ s ∈ Ioc 0 δ, ∀ w ∈ V, inner ℝ (jump s U) w = inner ℝ (Q s) w) :
    2 * inner ℝ (V.starProjection u - U) (V.starProjection du - dU) ≤
      (4 * ∫ s in Ioc 0 δ, γ s) * (‖V.starProjection u - U‖^2 + 5*R^2) := by
  let e := V.starProjection u - U
  have he : e ∈ V := V.sub_mem (V.starProjection_apply_mem _) mem
  let C := ‖e‖^2 + 5*R^2
  obtain ⟨iu,eu⟩ := hu e he
  obtain ⟨iU,eU⟩ := hU e he
  have maj :
      (∫ s in Ioc 0 δ, γ s * inner ℝ (jump s e) (Q s) -
        γ s * inner ℝ (jump s e) (jump s u)) ≤ ∫ s in Ioc 0 δ, γ s * C := by
    apply integral_mono_ae (iU.sub iu) (hg.mul_const _)
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro s hs
    have q := mul_le_mul_of_nonneg_left
      (pointwise h₀ (h₁ s hs) (hQ s hs) (aux s hs)) (pos s hs)
    rw [inner_sub_right,neg_sub,mul_sub] at q
    exact q
  rw [integral_sub iU iu,integral_mul_const] at maj
  have eq : inner ℝ e (V.starProjection du) = inner ℝ e du := by
    rw [real_inner_comm,project he,real_inner_comm]
  change 2 * inner ℝ e (V.starProjection du - dU) ≤ (4 * ∫ s in Ioc 0 δ, γ s) * C
  rw [inner_sub_right,eq,eu,eU]
  linarith only [maj]

#print axioms differential

-- claim: S14-result-2@1
/-- Theorem 4.1 (fixed horizon). Take any terminal time in the smooth
solution interval. The finite constant depends on the kernel through
its mass. The space is allowed to contain further functions besides
the discontinuous polynomials. -/
theorem fixed (mesh : Mesh V h k J)
    (hT : 0 ≤ T) (hh : 0 < h) (hm : 0 ≤ M)
    (hg : IntegrableOn γ (Ioc 0 δ)) (pos : ∀ s ∈ Ioc 0 δ, 0 ≤ γ s)
    (u du : ℝ → Space L) (U dU : ℝ → V) (q : ℝ → ℝ → V)
    (smooth : ∀ t ∈ Icc 0 T, Regular mesh M (u t))
    (trans : ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioc 0 δ, Regular mesh M (shift s (u t)))
    (uc : ContinuousOn u (Icc 0 T)) (Uc : ContinuousOn U (Icc 0 T))
    (ud : ∀ t ∈ Ioo 0 T, HasDerivAt u (du t) t)
    (Ud : ∀ t ∈ Ioo 0 T, HasDerivAt U (dU t) t)
    (initial : (U 0).val = V.starProjection (u 0))
    (state : ∀ t ∈ Ioo 0 T, Form V γ δ (du t) (fun s => jump s (u t)))
    (scheme : ∀ t ∈ Ioo 0 T, ∀ v : V, Pairing V γ δ (dU t) (q t) v)
    (flux : ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioc 0 δ, ∀ w : V,
      forward s (U t).val w.val = inner ℝ (q t s) w) :
    ‖u T - (U T).val‖ ≤
      ((1 + Real.sqrt (5 * exp ((4 * ∫ s in Ioc 0 δ, γ s) * T))) *
        (volumeFactor L * M / k.factorial)) * h^(k+1) := by
  let G := 4 * ∫ s in Ioc 0 δ, γ s
  let R := (volumeFactor L * M / k.factorial) * h^(k+1)
  have hr : 0 ≤ R := by
    have := volumeFactor_nonneg L
    unfold R
    positivity
  let e := fun t => V.starProjection (u t) - (U t).val
  have ec : ContinuousOn e (Icc 0 T) :=
    (V.starProjection.continuous.comp_continuousOn uc).sub
      (V.subtypeL.continuous.comp_continuousOn Uc)
  have init : e 0 = 0 := sub_eq_zero.mpr initial.symm
  have b : ‖e T‖^2 + 5*R^2 ≤ (‖e 0‖^2 + 5*R^2) * exp (G*T) := by
    refine Evolution.integratingFactor hT (fun t => ‖e t‖^2 + 5*R^2) (fun t => G*t)
      ((ec.norm.pow 2).add continuousOn_const) (continuousOn_const.mul continuousOn_id)
      (mul_zero _) ?_
    intro t ht
    have ed : HasDerivAt e (V.starProjection (du t) - (dU t).val) t :=
      (V.starProjection.hasFDerivAt.comp_hasDerivAt t (ud t ht)).fun_sub
        (V.subtypeL.hasFDerivAt.comp_hasDerivAt t (Ud t ht))
    refine ⟨_,G,ed.norm_sq.add_const _,?_,?_⟩
    · simpa only [mul_one] using (hasDerivAt_id' t).const_mul G
    · exact differential hg pos (approx hh hm (smooth t (Ioo_subset_Icc_self ht)))
        (fun s hs => approx hh hm (trans t ht s hs)) (state t ht)
        (scaled _ _ (scheme t ht)) (U t).property (fun s _ => V.smul_mem s (q t s).property)
        (scaledAux _ _ (flux t ht))
  rw [init, norm_zero] at b
  have fin : ‖e T‖ ≤ Real.sqrt (5 * exp (G*T)) * R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [b,sq_nonneg R]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V.starProjection (u T)) _).trans ?_
  exact (add_le_add (approx hh hm (smooth T (right_mem_Icc.mpr hT))) fin).trans_eq
    (by dsimp [R,G]; ring)

#print axioms fixed

end NonLocalLib.Application.S14Fixed
