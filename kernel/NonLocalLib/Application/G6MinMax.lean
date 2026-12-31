module

public import NonLocalLib.Application.G6WeakMinimum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Successive orthogonal minimization and the min-max levels
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Neumann
open Filter Topology Set Module NormedSpace
open NonLocalLib.Kernel.VariationalSpectrum
open scoped RealInnerProductSpace ENNReal Classical

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] {Y Z : Type*}
    {G : Form H Z} {F : ℕ → Form H Y} {k : ℕ} {a b : ℝ}

variable {W : Submodule ℝ (H × K)} {A : Submodule ℝ H} {x y : H} {v w : K}

/-- An invariant initial space and its two variational bounds. -/
structure Initial (W : Submodule ℝ (H × K)) (A : Submodule ℝ H) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  upper : ∀ x ∈ A, ∃ v, (x,v) ∈ W ∧ ‖v‖^2 ≤ a * ‖x‖^2 ∧
    ∀ y ∈ Aᗮ, ∀ w, (y,w) ∈ W → ⟪v,w⟫ = 0
  lower : ∀ y ∈ Aᗮ, ∀ w, (y,w) ∈ W → a * ‖y‖^2 ≤ ‖w‖^2

theorem initial_zero (W : Submodule ℝ (H × K)) : Initial W ⊥ 0 := by
  refine ⟨le_rfl,?_,fun _ _ _ _ => by simp⟩
  intro x hx
  rw [Submodule.mem_bot] at hx
  subst x
  refine ⟨0,W.zero_mem,by simp,?_⟩
  simp

theorem Initial.next [FiniteDimensional ℝ A] (P : Initial W A a) (T : Tight W)
    (hw : Wide W) :
    ∃ x v, ‖x‖ = 1 ∧ x ∈ Aᗮ ∧ Equation W (‖v‖^2) x v ∧
      a ≤ ‖v‖^2 ∧ Initial W A (‖v‖^2) := by
  obtain ⟨z,e,hz,ha,hn,hmin⟩ := minimum T hw (A:=A)
    (fun y hy => (P.upper y hy).imp fun _ h => h.1)
  have he : a ≤ ‖e‖^2 := by simpa only [hn,one_pow,mul_one] using P.lower z ha e hz
  refine ⟨z,e,hn,ha,⟨hz,?_⟩,he,⟨sq_nonneg _,?_,fun y hy w hw => hmin y w hw hy⟩⟩
  · intro y w h
    let p := A.starProjection y
    have hp : p ∈ A := (A.orthogonalProjectionOnto y).property
    obtain ⟨v',hv',_,hv⟩ := P.upper p hp
    have hq : y-p ∈ Aᗮ := Submodule.sub_starProjection_mem_orthogonal y
    have H : ⟪e,w-v'⟫ = ‖e‖^2 * ⟪z,y-p⟫ := mixed
      (by rw [hn,one_pow,mul_one]) fun t =>
        hmin _ _ (paired_add (paired_sub h hv') (paired_smul hz t))
          (Aᗮ.add_mem hq (Aᗮ.smul_mem t ha))
    rw [inner_sub_right,real_inner_comm v' e,hv _ ha _ hz,sub_zero,inner_sub_right,
      real_inner_comm p z,ha _ hp,sub_zero] at H
    exact H
  · intro y hy
    obtain ⟨v,hv,hb,hc⟩ := P.upper y hy
    exact ⟨v,hv,hb.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _)),hc⟩

theorem Initial.grow (P : Initial W A a) (hx : x ∈ Aᗮ) (e : Equation W a x v) :
    Initial W (A ⊔ ℝ ∙ x) a := by
  let B := A ⊔ ℝ ∙ x
  have hA : A ≤ B := le_sup_left
  have hB (y : H) (hy : y ∈ Bᗮ) : y ∈ Aᗮ := fun z hz => hy z (hA hz)
  refine ⟨P.nonneg,?_,fun y hy => P.lower y (hB y hy)⟩
  intro y hy
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hq
  obtain ⟨u,hu,hu',ho⟩ := P.upper p hp
  refine ⟨u + t • v,paired_add hu (paired_smul e.1 t),?_,?_⟩
  · rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_right,real_inner_smul_right,
      ho _ hx _ e.1,hx _ hp,norm_smul,norm_smul,mul_pow,mul_pow,e.pair]
    linarith
  intro z hz w h
  have hj : x ∈ B := (show ℝ ∙ x ≤ B from le_sup_right) (Submodule.mem_span_singleton_self x)
  rw [inner_add_left,ho _ (hB z hz) _ h,real_inner_smul_left,e.2 z w h,hz x hj]
  ring

theorem rank_grow [FiniteDimensional ℝ A] (hx : x ∈ Aᗮ) (hn : ‖x‖ = 1) :
    finrank ℝ (A ⊔ ℝ ∙ x : Submodule ℝ H) = finrank ℝ A + 1 := by
  have h : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hn];norm_num)
  have hle : ℝ ∙ x ≤ Aᗮ := Submodule.span_le.mpr (singleton_subset_iff.mpr hx)
  have hi : A ⊓ ℝ ∙ x = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left A hle).trans_eq A.inf_orthogonal_eq_bot)
  have hq := Submodule.finrank_sup_add_finrank_inf_eq A (ℝ ∙ x)
  rw [hi,finrank_bot,add_zero,finrank_span_singleton h] at hq
  exact hq

#print axioms initial_zero
#print axioms Initial.next
#print axioms Initial.grow
#print axioms rank_grow

end NonLocalLib.Application.G6.Neumann

namespace NonLocalLib.Application.G6.Neumann
open Filter Topology Set Module NormedSpace
open NonLocalLib.Kernel.VariationalSpectrum
open scoped RealInnerProductSpace ENNReal Classical

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] {Y Z : Type*}
    {G : Form H Z} {F : ℕ → Form H Y} {k : ℕ} {a b : ℝ}

variable {W : Submodule ℝ (H × K)} {A : Submodule ℝ H} {x y : H} {v w : K}

structure Stage (W : Submodule ℝ (H × K)) where
  sub : Submodule ℝ H
  val : ℝ
  finite : FiniteDimensional ℝ sub
  good : Initial W sub val

theorem Stage.advance (S : Stage W) (T : Tight W) (hw : Wide W) :
    ∃ (N : Stage W) (x : H) (v : K), ‖x‖ = 1 ∧ x ∈ S.subᗮ ∧ Equation W N.val x v ∧
      S.val ≤ N.val ∧ Initial W S.sub N.val ∧ N.sub = S.sub ⊔ ℝ ∙ x := by
  let _ := S.finite
  obtain ⟨x,v,hn,hx,he,hg,hi⟩ := S.good.next T hw
  exact ⟨⟨_,_,inferInstance,hi.grow hx he⟩,x,v,hn,hx,he,hg,hi,rfl⟩

/-- Eigenvalue indices start at zero and include multiplicities.
A k is the span of the first k functions. -/
structure Tower (W : Submodule ℝ (H × K)) where
  A : ℕ → Submodule ℝ H
  r : ℕ → ℝ
  x : ℕ → H
  v : ℕ → K
  finite : ∀ k, FiniteDimensional ℝ (A k)
  zero : A 0 = ⊥
  step : ∀ k, A (k+1) = A k ⊔ ℝ ∙ x k
  unit : ∀ k, ‖x k‖ = 1
  perp : ∀ k, x k ∈ (A k)ᗮ
  law : ∀ k, Equation W (r k) (x k) (v k)
  small : ∀ k, Initial W (A k) (r k)
  large : ∀ k, Initial W (A (k+1)) (r k)
  ordered : Monotone r

theorem construct (T : Tight W) (hw : Wide W) : Nonempty (Tower W) := by
  choose N x v hn hx he hv hi hs using fun S : Stage W => S.advance T hw
  let f : ℕ → Stage W := Nat.rec ⟨⊥,0,inferInstance,initial_zero W⟩ (fun _ S => N S)
  exact ⟨⟨fun k => (f k).sub,fun k => (N (f k)).val,fun k => x (f k),fun k => v (f k),
    fun k => (f k).finite,rfl,fun k => hs (f k),fun k => hn (f k),fun k => hx (f k),
    fun k => he (f k),fun k => hi (f k),fun k => (N (f k)).good,
    monotone_nat_of_le_succ (fun k => hv (N (f k)))⟩⟩

theorem Tower.rank (C : Tower W) (k : ℕ) : finrank ℝ (C.A k) = k := by
  induction k with
  | zero => rw [C.zero,finrank_bot]
  | succ k ih =>
    let _ := C.finite k
    rw [C.step,rank_grow (C.perp k) (C.unit k),ih]

theorem Tower.nested (C : Tower W) : Monotone C.A :=
  monotone_nat_of_le_succ fun k => by rw [C.step];exact le_sup_left

theorem Tower.contains (C : Tower W) {i j : ℕ} (hi : i < j) : C.x i ∈ C.A j := by
  apply C.nested (show i+1 ≤ j from hi)
  rw [C.step]
  exact (show ℝ ∙ C.x i ≤ _ from le_sup_right) (Submodule.mem_span_singleton_self _)

theorem Tower.orthonormal (C : Tower W) : Orthonormal ℝ C.x := by
  refine ⟨C.unit,?_⟩
  intro i j he
  rcases lt_or_gt_of_ne he with h|h
  · exact C.perp j _ (C.contains h)
  rw [real_inner_comm]
  exact C.perp i _ (C.contains h)

theorem Initial.below [FiniteDimensional ℝ A] (P : Initial W A a) (R : Realization G W)
    (z : Z) : ∃ y ∈ A, ENNReal.ofReal (a * ‖G.lift z-y‖^2) ≤ G.cost z := by
  let y := A.starProjection (G.lift z)
  have hy : y ∈ A := (A.orthogonalProjectionOnto _).property
  refine ⟨y,hy,?_⟩
  by_cases ht : G.cost z = ⊤
  · rw [ht];exact le_top
  obtain ⟨v,hv⟩ := R.finite z ht
  obtain ⟨w,hw,_,ho⟩ := P.upper y hy
  have hq : G.lift z-y ∈ Aᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hp := paired_sub hv hw
  have he := P.lower _ hq _ hp
  have hh := norm_add_sq_real w (v-w)
  rw [add_sub_cancel,ho _ hq _ hp] at hh
  rw [R.evaluate _ _ hv]
  exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg ‖w‖])

def Tower.level (C : Tower W) (R : Realization G W) (k : ℕ) : Level G k (C.r k) where
  nonneg := (C.small k).nonneg
  low := C.A k
  test := C.A (k+1)
  finLow := C.finite k
  finTest := C.finite (k+1)
  dimLow := C.rank k
  dimTest := C.rank (k+1)
  below := by
    let _ := C.finite k
    exact (C.small k).below R
  trial := by
    intro x hx
    obtain ⟨z,hz⟩ := R.onto x
    obtain ⟨v,hv,hb,_⟩ := (C.large k).upper x hx
    exact ⟨z,hz,(R.evaluate z v (by rw [hz];exact hv)).trans_le (ENNReal.ofReal_le_ofReal hb)⟩

#print axioms Stage.advance
#print axioms construct
#print axioms Tower.rank
#print axioms Tower.nested
#print axioms Tower.contains
#print axioms Tower.orthonormal
#print axioms Initial.below

end NonLocalLib.Application.G6.Neumann

namespace NonLocalLib.Application.G6.Neumann
open Filter Topology Set Module NormedSpace
open NonLocalLib.Kernel.VariationalSpectrum
open scoped RealInnerProductSpace ENNReal Classical

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] {Y Z : Type*}
    {G : Form H Z} {F : ℕ → Form H Y} {k : ℕ} {a b : ℝ}

variable {W : Submodule ℝ (H × K)} {A : Submodule ℝ H} {x y : H} {v w : K}

theorem Tower.gap (C : Tower W) (T : Tight W) (a : ℝ) : ∃ n, a < C.r n := by
  by_contra! hb
  have he : BddAbove (range C.r) := ⟨a,by rintro _ ⟨i,rfl⟩; exact hb i⟩
  have ht := tendsto_atTop_ciSup C.ordered he
  have hh (n : ℕ) : C.r n = ‖C.v n‖^2 := by
    rw [(C.law n).pair,C.unit,one_pow,mul_one]
  obtain ⟨y,_,ψ,hψ,hv,_⟩ := T C.x C.v _ (fun n => (C.law n).1) C.unit (ht.congr hh)
  have hn := unit_limit hv (Eventually.of_forall fun i => C.unit (ψ i))
  have hp := hv.inner (𝕜:=ℝ) (hv.comp (tendsto_add_atTop_nat 1))
  have hz : ⟪y,y⟫ = 0 := tendsto_nhds_unique hp (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (C.orthonormal.inner_eq_zero
      (hψ (Nat.lt_succ_self n)).ne).symm))
  rw [real_inner_self_eq_norm_sq,hn,one_pow] at hz
  exact one_ne_zero hz

theorem Tower.finite_block (C : Tower W) (T : Tight W) (a : ℝ) :
    {i | C.r i = a}.Finite := by
  obtain ⟨n,hn⟩ := C.gap T a
  refine (finite_Iio n).subset fun i hi => ?_
  exact C.ordered.reflect_lt (show C.r i < C.r n by exact lt_of_eq_of_lt hi hn)

theorem Tower.short (C : Tower W) (e : Equation W a y w) (h : a < C.r k) :
    y ∈ C.A k := by
  let A := C.A k
  let _ := C.finite k
  let p := A.starProjection y
  have hp : p ∈ A := (A.orthogonalProjectionOnto y).property
  have hq : y-p ∈ Aᗮ := Submodule.sub_starProjection_mem_orthogonal y
  obtain ⟨v,hv,_,ho⟩ := (C.small k).upper p hp
  have hw := paired_sub e.1 hv
  have hl := (C.small k).lower _ hq _ hw
  have H := e.2 (y-p) (w-v) hw
  have ht : ‖w-v‖^2 = a * ‖y-p‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,H,ho _ hq _ hw,sub_zero,
      ← real_inner_self_eq_norm_sq,inner_sub_left _ _ (y-p),hq _ hp,sub_zero]
  have he : y-p = 0 := by
    by_contra hz
    exact not_lt.mpr hl (ht.trans_lt (mul_lt_mul_of_pos_right h
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))))
  exact (sub_eq_zero.mp he).symm ▸ hp

/-- The entire block, including repetitions, not a chosen vector.
The span is defined even when the specified number is not a level. -/
def Tower.space (C : Tower W) (a : ℝ) :=
  Submodule.span ℝ (range fun i : {i // C.r i = a} => C.x i)

theorem Tower.filter_block (C : Tower W) (hy : y ∈ C.A k)
    (ho : ∀ i, i < k → C.r i ≠ a → ⟪C.x i,y⟫ = 0) :
    y ∈ C.space a := by
  induction k generalizing y with
  | zero =>
    rw [C.zero,Submodule.mem_bot] at hy
    rw [hy]
    exact (C.space a).zero_mem
  | succ k ih =>
    rw [C.step] at hy
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hq
    apply (C.space a).add_mem
    · apply ih hp
      intro i hi h
      have h0 := ho i (Nat.lt_succ_of_lt hi) h
      rwa [inner_add_right,real_inner_smul_right,C.orthonormal.inner_eq_zero hi.ne,
        mul_zero,add_zero] at h0
    by_cases h : C.r k = a
    · exact (C.space a).smul_mem c (Submodule.subset_span ⟨⟨k,h⟩,rfl⟩)
    have h0 := ho k (Nat.lt_succ_self k) h
    rw [inner_add_right,real_inner_comm p (C.x k),C.perp _ _ hp,zero_add,
      real_inner_smul_right,real_inner_self_eq_norm_sq,C.unit,one_pow,mul_one] at h0
    rw [h0,zero_smul]
    exact (C.space a).zero_mem

theorem Tower.identify (C : Tower W) (T : Tight W) (e : Equation W a y w) :
    y ∈ C.space a := by
  obtain ⟨k,hk⟩ := C.gap T a
  exact C.filter_block (C.short e hk) (fun i _ hi => (C.law i).orthogonal e hi)

theorem Tower.equation (C : Tower W) (hy : y ∈ C.space a) : ∃ w, Equation W a y w := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    refine ⟨C.v i,?_⟩
    have he := C.law i.val
    rw [i.property] at he
    exact he
  | zero => exact ⟨0,W.zero_mem,by simp⟩
  | add p q _ _ h₁ h₂ =>
    obtain ⟨u,f⟩ := h₁
    obtain ⟨v,g⟩ := h₂
    exact ⟨u+v,paired_add f.1 g.1,fun z w hw => by
      rw [inner_add_left,inner_add_left,f.2 _ _ hw,g.2 _ _ hw,mul_add]⟩
  | smul r z _ h =>
    obtain ⟨v,g⟩ := h
    exact ⟨r • v,paired_smul g.1 r,fun p w hw => by
      rw [real_inner_smul_left,real_inner_smul_left,g.2 _ _ hw,mul_left_comm]⟩

theorem Tower.multiplicity (C : Tower W) (T : Tight W) (a : ℝ) :
    FiniteDimensional ℝ (C.space a) ∧ finrank ℝ (C.space a) = Nat.card {i // C.r i = a} := by
  let _ : Fintype {i // C.r i = a} := (C.finite_block T a).fintype
  have ho := C.orthonormal.comp (fun i : {i // C.r i = a} => i.val) Subtype.val_injective
  unfold Tower.space
  exact ⟨FiniteDimensional.span_of_finite _ (finite_range _),
    (finrank_span_eq_card ho.linearIndependent).trans (Nat.card_eq_fintype_card.symm)⟩

#print axioms Tower.gap
#print axioms Tower.finite_block
#print axioms Tower.short
#print axioms Tower.filter_block
#print axioms Tower.identify
#print axioms Tower.equation
#print axioms Tower.multiplicity

end NonLocalLib.Application.G6.Neumann
