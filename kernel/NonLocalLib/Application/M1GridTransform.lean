module

public import NonLocalLib.Application.M1
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-!
# M1 · Two-dimensional discrete Fourier transform on a periodic grid

Du, Ju, Li and Qiao (2018), §3, equations (3.1)–(3.3), PDF pp. 6–8.
The two coordinates use the offset grid. For data on the centered
rectangle a constant translation gives a common phase factor at each
frequency, which cancels in every multiplier.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M1.Periodic
open NonLocalLib.Kernel.DoubleWell
open scoped FourierTransform ComplexConjugate

abbrev Site (M N : ℕ) := ZMod M × ZMod N
abbrev Field (M N : ℕ) := Site M N → ℝ
abbrev Modes (M N : ℕ) := Site M N → ℂ

variable {M N : ℕ} [NeZero M] [NeZero N]

def phase (k i : Site M N) : ℂ :=
  ZMod.stdAddChar (-(i.1*k.1)) * ZMod.stdAddChar (-(i.2*k.2))

lemma phase_zero (i : Site M N) : phase 0 i = 1 := by simp [phase]

lemma phase_add (k i j : Site M N) : phase k (i+j) = phase k i * phase k j := by
  simp only [phase, Prod.fst_add, Prod.snd_add, add_mul, neg_add, AddChar.map_add_eq_mul]
  ring

lemma phase_neg (k i : Site M N) : phase (-k) i = conj (phase k i) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, map_mul,
    ← AddChar.map_neg_eq_conj]

lemma phase_neg_site (k i : Site M N) : phase k (-i) = phase (-k) i := by
  simp [phase]

lemma phase_norm (k i : Site M N) : ‖phase k i‖ = 1 := by
  rw [phase, norm_mul, AddChar.norm_apply, AddChar.norm_apply, one_mul]

def analyze (u : Modes M N) (k : Site M N) : ℂ :=
  ZMod.dft (fun i => ZMod.dft (fun j => u (i,j)) k.2) k.1

def synthesize (f : Modes M N) (i : Site M N) : ℂ :=
  ZMod.dft.symm (fun l => ZMod.dft.symm (fun k => f (k,l)) i.1) i.2

lemma analyze_synthesize (f : Modes M N) : analyze (synthesize f) = f := by
  funext k
  simp [analyze,synthesize]

lemma synthesize_analyze (u : Modes M N) : synthesize (analyze u) = u := by
  funext i
  simp [analyze,synthesize]

def normFactor (M N : ℕ) : ℝ := ((M:ℝ)*N)⁻¹

lemma analyze_sum (u : Modes M N) (k : Site M N) :
    analyze u k = ∑ i, phase k i * u i := by
  simp only [analyze,ZMod.dft_apply,smul_eq_mul,Fintype.sum_prod_type,Finset.mul_sum,
    phase,mul_assoc]

lemma synthesize_sum (f : Modes M N) (i : Site M N) :
    synthesize f i = (normFactor M N:ℂ) * ∑ k, conj (phase k i) * f k := by
  rw [synthesize,Fintype.sum_prod_type, Finset.sum_comm]
  simp only [ZMod.invDFT_apply,smul_eq_mul,phase,map_mul,← AddChar.map_neg_eq_conj,
    neg_neg,normFactor,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm k i.1, mul_comm l i.2]
  ring

def F (x : Field M N) := analyze (fun i => (x i:ℂ))

lemma F_sum (x : Field M N) (k : Site M N) :
    F x k = ∑ i, phase k i * (x i:ℂ) := analyze_sum _ _

theorem F_injective : Function.Injective (F (M := M) (N := N)) := by
  intro x y h
  unfold F at h
  have he := congrArg synthesize h
  rw [synthesize_analyze,synthesize_analyze] at he
  funext i
  exact Complex.ofReal_injective (congrFun he i)

lemma F_zero (x : Field M N) : F x 0 = ((∑ i, x i:ℝ):ℂ) := by
  simp [F_sum,phase_zero]

lemma F_neg (x : Field M N) (k : Site M N) : F x (-k) = conj (F x k) := by
  simp [F_sum,phase_neg]

lemma F_even {x : Field M N} (h : Function.Even x) (k : Site M N) :
    F x (-k) = F x k := by
  rw [F_sum,F_sum, ← Equiv.sum_comp (Equiv.neg (Site M N))
    (fun i => phase k i * (x i:ℂ))]
  simp only [Equiv.neg_apply,phase_neg_site]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]

lemma F_add (x y : Field M N) (k : Site M N) : F (x+y) k = F x k + F y k := by
  simp [F_sum,mul_add,Finset.sum_add_distrib]

lemma F_sub (x y : Field M N) (k : Site M N) : F (x-y) k = F x k - F y k := by
  simp [F_sum,mul_sub,Finset.sum_sub_distrib]

lemma F_smul (c : ℝ) (x : Field M N) (k : Site M N) :
    F (c • x) k = (c:ℂ) * F x k := by
  simp only [F_sum,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma synthesize_real (f : Modes M N) (hf : ∀ k, f (-k) = conj (f k))
    (i : Site M N) : ((synthesize f i).re : ℂ) = synthesize f i := by
  have h : conj (synthesize f i) = synthesize f i := by
    rw [synthesize_sum,map_mul,Complex.conj_ofReal,map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.neg (Site M N)) (fun k => conj (phase k i) * f k)]
    simp only [Equiv.neg_apply,phase_neg,hf,map_mul]
  exact Complex.conj_eq_iff_re.mp h

#print axioms F_injective
#print axioms synthesize_real

end NonLocalLib.Application.M1.Periodic
