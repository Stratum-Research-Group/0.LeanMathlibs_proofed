import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.AdicCompletionRepresentative
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselClosureProperties
import Desingularization.LogResolution.ThickLocalUniformization.UniqueSolutions
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.OverconvergenceRescaling
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TruncatedSystem
open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence

theorem aeval_sub_aeval_mem_span_sub {σ A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (x x' : σ → B)
    (p : MvPolynomial σ A) : aeval x' p - aeval x p ∈ Ideal.span (Set.range fun k => x' k - x k) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]; exact add_mem hp hq
  | mul_X p k hp =>
    have e : aeval x' (p * X k) - aeval x (p * X k) =
        (aeval x' p - aeval x p) * x' k + aeval x p * (x' k - x k) := by
      simp only [map_mul, aeval_X]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))

theorem exists_aeval_eq_add_sum_mul_sub {σ A B : Type*} [Fintype σ] [CommRing A] [CommRing B] [Algebra A B] (x x' : σ → B)
    (p : MvPolynomial σ A) : ∃ D : σ → B, aeval x' p = aeval x p + ∑ k, D k * (x' k - x k) := by
  obtain ⟨D, hD⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (aeval_sub_aeval_mem_span_sub x x' p)
  exact ⟨D, by rw [← sub_eq_iff_eq_add', ← hD]; rfl⟩

theorem eq_zero_of_adjugate_mulVec_eq_zero {F n : Type*} [Field F] [Fintype n] [DecidableEq n] (A : Matrix n n F)
    (hA : A.det ≠ 0) (x : n → F) (h : A.adjugate.mulVec x = 0) : x = 0 := by
  have e := congrArg A.mulVec h
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.mulVec_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec] at e
  exact (smul_eq_zero.1 e).resolve_left hA

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

def DoubleCoeffBounded {τ σ : Type*} (θ : ℝ≥0) (q : MvPolynomial τ (MvPolynomial σ v.integer)) : Prop :=
  ∀ d d', v ((((q.coeff d).coeff d') : v.integer) : K) ≤ θ

theorem doubleCoeffBounded_mono {τ σ : Type*} {θ θ' : ℝ≥0} (h : θ ≤ θ') {q : MvPolynomial τ (MvPolynomial σ v.integer)}
    (hq : DoubleCoeffBounded v θ q) : DoubleCoeffBounded v θ' q := fun d d' => (hq d d').trans h

theorem doubleCoeffBounded_add {τ σ : Type*} {θ : ℝ≥0} {p q : MvPolynomial τ (MvPolynomial σ v.integer)}
    (hp : DoubleCoeffBounded v θ p) (hq : DoubleCoeffBounded v θ q) : DoubleCoeffBounded v θ (p + q) := fun d d' => by
  rw [MvPolynomial.coeff_add_apply, MvPolynomial.coeff_add_apply, Subring.coe_add]
  exact (v.map_add _ _).trans (max_le (hp d d') (hq d d'))

theorem doubleCoeffBounded_zero {τ σ : Type*} (θ : ℝ≥0) : DoubleCoeffBounded v θ (0 : MvPolynomial τ (MvPolynomial σ v.integer)) :=
  fun d d' => by simp

theorem doubleCoeffBounded_sum {τ σ ι : Type*} {θ : ℝ≥0} (s : Finset ι) (f : ι → MvPolynomial τ (MvPolynomial σ v.integer))
    (h : ∀ i ∈ s, DoubleCoeffBounded v θ (f i)) : DoubleCoeffBounded v θ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using doubleCoeffBounded_zero v θ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact doubleCoeffBounded_add v (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem doubleCoeffBounded_mul {τ σ : Type*} {a b : ℝ≥0} {p q : MvPolynomial τ (MvPolynomial σ v.integer)}
    (hp : DoubleCoeffBounded v a p) (hq : DoubleCoeffBounded v b q) : DoubleCoeffBounded v (a * b) (p * q) := fun d d' => by
  classical
  rw [coeff_mul, coeff_sum]
  push_cast
  refine v.map_sum_le fun x _ => ?_
  exact valuation_coeff_mul_le v _ _ a b (hp x.1) (hq x.2) d'

theorem doubleCoeffBounded_one_one {τ σ : Type*} : DoubleCoeffBounded v 1 (1 : MvPolynomial τ (MvPolynomial σ v.integer)) :=
  fun d d' => ((1 : MvPolynomial τ (MvPolynomial σ v.integer)).coeff d |>.coeff d').2

theorem doubleCoeffBounded_one_of_integer {τ σ : Type*} (q : MvPolynomial τ (MvPolynomial σ v.integer)) : DoubleCoeffBounded v 1 q :=
  fun d d' => ((q.coeff d).coeff d').2

theorem doubleCoeffBounded_pow {τ σ : Type*} {a : ℝ≥0} {p : MvPolynomial τ (MvPolynomial σ v.integer)} (hp : DoubleCoeffBounded v a p) :
    ∀ n : ℕ, DoubleCoeffBounded v (a ^ n) (p ^ n)
  | 0 => by simpa using doubleCoeffBounded_one_one v
  | n + 1 => by rw [pow_succ, pow_succ]; exact doubleCoeffBounded_mul v (doubleCoeffBounded_pow hp n) hp

theorem doubleCoeffBounded_C_C {τ σ : Type*} (r : v.integer) :
    DoubleCoeffBounded v (v (r : K)) (C (C r) : MvPolynomial τ (MvPolynomial σ v.integer)) := fun d d' => by
  classical
  rw [coeff_C]
  split_ifs
  · rw [coeff_C]; split_ifs <;> simp
  · simp

theorem doubleCoeffBounded_C {τ σ : Type*} {θ : ℝ≥0} (p : MvPolynomial σ v.integer) (hp : ∀ d, v ((p.coeff d : v.integer) : K) ≤ θ) :
    DoubleCoeffBounded v θ (C p : MvPolynomial τ (MvPolynomial σ v.integer)) := fun d d' => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hp d'
  · simp

theorem doubleCoeffBounded_X_mul {τ σ : Type*} {θ : ℝ≥0} (k : τ) {q : MvPolynomial τ (MvPolynomial σ v.integer)}
    (hq : DoubleCoeffBounded v θ q) : DoubleCoeffBounded v θ (X k * q) := by
  simpa using doubleCoeffBounded_mul v (doubleCoeffBounded_one_of_integer v (X k)) hq

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {F : Type u} [NormedField F]

theorem eval₂_map_scaleVariables {τ : Type*} {e : ℕ} (P : v.integer →+* F) (s : Fin e → F) (ν : v.integer)
    (x : τ → F) (Q : MvPolynomial τ (MvPolynomial (Fin e) v.integer)) :
    eval₂ (evalPoint P s) x (MvPolynomial.map (scaleVariables ν : MvPolynomial (Fin e) v.integer →ₐ[v.integer] _).toRingHom Q)
      = eval₂ (evalPoint P fun i => P ν * s i) x Q := by
  rw [eval₂_map]
  congr 1
  exact RingHom.ext fun p => evalPoint_scaleVariables P s ν p

theorem exists_map_inclusion_eq_of_coeff_mem (R : Subring K) (hR : R ≤ v.integer) {τ : Type*} {e : ℕ}
    (Q : MvPolynomial τ (MvPolynomial (Fin e) v.integer))
    (h : ∀ d d', (((Q.coeff d).coeff d' : v.integer) : K) ∈ R) :
    ∃ QR : MvPolynomial τ (MvPolynomial (Fin e) R),
      MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) QR = Q := by
  refine exists_map_eq_of_coeff_mem_range _ Q fun d _ => exists_map_eq_of_coeff_mem_range _ _ fun d' _ => ⟨⟨_, h d d'⟩, rfl⟩

theorem eval₂_evalPoint_map_inclusion (R : Subring K) (hR : R ≤ v.integer) {τ : Type*} {e : ℕ} (P : v.integer →+* F)
    (s : Fin e → F) (x : τ → F) (QR : MvPolynomial τ (MvPolynomial (Fin e) R)) :
    eval₂ (evalPoint (P.comp (Subring.inclusion hR)) s) x QR =
      eval₂ (evalPoint P s) x (MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) QR) := by
  rw [eval₂_map]
  congr 1
  exact RingHom.ext fun p => (evalPoint_map P s _ p).symm

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

theorem exists_pow_add_sq_mul_eq_sq_mul {τ : Type*} {e : ℕ} (p : MvPolynomial (Fin e) v.integer) (k : τ) (μ : v.integer)
    (hμ : μ ≠ 0) (hμ1 : v (μ : K) ≤ 1) (l : ℝ≥0) (hl : l ≤ 1) (M : ℕ) (hM : 1 ≤ M)
    (hp : ∀ d, v ((p.coeff d : v.integer) : K) ≤ l) (hlM : l ^ (M + 1) ≤ v (μ : K) ^ 3) :
    ∃ T : MvPolynomial τ (MvPolynomial (Fin e) v.integer),
      (C p + C (C (μ ^ 2)) * X k) ^ (M + 1) = C (C (μ ^ 2)) * T ∧ DoubleCoeffBounded v (max l (v (μ : K))) T := by
  classical
  have hpow : ∀ d, v (((p ^ (M + 1)).coeff d : v.integer) : K) ≤ v (((μ ^ 3 : v.integer)) : K) := by
    intro d
    have h := valuation_coeff_prod_le_pow v (fun _ : Unit => p) l (fun _ d => hp d) (M + 1) (fun _ => ()) d
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [SubmonoidClass.coe_pow, map_pow]
    exact h.trans hlM
  obtain ⟨q, hq⟩ := exists_eq_C_mul_of_valuation_coeff_le v (p ^ (M + 1)) (μ ^ 3) (pow_ne_zero 3 hμ) hpow
  set a : MvPolynomial τ (MvPolynomial (Fin e) v.integer) := C p with ha
  set b : MvPolynomial τ (MvPolynomial (Fin e) v.integer) := C (C (μ ^ 2)) * X k with hb
  set S := ∑ i ∈ Finset.range (M + 1), (a + b) ^ i * a ^ (M + 1 - 1 - i) with hS
  have g := geom_sum₂_mul (a + b) a (M + 1)
  rw [add_sub_cancel_left] at g
  have e1 : a ^ (M + 1) = C (C (μ ^ 2)) * C (C μ * q) := by
    rw [ha, ← map_pow, hq, show μ ^ 3 = μ ^ 2 * μ by ring, map_mul, map_mul, map_mul, map_mul]
    ring
  refine ⟨C (C μ * q) + X k * S, ?_, ?_⟩
  · have e2 : (a + b) ^ (M + 1) = a ^ (M + 1) + S * b := by rw [g]; ring
    rw [e2, e1, hb]
    ring
  · set l' := max l (v (μ : K))
    have hl' : l' ≤ 1 := max_le hl hμ1
    refine doubleCoeffBounded_add v ?_ (doubleCoeffBounded_X_mul v k ?_)
    · refine doubleCoeffBounded_C v _ fun d => ?_
      rw [coeff_C_mul, Subring.coe_mul, map_mul]
      exact (mul_le_of_le_one_right bot_le (q.coeff d).2).trans (le_max_right _ _)
    · have hab : DoubleCoeffBounded v l' (a + b) := by
        refine doubleCoeffBounded_add v (doubleCoeffBounded_C v p fun d => (hp d).trans (le_max_left _ _)) ?_
        have := doubleCoeffBounded_mul v (doubleCoeffBounded_C_C v (τ := τ) (σ := Fin e) (μ ^ 2)) (doubleCoeffBounded_one_of_integer v (X k))
        refine doubleCoeffBounded_mono v ?_ this
        rw [mul_one, SubmonoidClass.coe_pow, map_pow]
        exact (pow_le_of_le_one bot_le hμ1 (by norm_num)).trans (le_max_right _ _)
      have ha' : DoubleCoeffBounded v l' a := doubleCoeffBounded_C v p fun d => (hp d).trans (le_max_left _ _)
      refine doubleCoeffBounded_sum v _ _ fun i hi => ?_
      have hi' : i ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      refine doubleCoeffBounded_mono v ?_ (doubleCoeffBounded_mul v (doubleCoeffBounded_pow v hab i) (doubleCoeffBounded_pow v ha' (M + 1 - 1 - i)))
      rw [← pow_add, show i + (M + 1 - 1 - i) = M by omega]
      exact pow_le_of_le_one bot_le hl' (by omega)

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

theorem doubleCoeffBounded_mul_left {τ σ : Type*} {θ : ℝ≥0} (p : MvPolynomial τ (MvPolynomial σ v.integer))
    {q : MvPolynomial τ (MvPolynomial σ v.integer)} (hq : DoubleCoeffBounded v θ q) : DoubleCoeffBounded v θ (p * q) := by
  simpa using doubleCoeffBounded_mul v (doubleCoeffBounded_one_of_integer v p) hq

theorem doubleCoeffBounded_mul_right {τ σ : Type*} {θ : ℝ≥0} {p : MvPolynomial τ (MvPolynomial σ v.integer)}
    (q : MvPolynomial τ (MvPolynomial σ v.integer)) (hp : DoubleCoeffBounded v θ p) : DoubleCoeffBounded v θ (p * q) := by
  simpa using doubleCoeffBounded_mul v hp (doubleCoeffBounded_one_of_integer v q)

theorem exists_aeval_add_eq_add_sum_mul {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {m r : ℕ}
    (G : MvPolynomial (Fin m ⊕ Fin r) A) (x : Fin m → B) (Φ E : Fin r → B) :
    ∃ D : Fin r → B, aeval (Sum.elim x (Φ + E)) G = aeval (Sum.elim x Φ) G + ∑ l, D l * E l := by
  obtain ⟨D, hD⟩ := exists_aeval_eq_add_sum_mul_sub (Sum.elim x Φ) (Sum.elim x (Φ + E)) G
  refine ⟨fun l => D (Sum.inr l), ?_⟩
  rw [hD, Fintype.sum_sum_type]
  simp

theorem aeval_truncatedSystem {κ A : Type u} {B : Type*} [Field κ] [CommRing A] [CommRing B] [Algebra κ A] [Algebra A B] {I : Ideal A}
    (P : HenselianFunctions.ImplicitPresentation κ I) (M : ℕ) (Y : Fin P.m → B) (j : Fin P.m) :
    aeval Y (truncatedSystem P M j) = aeval (Sum.elim Y fun l =>
      aeval (fun i => Y (P.arg l i)) (MvPolynomial.map (algebraMap κ A) (truncatedSeries P M l))) (P.G j) := by
  rw [truncatedSystem, aeval_bind₁]
  congr 2
  funext x
  rcases x with a | l
  · simp [truncationSubst]
  · simp only [truncationSubst, Sum.elim_inr]
    rw [aeval_bind₁]
    simp only [aeval_X]

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

theorem exists_doubleCoeffBounded_adjugate_identity {κ' : Type u} [Field κ'] {e : ℕ} [Algebra κ' (MvPolynomial (Fin e) v.integer)]
    (P : HenselianFunctions.ImplicitPresentation κ' (spanSmallConstants v v.integer e)) (M : ℕ) (y₁ : Fin P.m → MvPolynomial (Fin e) v.integer)
    (μ : v.integer) {τ : Type*} (wv : Fin P.m → τ) (T Ψ : ∀ l, Fin (P.n l) → MvPolynomial τ (MvPolynomial (Fin e) v.integer))
    (θ : ℝ≥0)
    (hT : ∀ l i, (C (y₁ (P.arg l i)) + C (C (μ ^ 2)) * X (wv (P.arg l i))) ^ (M + 1) = C (C (μ ^ 2)) * T l i)
    (hTb : ∀ l i, DoubleCoeffBounded v θ (T l i)) (a : Fin P.m) :
    ∃ Q, DoubleCoeffBounded v θ Q ∧ ∀ (ν : v.integer) (H : Fin P.m → MvPolynomial (Fin P.m) (MvPolynomial (Fin e) v.integer)),
      (∑ j, C ((jacobian (truncatedSystem P M) y₁).adjugate a j) *
      aeval (fun l => C (y₁ l) + C (C (μ ^ 2)) * X l :
        Fin P.m → MvPolynomial (Fin P.m) (MvPolynomial (Fin e) v.integer)) (truncatedSystem P M j)
      = C (C (μ ^ 2)) * MvPolynomial.map
          (scaleVariables ν : MvPolynomial (Fin e) v.integer →ₐ[v.integer] _).toRingHom (H a)) →
      ∑ j, C ((jacobian (truncatedSystem P M) y₁).adjugate a j) *
        aeval (Sum.elim (fun b => C (y₁ b) + C (C (μ ^ 2)) * X (wv b)) fun l =>
          aeval (fun i => C (y₁ (P.arg l i)) + C (C (μ ^ 2)) * X (wv (P.arg l i)))
            (MvPolynomial.map (algebraMap κ' (MvPolynomial (Fin e) v.integer)) (truncatedSeries P M l)) +
          ∑ i, (C (y₁ (P.arg l i)) + C (C (μ ^ 2)) * X (wv (P.arg l i))) ^ (M + 1) * Ψ l i) (P.G j)
      = C (C (μ ^ 2)) * (rename wv (MvPolynomial.map
          (scaleVariables ν : MvPolynomial (Fin e) v.integer →ₐ[v.integer] _).toRingHom (H a)) + Q) := by
  classical
  let Y : Fin P.m → MvPolynomial τ (MvPolynomial (Fin e) v.integer) := fun b => C (y₁ b) + C (C (μ ^ 2)) * X (wv b)
  let Φtr : Fin P.r → MvPolynomial τ (MvPolynomial (Fin e) v.integer) := fun l => aeval (fun i => Y (P.arg l i))
    (MvPolynomial.map (algebraMap κ' (MvPolynomial (Fin e) v.integer)) (truncatedSeries P M l))
  let E : Fin P.r → MvPolynomial τ (MvPolynomial (Fin e) v.integer) := fun l => ∑ i, T l i * Ψ l i
  show ∃ Q, DoubleCoeffBounded v θ Q ∧ ∀ (ν : v.integer) (H : Fin P.m → MvPolynomial (Fin P.m) (MvPolynomial (Fin e) v.integer)),
      _ → ∑ j, C ((jacobian (truncatedSystem P M) y₁).adjugate a j) *
    aeval (Sum.elim Y fun l => Φtr l + ∑ i, Y (P.arg l i) ^ (M + 1) * Ψ l i) (P.G j) = _
  have hΦ : (fun l => Φtr l + ∑ i, Y (P.arg l i) ^ (M + 1) * Ψ l i) = Φtr + fun l => C (C (μ ^ 2)) * E l := by
    funext l
    simp only [Pi.add_apply, E, Finset.mul_sum, Y, hT, mul_assoc]
  choose D hD using fun j => exists_aeval_add_eq_add_sum_mul (P.G j) Y Φtr (fun l => C (C (μ ^ 2)) * E l)
  let g : Fin P.m → MvPolynomial (Fin P.m) (MvPolynomial (Fin e) v.integer) := fun l => C (y₁ l) + C (C (μ ^ 2)) * X l
  have hYg : Y = fun b => rename wv (g b) := by
    funext b; simp [Y, g]
  have hG : ∀ j, aeval (Sum.elim Y Φtr) (P.G j) = rename wv (aeval g (truncatedSystem P M j)) := by
    intro j
    rw [← aeval_truncatedSystem P M Y j]
    have hc := MvPolynomial.comp_aeval (R := MvPolynomial (Fin e) v.integer) (f := g)
      (rename wv : MvPolynomial (Fin P.m) (MvPolynomial (Fin e) v.integer) →ₐ[_] MvPolynomial τ (MvPolynomial (Fin e) v.integer))
    have := congrArg (fun φ : MvPolynomial (Fin P.m) (MvPolynomial (Fin e) v.integer) →ₐ[_] MvPolynomial τ (MvPolynomial (Fin e) v.integer) => φ (truncatedSystem P M j)) hc
    simp only [AlgHom.comp_apply] at this
    rw [this, hYg]
  refine ⟨∑ j, C ((jacobian (truncatedSystem P M) y₁).adjugate a j) * ∑ l, D j l * E l, ?_, ?_⟩
  · refine doubleCoeffBounded_sum v _ _ fun j _ => doubleCoeffBounded_mul_left v _ (doubleCoeffBounded_sum v _ _ fun l _ => doubleCoeffBounded_mul_left v _ ?_)
    exact doubleCoeffBounded_sum v _ _ fun i _ => doubleCoeffBounded_mul_right v _ (hTb l i)
  · intro ν H hov
    have e1 : ∀ j, aeval (Sum.elim Y fun l => Φtr l + ∑ i, Y (P.arg l i) ^ (M + 1) * Ψ l i) (P.G j) =
        rename wv (aeval g (truncatedSystem P M j)) + ∑ l, D j l * (C (C (μ ^ 2)) * E l) := by
      intro j; rw [hΦ, hD j, hG j]
    rw [Finset.sum_congr rfl fun j _ => by rw [e1 j]]
    simp only [mul_add, Finset.sum_add_distrib]
    have hr : ∑ j, C ((jacobian (truncatedSystem P M) y₁).adjugate a j) * rename wv (aeval g (truncatedSystem P M j)) =
        rename wv (∑ j, C ((jacobian (truncatedSystem P M) y₁).adjugate a j) * aeval g (truncatedSystem P M j)) := by
      simp only [map_sum, map_mul, rename_C]
    rw [hr, hov]
    simp only [map_mul, rename_C]
    refine congrArg (fun q : MvPolynomial τ (MvPolynomial (Fin e) v.integer) =>
      C (C (μ ^ 2)) * rename wv (MvPolynomial.map (scaleVariables ν : MvPolynomial (Fin e) v.integer →ₐ[v.integer] _).toRingHom (H a)) + q) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

theorem exists_aeval_truncatedSeries_eq_add_sq_mul {κ' : Type u} [Field κ'] {e : ℕ} [Algebra κ' (MvPolynomial (Fin e) v.integer)]
    (P : HenselianFunctions.ImplicitPresentation κ' (spanSmallConstants v v.integer e)) (M : ℕ) (y₁ : Fin P.m → MvPolynomial (Fin e) v.integer)
    (μ : v.integer) {τ : Type*} (wv : Fin P.m → τ)
    (T Ψ : ∀ l, Fin (P.n l) → MvPolynomial τ (MvPolynomial (Fin e) v.integer))
    (hT : ∀ l i, (C (y₁ (P.arg l i)) + C (C (μ ^ 2)) * X (wv (P.arg l i))) ^ (M + 1) = C (C (μ ^ 2)) * T l i)
    (z : MvPolynomial (Fin P.m ⊕ Fin P.r) (MvPolynomial (Fin e) v.integer)) :
    ∃ Qz, aeval (Sum.elim (fun b => C (y₁ b) + C (C (μ ^ 2)) * X (wv b)) fun l =>
          aeval (fun i => C (y₁ (P.arg l i)) + C (C (μ ^ 2)) * X (wv (P.arg l i)))
            (MvPolynomial.map (algebraMap κ' (MvPolynomial (Fin e) v.integer)) (truncatedSeries P M l)) +
          ∑ i, (C (y₁ (P.arg l i)) + C (C (μ ^ 2)) * X (wv (P.arg l i))) ^ (M + 1) * Ψ l i) z
      = C (aeval (Sum.elim y₁ fun l => aeval (fun i => y₁ (P.arg l i))
            (MvPolynomial.map (algebraMap κ' (MvPolynomial (Fin e) v.integer)) (truncatedSeries P M l))) z) +
        C (C (μ ^ 2)) * Qz := by
  classical
  let Y : Fin P.m → MvPolynomial τ (MvPolynomial (Fin e) v.integer) := fun b => C (y₁ b) + C (C (μ ^ 2)) * X (wv b)
  let Φtr : Fin P.r → MvPolynomial τ (MvPolynomial (Fin e) v.integer) := fun l => aeval (fun i => Y (P.arg l i))
    (MvPolynomial.map (algebraMap κ' (MvPolynomial (Fin e) v.integer)) (truncatedSeries P M l))
  let E : Fin P.r → MvPolynomial τ (MvPolynomial (Fin e) v.integer) := fun l => ∑ i, T l i * Ψ l i
  let J : Ideal (MvPolynomial τ (MvPolynomial (Fin e) v.integer)) := Ideal.span {C (C (μ ^ 2))}
  have hΦ : (fun l => Φtr l + ∑ i, Y (P.arg l i) ^ (M + 1) * Ψ l i) = Φtr + fun l => C (C (μ ^ 2)) * E l := by
    funext l
    simp only [Pi.add_apply, E, Finset.mul_sum, Y, hT, mul_assoc]
  obtain ⟨D, hD⟩ := exists_aeval_add_eq_add_sum_mul z Y Φtr (fun l => C (C (μ ^ 2)) * E l)
  have hJ : ∀ b, Y b - algebraMap _ _ (y₁ b) ∈ J := fun b => by
    refine Ideal.mem_span_singleton'.2 ⟨X (wv b), ?_⟩
    simp only [Y, algebraMap_eq]; ring
  have hJ' : ∀ l, Φtr l - algebraMap _ _ (aeval (fun i => y₁ (P.arg l i))
      (MvPolynomial.map (algebraMap κ' (MvPolynomial (Fin e) v.integer)) (truncatedSeries P M l))) ∈ J := fun l => by
    rw [← aeval_algebraMap_apply]
    refine (Ideal.span_le.2 ?_) (aeval_sub_aeval_mem_span_sub _ (fun i => Y (P.arg l i)) _)
    rintro _ ⟨i, rfl⟩
    exact hJ _
  have hz : aeval (Sum.elim Y Φtr) z - algebraMap _ _ (aeval (Sum.elim y₁ fun l => aeval (fun i => y₁ (P.arg l i))
      (MvPolynomial.map (algebraMap κ' (MvPolynomial (Fin e) v.integer)) (truncatedSeries P M l))) z) ∈ J := by
    rw [← aeval_algebraMap_apply]
    refine (Ideal.span_le.2 ?_) (aeval_sub_aeval_mem_span_sub _ _ z)
    rintro _ ⟨k, rfl⟩
    rcases k with b | l
    · exact hJ b
    · exact hJ' l
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hz
  refine ⟨r + ∑ l, D l * E l, ?_⟩
  show aeval (Sum.elim Y fun l => Φtr l + ∑ i, Y (P.arg l i) ^ (M + 1) * Ψ l i) z = _
  have hr' := eq_add_of_sub_eq' hr.symm
  rw [algebraMap_eq] at hr'
  have hs : ∑ l, D l * (C (C (μ ^ 2)) * E l) = C (C (μ ^ 2)) * ∑ l, D l * E l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [hΦ, hD, hr', hs]
  ring

end

section
variable {F : Type*} [Field F]

theorem eval₂_aeval {A : Type*} [CommRing A] {σ τ : Type*} (π : A →+* F) (x : τ → F)
    (Y : σ → MvPolynomial τ A) (p : MvPolynomial σ A) :
    eval₂ π x (aeval Y p) = eval₂ π (fun k => eval₂ π x (Y k)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval₂_C, eval₂_C]
  | add p q hp hq => rw [map_add, eval₂_add, eval₂_add, hp, hq]
  | mul_X p k hp => rw [map_mul, eval₂_mul, eval₂_mul, hp, aeval_X, eval₂_X]

theorem eval₂_eq_zero_of_adjugate_mul_aeval_eq {A : Type*} [CommRing A] {m r : ℕ} {τ : Type*} (π : A →+* F) (x : τ → F)
    (J : Matrix (Fin m) (Fin m) A) (hJ : (π.mapMatrix J).det ≠ 0) (G : Fin m → MvPolynomial (Fin m ⊕ Fin r) A)
    (Y : Fin m → MvPolynomial τ A) (Φ : Fin r → MvPolynomial τ A) (q : A) (Z : Fin m → MvPolynomial τ A)
    (hid : ∀ a, ∑ j, C (J.adjugate a j) * aeval (Sum.elim Y Φ) (G j) = C q * Z a)
    (hZ : ∀ a, eval₂ π x (Z a) = 0) :
    ∀ j, eval₂ π (Sum.elim (fun b => eval₂ π x (Y b)) fun l => eval₂ π x (Φ l)) (G j) = 0 := by
  classical
  have hv : (π.mapMatrix J).adjugate.mulVec
      (fun j => eval₂ π (Sum.elim (fun b => eval₂ π x (Y b)) fun l => eval₂ π x (Φ l)) (G j)) = 0 := by
    funext a
    have h := congrArg (eval₂ π x) (hid a)
    rw [eval₂_mul, hZ a, mul_zero, eval₂_sum] at h
    rw [← RingHom.map_adjugate, Pi.zero_apply, ← h]
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, eval₂_mul, eval₂_C,
      eval₂_aeval]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    funext k
    rcases k with b | l <;> rfl
  have := eq_zero_of_adjugate_mulVec_eq_zero _ hJ _ hv
  exact fun j => congrFun this j

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

def DoubleCoeffSmall {τ σ : Type*} (q : MvPolynomial τ (MvPolynomial σ v.integer)) : Prop :=
  ∀ d d', v ((((q.coeff d).coeff d') : v.integer) : K) < 1

theorem doubleCoeffSmall_add {τ σ : Type*} {p q : MvPolynomial τ (MvPolynomial σ v.integer)} (hp : DoubleCoeffSmall v p) (hq : DoubleCoeffSmall v q) :
    DoubleCoeffSmall v (p + q) := fun d d' => by
  rw [MvPolynomial.coeff_add_apply, MvPolynomial.coeff_add_apply, Subring.coe_add]
  exact (v.map_add _ _).trans_lt (max_lt (hp d d') (hq d d'))

theorem doubleCoeffSmall_neg {τ σ : Type*} {p : MvPolynomial τ (MvPolynomial σ v.integer)} (hp : DoubleCoeffSmall v p) :
    DoubleCoeffSmall v (-p) := fun d d' => by
  rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_neg, Subring.coe_neg, Valuation.map_neg]; exact hp d d'

theorem doubleCoeffSmall_zero {τ σ : Type*} : DoubleCoeffSmall v (0 : MvPolynomial τ (MvPolynomial σ v.integer)) := fun d d' => by simp

theorem doubleCoeffSmall_mul_left {τ σ : Type*} (p : MvPolynomial τ (MvPolynomial σ v.integer))
    {q : MvPolynomial τ (MvPolynomial σ v.integer)} (hq : DoubleCoeffSmall v q) : DoubleCoeffSmall v (p * q) := fun d d' => by
  classical
  rw [coeff_mul, coeff_sum]
  push_cast
  refine v.map_sum_lt one_ne_zero fun x _ => ?_
  rw [coeff_mul]
  push_cast
  refine v.map_sum_lt one_ne_zero fun y _ => ?_
  rw [map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((p.coeff x.1).coeff y.1).2 bot_le (hq x.2 y.2)

theorem doubleCoeffSmall_C {τ σ : Type*} (p : MvPolynomial σ v.integer) (hp : ∀ d, v ((p.coeff d : v.integer) : K) < 1) :
    DoubleCoeffSmall v (C p : MvPolynomial τ (MvPolynomial σ v.integer)) := fun d d' => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hp d'
  · simp

theorem doubleCoeffSmall_C_C {τ σ : Type*} (r : v.integer) (hr : v (r : K) < 1) :
    DoubleCoeffSmall v (C (C r) : MvPolynomial τ (MvPolynomial σ v.integer)) :=
  doubleCoeffSmall_C v _ fun d => by
    classical
    rw [coeff_C]; split_ifs
    · exact hr
    · simp

theorem doubleCoeffSmall_sum {τ σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial τ (MvPolynomial σ v.integer))
    (h : ∀ i ∈ s, DoubleCoeffSmall v (f i)) : DoubleCoeffSmall v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using doubleCoeffSmall_zero v
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact doubleCoeffSmall_add v (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem doubleCoeffSmall_rename {τ τ' σ : Type*} (f : τ → τ') {p : MvPolynomial τ (MvPolynomial σ v.integer)}
    (hp : DoubleCoeffSmall v p) : DoubleCoeffSmall v (rename f p) := by
  classical
  rw [p.as_sum, map_sum]
  refine doubleCoeffSmall_sum v _ _ fun d _ => ?_
  rw [rename_monomial]
  intro d₁ d'
  rw [coeff_monomial]
  split_ifs
  · exact hp d d'
  · simp

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

noncomputable def doubleCoeffValues {τ σ : Type*} (q : MvPolynomial τ (MvPolynomial σ v.integer)) : Finset K :=
  by classical exact q.support.biUnion fun d => (q.coeff d).support.image fun d' => (((q.coeff d).coeff d' : v.integer) : K)

theorem coeff_coeff_mem_of_doubleCoeffValues_subset {τ σ : Type*} (q : MvPolynomial τ (MvPolynomial σ v.integer)) (R : Subring K)
    (h : (↑(doubleCoeffValues v q) : Set K) ⊆ R) (d d') : (((q.coeff d).coeff d' : v.integer) : K) ∈ R := by
  classical
  by_cases hd : d ∈ q.support
  · by_cases hd' : d' ∈ (q.coeff d).support
    · apply h
      simp only [doubleCoeffValues, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
      exact ⟨d, hd, d', hd', rfl⟩
    · rw [notMem_support_iff.1 hd']; exact R.zero_mem
  · rw [notMem_support_iff.1 hd]; simpa using R.zero_mem

end

set_option maxHeartbeats 600000 in
theorem hasCaptureDecomposition : HasCaptureDecomposition.{u} := by
  intro K _ v κ hκ F _ _ _ _ e f hf μ hμ0 hμ1
  classical
  obtain ⟨a₀, hf⟩ := hf
  letI := algebraSubfieldMvPolynomial κ v.integer (toSubring_le_integer_of_valuation_eq_one v κ hκ) e
  obtain ⟨P, z, -, hsol⟩ := hf
  obtain ⟨l, c, M, y₁, hl, hc, hM, hlM, hy₁0, hy₁arg, hdet, θ₀, hθ₀, hov⟩ := exists_overconvergent_truncatedSystem v P μ hμ0 hμ1
  let N := Fintype.card (Σ l : Fin P.r, Fin (P.n l))
  let eσ : (Σ l : Fin P.r, Fin (P.n l)) ≃ Fin N := Fintype.equivFin _
  let wv : Fin P.m → Fin (P.m + N) ⊕ Fin N := fun a => Sum.inl (finSumFinEquiv (Sum.inl a))
  let Uv : Fin N → Fin (P.m + N) ⊕ Fin N := fun k => Sum.inl (finSumFinEquiv (Sum.inr k))
  let Ψ : ∀ l, Fin (P.n l) → MvPolynomial (Fin (P.m + N) ⊕ Fin N) (MvPolynomial (Fin e) v.integer) :=
    fun l i => X (Sum.inr (eσ ⟨l, i⟩))
  have hμle : v (μ : K) ≤ 1 := μ.2
  choose T hT hTb using fun l' (i : Fin (P.n l')) => exists_pow_add_sq_mul_eq_sq_mul v (τ := Fin (P.m + N) ⊕ Fin N)
    (y₁ (P.arg l' i)) (wv (P.arg l' i)) μ hμ0 hμle l hl.le M hM (hy₁arg l' i) hlM
  have hθT : max l (v (μ : K)) < 1 := max_lt hl hμ1
  choose Q hQb hQ using fun a => exists_doubleCoeffBounded_adjugate_identity v P M y₁ μ wv T Ψ _ hT hTb a
  obtain ⟨Qz, hQz⟩ := exists_aeval_truncatedSeries_eq_add_sq_mul v P M y₁ μ wv T Ψ hT z
  choose θa hθa hresc using fun a => exists_map_scaleVariables_eq_of_coeff_le v (Q a) _ hθT (hQb a)
  have hQzb : DoubleCoeffBounded v (v (μ : K)) (C (C μ) * Qz) := by
    simpa using doubleCoeffBounded_mul v (doubleCoeffBounded_C_C v (τ := Fin (P.m + N) ⊕ Fin N) (σ := Fin e) μ) (doubleCoeffBounded_one_of_integer v Qz)
  obtain ⟨θz, hθz, hrescz⟩ := exists_map_scaleVariables_eq_of_coeff_le v (C (C μ) * Qz) _ hμ1 hQzb
  choose θy hθy hy using fun (p : Σ l : Fin P.r, Fin (P.n l)) =>
    exists_radius_eq_C_mul_scaleVariables v (y₁ (P.arg p.1 p.2)) l 1 (hy₁arg p.1 p.2) (by simpa using hl)
  refine ⟨aeval (Sum.elim y₁ fun l' => aeval (fun i => y₁ (P.arg l' i))
      (MvPolynomial.map (algebraMap κ (MvPolynomial (Fin e) v.integer)) (truncatedSeries P M l'))) z,
    max θ₀ (max (Finset.univ.sup θa) (max θz (Finset.univ.sup θy))),
    max_lt hθ₀ (max_lt ((Finset.sup_lt_iff zero_lt_one).2 fun a _ => hθa a)
      (max_lt hθz ((Finset.sup_lt_iff zero_lt_one).2 fun p _ => hθy p))), fun ν hν => ?_⟩
  have hν0 : θ₀ < v (ν : K) := lt_of_le_of_lt (le_max_left _ _) hν
  have hνa : ∀ a, θa a < v (ν : K) := fun a =>
    lt_of_le_of_lt ((Finset.le_sup (Finset.mem_univ a)).trans ((le_max_left _ _).trans (le_max_right _ _))) hν
  have hνz : θz < v (ν : K) :=
    lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hν
  have hνy : ∀ p, θy p < v (ν : K) := fun p =>
    lt_of_le_of_lt ((Finset.le_sup (Finset.mem_univ p)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hν
  obtain ⟨Hh, hH1, hH2⟩ := hov ν hν0
  choose Q' hQ'1 hQ'2 using fun a => hresc a ν (hνa a)
  obtain ⟨Z', hZ'1, hZ'2⟩ := hrescz ν hνz
  choose yt hyt1 hyt2 using fun p => hy p ν (hνy p)
  let GV : Fin (P.m + N) → MvPolynomial (Fin (P.m + N) ⊕ Fin N) (MvPolynomial (Fin e) v.integer) := fun j =>
    Sum.elim (fun a => rename wv (Hh a) + Q' a)
      (fun k => C (C c) * (X (Uv k) - C (yt (eσ.symm k)) -
        C (C (μ ^ 2)) * X (wv (P.arg (eσ.symm k).1 (eσ.symm k).2))))
      (finSumFinEquiv.symm j)
  obtain ⟨u, hu⟩ := hc.exists_left_inv
  refine ⟨(Finset.univ.biUnion fun j => doubleCoeffValues v (GV j)) ∪ doubleCoeffValues v Z' ∪ {(c : K), (u : K), (μ : K)},
    ?_, fun R hR hκR hS => ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, doubleCoeffValues,
      Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ((⟨j, d, -, d', -, rfl⟩ | ⟨d, -, d', -, rfl⟩) | rfl | rfl | rfl)
    all_goals exact (Valuation.mem_integer_iff v _).1 (Subtype.mem _)
  have hGRs : ∀ j, (↑(doubleCoeffValues v (GV j)) : Set K) ⊆ R := fun j x hx =>
    hS (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_coe.1 hx⟩))))
  have hZRs : (↑(doubleCoeffValues v Z') : Set K) ⊆ R := fun x hx =>
    hS (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_coe.1 hx))))
  choose GR hGR using fun j => exists_map_inclusion_eq_of_coeff_mem v R hR (GV j) (coeff_coeff_mem_of_doubleCoeffValues_subset v (GV j) R (hGRs j))
  obtain ⟨ZR, hZR⟩ := exists_map_inclusion_eq_of_coeff_mem v R hR Z' (coeff_coeff_mem_of_doubleCoeffValues_subset v Z' R hZRs)
  let cR : R := ⟨c, hS (by simp)⟩
  let uR : R := ⟨u, hS (by simp)⟩
  have hucR : (C uR * C cR : MvPolynomial (Fin e) R) = 1 := by
    rw [← map_mul, ← map_one C]
    congr 1
    exact Subtype.ext (by simpa using congrArg (fun x : v.integer => (x : K)) hu)
  have hsmall : ∀ (QR : MvPolynomial (Fin (P.m + N) ⊕ Fin N) (MvPolynomial (Fin e) R)),
      DoubleCoeffSmall v (MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) QR) → ∀ d, QR.coeff d ∈ spanSmallConstants v R e :=
    fun QR h d => mem_spanSmallConstants v R _ fun d' => by
      have := h d d'
      rw [coeff_map, coeff_map] at this
      exact this
  have hμ2 : v ((μ ^ 2 : v.integer) : K) < 1 := by
    rw [SubmonoidClass.coe_pow, map_pow]; exact pow_lt_one₀ bot_le hμ1 (by norm_num)
  have hGs : ∀ j, DoubleCoeffSmall v (GV j - C (C c) * X (Sum.inl j)) := by
    intro j
    obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
    rcases j' with a | k
    · have e1 : GV (finSumFinEquiv (Sum.inl a)) - C (C c) * X (Sum.inl (finSumFinEquiv (Sum.inl a))) =
          rename wv (Hh a - C (C c) * X a) + Q' a := by
        simp only [GV, Equiv.symm_apply_apply, Sum.elim_inl, map_sub, map_mul, rename_C, rename_X, wv]
        ring
      rw [e1]
      exact doubleCoeffSmall_add v (doubleCoeffSmall_rename v wv fun d d' => hH1 a d d') (hQ'1 a)
    · have e1 : GV (finSumFinEquiv (Sum.inr k)) - C (C c) * X (Sum.inl (finSumFinEquiv (Sum.inr k))) =
          -(C (C c) * (C (yt (eσ.symm k)) + C (C (μ ^ 2)) * X (wv (P.arg (eσ.symm k).1 (eσ.symm k).2)))) := by
        simp only [GV, Equiv.symm_apply_apply, Sum.elim_inr, Uv]
        ring
      rw [e1]
      refine doubleCoeffSmall_neg v (doubleCoeffSmall_mul_left v _ (doubleCoeffSmall_add v (doubleCoeffSmall_C v _ (hyt1 _)) ?_))
      rw [mul_comm]
      exact doubleCoeffSmall_mul_left v _ (doubleCoeffSmall_C_C v _ hμ2)
  have hG'' : ∀ j d, (GR j - C (C cR) * X (Sum.inl j)).coeff d ∈ spanSmallConstants v R e := fun j =>
    hsmall _ (by
      rw [map_sub, hGR j, map_mul, map_C, map_C, map_X]
      exact hGs j)
  letI := algebraSubfieldMvPolynomial κ R hκR e
  let P'' : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ImplicitPresentation κ (spanSmallConstants v R e) := presentationAtZero (spanSmallConstants v R e) (P.m + N) N (fun k => P.n (eσ.symm k).1)
    (fun k j => finSumFinEquiv (Sum.inr (eσ ⟨(eσ.symm k).1, j⟩)))
    (fun k => Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds.tailSeries M (P.φ (eσ.symm k).1 : (Fin (P.n (eσ.symm k).1) →₀ ℕ) → κ) (eσ.symm k).2)
    GR (C cR) (C uR) hucR hG''
  have hS'' : ∀ π : MvPolynomial (Fin e) R →+* F, IsAdmissible (spanSmallConstants v R e) π → ∃! y, P''.IsSolutionAt π y :=
    fun π hπ => UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P'' π hπ
  let sol : (MvPolynomial (Fin e) R →+* F) → Fin P''.m → F := fun π =>
    if h : IsAdmissible (spanSmallConstants v R e) π then (hS'' π h).exists.choose else 0
  have hsolS : ∀ π (h : IsAdmissible (spanSmallConstants v R e) π), P''.IsSolutionAt π (sol π) := fun π h => by
    simp only [sol, dif_pos h]; exact (hS'' π h).exists.choose_spec
  refine ⟨fun π => eval₂ π (Sum.elim (sol π) (P''.seriesValue π (sol π))) ZR,
    aeval (Sum.elim P''.y₀ fun k => algebraMap κ _ (P''.φ k 0)) ZR,
    ⟨P'', ZR, by rw [sub_self]; exact Ideal.zero_mem _, fun π hπ y hy => by
      rw [(hS'' π hπ).unique hy (hsolS π hπ)]⟩, fun PV s hP hs => ?_⟩
  have hνs : ∀ i, ‖PV ν * s i‖ ≤ 1 := fun i => by
    rw [norm_mul]
    have : ‖PV ν‖ ≤ 1 := by
      have h := hP ν; have : ‖PV ν‖₊ ≤ 1 := h ▸ ν.2; exact this
    exact mul_le_one₀ this (norm_nonneg _) (hs i)
  set π := evalPoint (PV.comp (Subring.inclusion hR)) fun i => PV ν * s i with hπdef
  have hπ : IsAdmissible (spanSmallConstants v R e) π := isAdmissible_evalPoint v R hR _ (fun r => hP _) _ hνs
  have hsl := hsolS π hπ
  set y'' := sol π with hy''
  set π₀ := evalPoint PV s with hπ₀
  have hπ₀a : IsAdmissible (spanSmallConstants v v.integer e) π₀ := isAdmissible_evalPoint v v.integer le_rfl PV hP s hs
  set x : Fin (P.m + N) ⊕ Fin N → F := Sum.elim y'' (P''.seriesValue π y'') with hx
  have hK1 : ∀ j, eval₂ (evalPoint PV fun i => PV ν * s i) x (GV j) = 0 := fun j => by
    have h : eval₂ π x (GR j) = 0 := hsl.1 j
    rw [hπdef, eval₂_evalPoint_map_inclusion v R hR PV _ x (GR j), hGR j] at h
    exact h
  have hPc : PV c ≠ 0 := fun h0 => by
    have := congrArg PV hu
    rw [map_mul, h0, mul_zero, map_one] at this
    exact zero_ne_one this
  have hK2 : ∀ k : Fin N, y'' (finSumFinEquiv (Sum.inr k)) =
      π₀ (y₁ (P.arg (eσ.symm k).1 (eσ.symm k).2)) +
        PV (μ ^ 2) * y'' (finSumFinEquiv (Sum.inl (P.arg (eσ.symm k).1 (eσ.symm k).2))) := fun k => by
    have h := hK1 (finSumFinEquiv (Sum.inr k))
    simp only [GV, Equiv.symm_apply_apply, Sum.elim_inr, Equiv.symm_apply_apply, eval₂_mul, eval₂_sub, eval₂_C,
      eval₂_X, Uv, wv, hx, Sum.elim_inl] at h
    have h2 : π₀ (y₁ (P.arg (eσ.symm k).1 (eσ.symm k).2)) = evalPoint PV (fun i => PV ν * s i) (yt (eσ.symm k)) := by
      rw [hyt2 (eσ.symm k), map_one, one_mul, hπ₀, ← evalPoint_scaleVariables]
    rw [h2]
    have h3 := (mul_eq_zero.1 h).resolve_left (by simpa [evalPoint] using hPc)
    have : evalPoint PV (fun i => PV ν * s i) (C (μ ^ 2)) = PV (μ ^ 2) := by simp [evalPoint]
    rw [this] at h3
    simp only [evalPoint, coe_eval₂Hom, eval₂_C] at h3 ⊢
    have h3' : y'' (finSumFinEquiv (Sum.inr k)) - eval₂ PV (fun i => PV ν * s i) (yt (eσ.symm k)) -
        PV (μ ^ 2) * y'' (finSumFinEquiv (Sum.inl (P.arg (eσ.symm k).1 (eσ.symm k).2))) = 0 := h3
    linear_combination h3'
  set yy : Fin P.m → F := fun a => π₀ (y₁ a) + PV (μ ^ 2) * y'' (finSumFinEquiv (Sum.inl a)) with hyy
  let Yv : Fin P.m → MvPolynomial (Fin (P.m + N) ⊕ Fin N) (MvPolynomial (Fin e) v.integer) :=
    fun b => C (y₁ b) + C (C (μ ^ 2)) * X (wv b)
  let Φv : Fin P.r → MvPolynomial (Fin (P.m + N) ⊕ Fin N) (MvPolynomial (Fin e) v.integer) := fun l =>
    aeval (fun i => C (y₁ (P.arg l i)) + C (C (μ ^ 2)) * X (wv (P.arg l i)))
      (MvPolynomial.map (algebraMap κ (MvPolynomial (Fin e) v.integer)) (truncatedSeries P M l)) +
    ∑ i, (C (y₁ (P.arg l i)) + C (C (μ ^ 2)) * X (wv (P.arg l i))) ^ (M + 1) * Ψ l i
  have hπ₀C : ∀ r : v.integer, π₀ (C r) = PV r := fun r => by simp [hπ₀, evalPoint]
  have hYv : ∀ b, eval₂ π₀ x (Yv b) = yy b := fun b => by
    simp only [Yv, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, hπ₀C, yy, wv, hx]
    rfl
  have hyyarg : ∀ l i, yy (P.arg l i) = y'' (finSumFinEquiv (Sum.inr (eσ ⟨l, i⟩))) := fun l i => by
    have h := hK2 (eσ ⟨l, i⟩)
    rw [Equiv.symm_apply_apply] at h
    rw [h]
  have hU : ∀ k, ‖y'' k‖ < 1 := fun k => by
    have h := hsl.2 k
    have h0 : P''.y₀ k = 0 := rfl
    rwa [h0, map_zero, sub_zero] at h
  have hal : ∀ c : κ, π (algebraMap κ (MvPolynomial (Fin e) R) c) = π₀ (algebraMap κ (MvPolynomial (Fin e) v.integer) c) :=
    fun c => by
      simp only [hπdef, hπ₀, evalPoint, RingHom.algebraMap_toAlgebra, RingHom.coe_comp, Function.comp_apply,
        coe_eval₂Hom, eval₂_C]
      rfl
  have hψ : ∀ l i, P''.seriesValue π y'' (eσ ⟨l, i⟩) = ∑' d, π₀ (algebraMap κ (MvPolynomial (Fin e) v.integer)
      (Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds.tailSeries M (P.φ l : (Fin (P.n l) →₀ ℕ) → κ) i d)) * ∏ j, yy (P.arg l j) ^ d j := fun l i => by
    have h : ∀ k, P''.seriesValue π y'' k = ∑' d, π (algebraMap κ (MvPolynomial (Fin e) R)
        (Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds.tailSeries M (P.φ (eσ.symm k).1 : (Fin (P.n (eσ.symm k).1) →₀ ℕ) → κ) (eσ.symm k).2 d)) *
        ∏ j, y'' (finSumFinEquiv (Sum.inr (eσ ⟨(eσ.symm k).1, j⟩))) ^ d j := fun k => rfl
    refine (h (eσ ⟨l, i⟩)).trans ?_
    rw [Equiv.symm_apply_apply]
    simp only [hal, hyyarg]
  have hπκ : ∀ c : κ, ‖π₀ (algebraMap κ (MvPolynomial (Fin e) v.integer) c)‖ ≤ 1 := fun c => hπ₀a.1 _
  have hΦv : ∀ l, eval₂ π₀ x (Φv l) = P.seriesValue π₀ yy l := fun l => by
    set θl : ℝ≥0 := Finset.univ.sup fun i => ‖yy (P.arg l i)‖₊ with hθl
    have hθl1 : θl < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun i _ => by
      rw [hyyarg]; exact hU _
    have hyl : ∀ i, ‖yy (P.arg l i)‖ ≤ (θl : ℝ) := fun i => by
      have : ‖yy (P.arg l i)‖₊ ≤ θl := Finset.le_sup (f := fun i => ‖yy (P.arg l i)‖₊) (Finset.mem_univ i)
      exact_mod_cast this
    rw [seriesValue_eq_truncatedSeries_add_tail P π₀ hπκ yy l θl.2 (by exact_mod_cast hθl1) hyl M]
    simp only [Φv, eval₂_add, eval₂_aeval, eval₂_sum, eval₂_mul, eval₂_pow]
    have e1 : (fun k => eval₂ π₀ x (C (y₁ (P.arg l k))) + eval₂ π₀ x (C (C (μ ^ 2))) *
        eval₂ π₀ x (X (wv (P.arg l k)))) = fun k => yy (P.arg l k) :=
      funext fun k => by rw [← eval₂_mul, ← eval₂_add]; exact hYv _
    rw [e1]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [congrFun e1 i, ← hψ l i]
    simp only [Ψ, eval₂_X, hx]
    rfl
  have hJ : (π₀.mapMatrix (jacobian (truncatedSystem P M) y₁)).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h0
    have hsm : ‖π₀ ((jacobian (truncatedSystem P M) y₁).det - C c)‖ < 1 :=
      hπ₀a.2 _ (mem_spanSmallConstants v _ _ fun d => (hdet d).trans_lt hl)
    rw [map_sub, h0, zero_sub, norm_neg, hπ₀C] at hsm
    have hu1 : ‖PV u‖ ≤ 1 := by
      have : ‖PV u‖₊ ≤ 1 := (hP u) ▸ u.2
      exact this
    have := congrArg (fun t => ‖PV t‖) hu
    simp only [map_mul, norm_mul, map_one, norm_one] at this
    nlinarith [norm_nonneg (PV u), norm_nonneg (PV c)]
  have hZ : ∀ a, eval₂ π₀ x (rename wv (MvPolynomial.map
      (scaleVariables ν : MvPolynomial (Fin e) v.integer →ₐ[v.integer] _).toRingHom (Hh a)) + Q a) = 0 := fun a => by
    rw [hQ'2 a, ← map_rename, ← map_add, hπ₀, eval₂_map_scaleVariables]
    have h := hK1 (finSumFinEquiv (Sum.inl a))
    simp only [GV, Equiv.symm_apply_apply, Sum.elim_inl] at h
    exact h
  have hG0 := eval₂_eq_zero_of_adjugate_mul_aeval_eq π₀ x (jacobian (truncatedSystem P M) y₁) hJ P.G Yv Φv (C (μ ^ 2))
    (fun a => rename wv (MvPolynomial.map
      (scaleVariables ν : MvPolynomial (Fin e) v.integer →ₐ[v.integer] _).toRingHom (Hh a)) + Q a)
    (fun a => hQ a ν Hh (hH2 a)) hZ
  have hYf : (fun b => eval₂ π₀ x (Yv b)) = yy := funext hYv
  have hΦf : (fun l => eval₂ π₀ x (Φv l)) = P.seriesValue π₀ yy := funext hΦv
  rw [hYf, hΦf] at hG0
  have hIs : P.IsSolutionAt π₀ yy := by
    refine ⟨hG0, fun a => ?_⟩
    have e1 : yy a - π₀ (P.y₀ a) = π₀ (y₁ a - P.y₀ a) + PV (μ ^ 2) * y'' (finSumFinEquiv (Sum.inl a)) := by
      simp only [yy, map_sub]; ring
    rw [e1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · exact hπ₀a.2 _ (mem_spanSmallConstants v _ _ fun d => (hy₁0 a d).trans_lt hl)
    · rw [norm_mul]
      have : ‖PV (μ ^ 2)‖ ≤ 1 := by
        have : ‖PV (μ ^ 2)‖₊ ≤ 1 := (hP _) ▸ (μ ^ 2).2
        exact this
      exact (mul_le_of_le_one_left (norm_nonneg _) this).trans_lt (hU _)
  have hf0 := hsol π₀ hπ₀a yy hIs
  have hz := congrArg (eval₂ π₀ x) hQz
  rw [eval₂_aeval] at hz
  have hk : (fun k => eval₂ π₀ x (Sum.elim Yv Φv k)) = Sum.elim yy (P.seriesValue π₀ yy) := by
    funext k; rcases k with b | l
    exacts [hYv b, hΦv l]
  have hz' : eval₂ π₀ (Sum.elim yy (P.seriesValue π₀ yy)) z =
      π₀ (aeval (Sum.elim y₁ fun l' => aeval (fun i => y₁ (P.arg l' i))
        (MvPolynomial.map (algebraMap κ (MvPolynomial (Fin e) v.integer)) (truncatedSeries P M l'))) z) +
      PV (μ ^ 2) * eval₂ π₀ x Qz := by
    rw [← hk]
    have h := hz
    simp only [eval₂_add, eval₂_mul, eval₂_C, hπ₀C] at h
    exact h
  have hf'' : eval₂ π (Sum.elim (sol π) (P''.seriesValue π (sol π))) ZR = PV μ * eval₂ π₀ x Qz := by
    change eval₂ π x ZR = _
    rw [hπdef, eval₂_evalPoint_map_inclusion v R hR PV _ x ZR, hZR, ← eval₂_map_scaleVariables, ← hZ'2, eval₂_mul, eval₂_C]
    simp [evalPoint, hπ₀]
  show f π₀ = π₀ _ + PV μ * eval₂ π (Sum.elim (sol π) (P''.seriesValue π (sol π))) ZR
  rw [hf0, hz', hf'', map_pow]
  ring

theorem hasOverconvergenceRescaling : HasOverconvergenceRescaling.{u} := hasOverconvergenceRescaling_of_hasCaptureDecomposition hasCaptureDecomposition

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence
