import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence

variable {K : Type u} [Field K]

noncomputable def spanSmallConstants (v : Valuation K ℝ≥0) (R : Subring K) (e : ℕ) : Ideal (MvPolynomial (Fin e) R) :=
  Ideal.span {p | ∃ r : R, v (r : K) < 1 ∧ p = C r}

noncomputable def evalPoint {F : Type u} [NormedField F] {R : Type u} [CommRing R] {e : ℕ} (Q : R →+* F)
    (s : Fin e → F) : MvPolynomial (Fin e) R →+* F :=
  eval₂Hom Q s

def IsGaussPoint {F : Type u} [NormedField F] {R : Type u} [CommRing R] {e : ℕ} (Q : R →+* F) (s : Fin e → F) :
    Prop :=
  (∀ i, ‖s i‖ ≤ 1) ∧ ∀ (p : MvPolynomial (Fin e) R) d, ‖Q (p.coeff d)‖ ≤ ‖evalPoint Q s p‖

theorem toSubring_le_integer_of_valuation_eq_one (v : Valuation K ℝ≥0) (κ : Subfield K) (hκ : ∀ c ∈ κ, c ≠ 0 → v c = 1) :
    κ.toSubring ≤ v.integer := fun c hc => by
  by_cases h0 : c = 0
  · subst h0; exact v.integer.zero_mem
  · exact (hκ c hc h0).le

noncomputable abbrev algebraSubfieldMvPolynomial (κ : Subfield K) (R : Subring K) (h : κ.toSubring ≤ R) (e : ℕ) :
    Algebra κ (MvPolynomial (Fin e) R) :=
  ((MvPolynomial.C : R →+* MvPolynomial (Fin e) R).comp (Subring.inclusion h)).toAlgebra

def IsRepresentableModOn {F : Type u} [NormedField F] (κ : Subfield K) (R : Subring K) (h : κ.toSubring ≤ R) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) R)) (f : (MvPolynomial (Fin e) R →+* F) → F) (a₀ : MvPolynomial (Fin e) R) :
    Prop :=
  @IsPresentedFunctionWithResidue κ _ (MvPolynomial (Fin e) R) _ (algebraSubfieldMvPolynomial κ R h e) I F _ f a₀

def HasOverconvergenceRescaling : Prop := ∀ (K : Type u) [Field K] (v : Valuation K ℝ≥0) (κ : Subfield K)
  (hκ : ∀ c ∈ κ, c ≠ 0 → v c = 1) (F : Type u) [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (e : ℕ)
  (f : (MvPolynomial (Fin e) v.integer →+* F) → F),
  (∃ a₀, IsRepresentableModOn κ v.integer (toSubring_le_integer_of_valuation_eq_one v κ hκ) (spanSmallConstants v v.integer e) f a₀) →
  ∀ (P₀ : v.integer →+* F) (s₀ : Fin e → F) (θ : ℝ≥0) (ϖ : v.integer),
  (∀ r : v.integer, ‖P₀ r‖₊ = v (r : K)) → IsGaussPoint P₀ s₀ → ‖f (evalPoint P₀ s₀)‖₊ ≤ θ → θ < v (ϖ : K) →
  (∃ r : K, r ≠ 0 ∧ v r < 1) →
  ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : v.integer, ρ < v (ν : K) → ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
    ∀ (R : Subring K) (hR : R ≤ v.integer) (hκR : κ.toSubring ≤ R), (↑S : Set K) ⊆ R →
      ∃ f' : (MvPolynomial (Fin e) R →+* F) → F, IsRepresentableModOn κ R hκR (spanSmallConstants v R e) f' 0 ∧
        ∀ (P : v.integer →+* F) (s : Fin e → F), (∀ r : v.integer, ‖P r‖₊ = v (r : K)) → (∀ i, ‖s i‖ ≤ 1) →
          f (evalPoint P s) = P ϖ * f' (evalPoint (P.comp (Subring.inclusion hR)) fun i => P ν * s i)

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence

section
variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A]

theorem aeval_eq_eval {σ : Type*} (x : σ → A) (p : MvPolynomial σ A) : aeval x p = eval x p := rfl

theorem eval_mem_of_coeff_mem {σ : Type*} (I : Ideal A) (p : MvPolynomial σ A) (hp : ∀ d, p.coeff d ∈ I)
    (x : σ → A) : eval x p ∈ I := by
  rw [MvPolynomial.eval_eq]
  exact Ideal.sum_mem _ fun d _ => I.mul_mem_right _ (hp d)

theorem coeff_pderiv_mem {σ : Type*} (I : Ideal A) (p : MvPolynomial σ A) (hp : ∀ d, p.coeff d ∈ I)
    (i : σ) : ∀ d, (pderiv i p).coeff d ∈ I := fun d => by
  rw [coeff_pderiv]; exact I.mul_mem_right _ (hp _)

noncomputable def presentationAtZero (I : Ideal A) (m r : ℕ) (n : Fin r → ℕ) (arg : ∀ l, Fin (n l) → Fin m)
    (φ : ∀ l, MvPowerSeries (Fin (n l)) κ) (G : Fin m → MvPolynomial (Fin m ⊕ Fin r) A) (c u : A)
    (hu : u * c = 1) (hG : ∀ j d, (G j - C c * X (Sum.inl j)).coeff d ∈ I) : ImplicitPresentation κ I where
  m := m
  r := r
  n := n
  arg := arg
  φ := φ
  G := G
  y₀ := 0
  harg := fun _ _ => I.zero_mem
  hG := fun j => by
    have h := eval_mem_of_coeff_mem I _ (hG j) (Sum.elim 0 fun l => algebraMap κ A (φ l 0))
    rw [aeval_eq_eval]
    simpa using h
  hJ := by
    classical
    refine ⟨u ^ m, ?_⟩
    set x : Fin m ⊕ Fin r → A := Sum.elim 0 fun l => algebraMap κ A (φ l 0) with hx
    set E := Matrix.of fun (j a : Fin m) =>
      aeval x (pderiv (Sum.inl a) (G j)) +
        ∑ l : Fin r, aeval x (pderiv (Sum.inr l) (G j)) *
          ∑ i : Fin (n l), if arg l i = a then algebraMap κ A (φ l (Finsupp.single i 1)) else 0 with hE
    have hent : ∀ j a, E j a - Matrix.diagonal (fun _ : Fin m => c) j a ∈ I := by
      intro j a
      have hD := fun v => eval_mem_of_coeff_mem I _ (coeff_pderiv_mem I _ (hG j) v) x
      have h1 : aeval x (pderiv (Sum.inl a) (G j)) - Matrix.diagonal (fun _ : Fin m => c) j a ∈ I := by
        have := hD (Sum.inl a)
        rw [map_sub, pderiv_C_mul, pderiv_X] at this
        rw [aeval_eq_eval]
        by_cases hja : j = a
        · subst hja; simpa [Matrix.diagonal_apply] using this
        · have hne : (Sum.inl j : Fin m ⊕ Fin r) ≠ Sum.inl a := fun h => hja (Sum.inl_injective h)
          simpa [Matrix.diagonal_apply, hja, Pi.single_apply, hne] using this
      have h2 : ∀ l, aeval x (pderiv (Sum.inr l) (G j)) ∈ I := fun l => by
        have := hD (Sum.inr l)
        rw [map_sub, pderiv_C_mul, pderiv_X] at this
        rw [aeval_eq_eval]
        simpa [Pi.single_apply] using this
      have : E j a - Matrix.diagonal (fun _ : Fin m => c) j a =
          (aeval x (pderiv (Sum.inl a) (G j)) - Matrix.diagonal (fun _ : Fin m => c) j a) +
          ∑ l : Fin r, aeval x (pderiv (Sum.inr l) (G j)) *
            ∑ i : Fin (n l), if arg l i = a then algebraMap κ A (φ l (Finsupp.single i 1)) else 0 := by
        rw [hE, Matrix.of_apply]; ring
      rw [this]
      exact I.add_mem h1 (Ideal.sum_mem _ fun l _ => I.mul_mem_right _ (h2 l))
    rw [← Ideal.Quotient.eq, map_mul, map_one, RingHom.map_det]
    have hM : (Ideal.Quotient.mk I).mapMatrix E = Matrix.diagonal fun _ => Ideal.Quotient.mk I c := by
      ext j a
      have := Ideal.Quotient.eq.2 (hent j a)
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [this, Matrix.diagonal_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hM, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow, ← mul_pow,
      ← map_mul, hu, map_one, one_pow]

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence
