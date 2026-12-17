import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartGenerators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.DegreeZeroSubring
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.MonomialGenerators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ParameterUnits
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexMonomials
universe u

section

section
set_option synthInstance.maxHeartbeats 400000
variable {A : Type u} [CommRing A] {r : ℕ} {α β : ℕ} {m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {f s : A} {τ : Fin r → Fin 4} {g : Fin r → A}
  {R : Type u} [CommRing R] [Algebra A R] {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} {𝔓 : Ideal R} [𝔓.IsPrime]
  [IsDomain (Localization.AtPrime 𝔓)]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedVariable (𝔓 : Ideal R) [𝔓.IsPrime] (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r :=
  algebraMap (MvPolynomial (Fin r) (Localization.AtPrime 𝔓)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r) (MvPolynomial.X D)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial (𝔓 : Ideal R) [𝔓.IsPrime] (x : A) (i : Fin 4) (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A x) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedVariable 𝔓 D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType i

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_monomialGenerator (hα : 1 ≤ α) (hι : Function.Injective ι)
    (hW : ∀ t : R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) (ι t) = 0 → t ∈ 𝔓) (τ' : Fin r → Fin 4) (g' : Fin r → A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ' g')) =
      ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g' D) (τ' D) D := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator, map_prod, map_prod]
  refine Finset.prod_congr rfl fun D _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_algebraMap_base, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_variable]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_chartGenerator (hα : 1 ≤ α) (hι : Function.Injective ι)
    (hW : ∀ t : R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) (ι t) = 0 → t ∈ 𝔓) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g)) =
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ α * s ^ β)) * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D := by
  have e : algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) =
      algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α * s ^ β)) * algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ g) :=
    map_mul _ _ _
  rw [e, map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_algebraMap_base, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_monomialGenerator hα hι hW]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_chartGenerator_ne_zero (hα : 1 ≤ α) (hι : Function.Injective ι)
    (hW : ∀ t : R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) (ι t) = 0 → t ∈ 𝔓) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g)) ≠ 0 := by
  intro h
  have h1 := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator_mul_generator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s)
  rw [map_mul, h, mul_zero, map_one] at h1
  exact zero_ne_one h1

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_ratio_mul (hα : 1 ≤ α) (hι : Function.Injective ι)
    (hW : ∀ t : R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) (ι t) = 0 → t ∈ 𝔓) (c₀ : A) (τ' : Fin r → Fin 4)
    (g' : Fin r → A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c₀ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ' g') *
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ α * s ^ β)) * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D) =
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A c₀) * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g' D) (τ' D) D := by
  have hz1 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator_mul_generator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s
  set Y := algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c₀ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ' g') with hY
  have e1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (Y * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) *
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g)) =
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW Y := by
    rw [← map_mul, mul_assoc Y, hz1, mul_one]
  rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_chartGenerator hα hι hW, e1, hY, map_mul, map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_algebraMap_base, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_monomialGenerator hα hι hW]

end

section
open Polynomial in
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isIntegralElem_of_monic_relation {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {y : S} (n : ℕ) (b : ℕ → R)
    (he : y ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), φ (b (i + 1)) * y ^ (n - i) = 0) : φ.IsIntegralElem y := by
  refine ⟨X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), C (b (i + 1)) * X ^ (n - i), ?_, ?_⟩
  · apply monic_X_pow_add
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : n - i < n + 1))
  · rw [eval₂_add, eval₂_finsetSum, eval₂_X_pow]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
    exact he

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (i : Fin 4) : ℕ := if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 1 else 2

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.map_idealOfType {A C : Type u} [CommRing A] [CommRing C] (φ : A →+* C) (𝔞 𝔡 : Ideal A) (d : ℕ) (a l : C)
    (h𝔞 : 𝔞.map φ = Ideal.span {a}) (h𝔡 : 𝔡.map φ = Ideal.span {a ^ d * l}) (i : Fin 4) :
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 𝔡 d i).map φ = Ideal.span {a ^ (2 * d) * l ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType i} := by
  rcases _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fin_four_cases i with h | h | h | h <;> subst h
  · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType, if_true, pow_zero, mul_one]
    rw [Ideal.map_pow, h𝔞, Ideal.span_singleton_pow]
  · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType, Fin.reduceEq, if_true, if_false, pow_zero, mul_one]
    rw [Ideal.map_pow, h𝔞, Ideal.span_singleton_pow]
  · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType, Fin.reduceEq, if_true, if_false, pow_one]
    rw [Ideal.map_mul, Ideal.map_pow, h𝔞, h𝔡, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
    congr 1; ring
  · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType, Fin.reduceEq, if_true, if_false]
    rw [Ideal.map_pow, h𝔡, Ideal.span_singleton_pow]
    congr 1; ring

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_witness_of_mem_map {A C EP F : Type u} [CommRing A] [CommRing C] [CommRing EP] [CommRing F]
    (φ : A →+* C) (cE : C →+* EP) (θ : EP →+* F) (cF' : C →+* F) (hc : ∀ c, θ (cE c) = cF' c) (u v : F)
    (I : Ideal A) (hI : ∀ x ∈ I, ∃ ρ : EP, θ ρ * u = cF' (φ x) * v) :
    ∀ c ∈ I.map φ, ∃ ρ : EP, θ ρ * u = cF' c * v := by
  intro c hc'
  rw [Ideal.map] at hc'
  induction hc' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact hI y hy
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ρ₁, h₁⟩ := hx
    obtain ⟨ρ₂, h₂⟩ := hy
    exact ⟨ρ₁ + ρ₂, by rw [map_add, add_mul, h₁, h₂, map_add, add_mul]⟩
  | smul a x _ hx =>
    obtain ⟨ρ, h⟩ := hx
    exact ⟨cE a * ρ, by rw [map_mul, hc, mul_assoc, h, smul_eq_mul, map_mul, mul_assoc]⟩

end

section
set_option synthInstance.maxHeartbeats 400000
variable {C : Type u} [CommRing C] [IsDomain C] {r : ℕ} (τ : Fin r → Fin 4) (l : Fin r → C)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexMonomial (D : Fin r) (i' : Fin 4) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ) :=
  if τ D = 0 then (if i' = 0 then 1 else if i' = 1 then Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D))
      else if i' = 2 then algebraMap C _ (l D) * Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)) ^ 3
      else algebraMap C _ (l D) ^ 2 * Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)) ^ 4)
  else if τ D = 1 then (if i' = 0 then Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)) else if i' = 1 then 1
      else if i' = 2 then Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D))
      else Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D)) ^ 2 * Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)))
  else if τ D = 2 then (if i' = 0 then Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)) *
        Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D)) ^ 2
      else if i' = 1 then Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D)) else if i' = 2 then 1
      else Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)))
  else (if i' = 0 then algebraMap C _ (l D) ^ 2 * Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)) ^ 4
      else if i' = 1 then algebraMap C _ (l D) * Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)) ^ 3
      else if i' = 2 then Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)) else 1)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_vertexMonomial_mul (hl : ∀ D, l D ≠ 0) (D : Fin r) (i' : Fin 4) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexMonomial τ l D i') * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (l D) ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D) *
      algebraMap (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) (MvPolynomial.X D) ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType (τ D)) =
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (l D) ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType i' * algebraMap (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) (MvPolynomial.X D) ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType i' := by
  have hX := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variable_ne_zero (C := C) (r := r) D
  have hL := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constant_parameter_ne_zero l hl D
  have eX : ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableUnit (C := C) (r := r) D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) =
      algebraMap (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) (MvPolynomial.X D) := by rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableUnit, Units.val_mk0]
  have eL : ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterUnit l hl D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (l D) := by rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterUnit, Units.val_mk0]
  rcases _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fin_four_cases (τ D) with h | h | h | h <;> rcases _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fin_four_cases i' with h' | h' | h' | h' <;>
    simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexMonomial, h, h', Fin.reduceEq, if_true, if_false, map_mul, map_pow, map_one, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_xVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_yVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue,
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, eX, eL] <;>
    field_simp <;> ring

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexMonomials
