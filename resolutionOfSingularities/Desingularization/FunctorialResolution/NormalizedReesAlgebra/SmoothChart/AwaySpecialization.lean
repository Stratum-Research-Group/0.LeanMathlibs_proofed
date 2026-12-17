import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartGenerators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.DegreeZeroSubring
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.MonomialGenerators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ParameterUnits
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexMonomials
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.AwaySpecialization
universe u

section

section
set_option synthInstance.maxHeartbeats 400000
variable {A : Type u} [CommRing A] {r : ℕ} {α β : ℕ} {m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {f s : A} {τ : Fin r → Fin 4} {g : Fin r → A}
  {R : Type u} [CommRing R] [Algebra A R] {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} {𝔓 : Ideal R} [𝔓.IsPrime]
  [IsDomain (Localization.AtPrime 𝔓)]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_ratio_mem_vertexRange (l : Fin r → Localization.AtPrime 𝔓) (hl : ∀ D, l D ≠ 0) (a : Localization.AtPrime 𝔓)
    (𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ)
    (h𝔞 : 𝔞.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) = Ideal.span {a}) (h𝔡 : ∀ D, (𝔡 D).map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) = Ideal.span {a ^ d * l D})
    (cD : Fin r → (Localization.AtPrime 𝔓)ˣ)
    (hcD : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (g D) = a ^ (2 * d) * l D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D) * cD D) (D : Fin r) (i : Fin 4) (x : A)
    (hx : x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 (𝔡 D) d i) :
    ∃ b ∈ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).range, b * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 x i D := by
  have hmap := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.map_idealOfType (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) 𝔞 (𝔡 D) d a (l D) h𝔞 (h𝔡 D) i
  have hx' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A x ∈ Ideal.span {a ^ (2 * d) * l D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType i} := hmap ▸ Ideal.mem_map_of_mem _ hx
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.1 hx'
  refine ⟨_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (c' * ↑(cD D)⁻¹) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexMonomial τ l D i), ?_, ?_⟩
  · rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_algebraMap τ l hl, ← map_mul]; exact ⟨_, rfl⟩
  · have hM := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_vertexMonomial_mul τ l hl D i
    simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedVariable]
    rw [hcD D, ← hc']
    have hu : ((cD D : (Localization.AtPrime 𝔓)ˣ) : Localization.AtPrime 𝔓) * ↑(cD D)⁻¹ = 1 := Units.mul_inv _
    have ecF : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions : Localization.AtPrime 𝔓 →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions (Localization.AtPrime 𝔓) r) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r := rfl
    have hu' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (((cD D : (Localization.AtPrime 𝔓)ˣ) : Localization.AtPrime 𝔓)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (↑(cD D)⁻¹) = 1 := by
      rw [← map_mul, hu, map_one]
    simp only [map_mul, map_pow, ecF] at hM ⊢
    linear_combination (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r c' * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r a ^ (2 * d) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexMonomial τ l D i) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (l D) ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D) *
      algebraMap (MvPolynomial (Fin r) (Localization.AtPrime 𝔓)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r) (MvPolynomial.X D) ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType (τ D)) * hu' +
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r c' * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r a ^ (2 * d)) * hM

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A : Type u} [CommRing A] {r : ℕ} {α β : ℕ} {m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {f s : A} {τ : Fin r → Fin 4} {g : Fin r → A}
  {R : Type u} [CommRing R] [Algebra A R] {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} {𝔓 : Ideal R} [𝔓.IsPrime]
  [IsDomain (Localization.AtPrime 𝔓)]

set_option maxHeartbeats 800000 in
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_generatorTerm_mem_range (hα : 1 ≤ α) (hι : Function.Injective ι)
    (hW : ∀ t : R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) (ι t) = 0 → t ∈ 𝔓)
    (l : Fin r → Localization.AtPrime 𝔓) (hl : ∀ D, l D ≠ 0) (a : Localization.AtPrime 𝔓)
    (𝔟 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ)
    (h𝔞 : 𝔞.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) = Ideal.span {a}) (h𝔡 : ∀ D, (𝔡 D).map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) = Ideal.span {a ^ d * l D})
    (cD : Fin r → (Localization.AtPrime 𝔓)ˣ)
    (hcD : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (g D) = a ^ (2 * d) * l D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D) * cD D) (hsU : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A s))
    (hRf : ∀ c ∈ 𝔟 ^ α, ∃ t : R, ι t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) f ^ α = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) c)
    {c₀ : A} (hc₀ : c₀ ∈ 𝔟 ^ α * IS ^ β) (τ' : Fin r → Fin 4) (g' : Fin r → A)
    (hg' : ∀ D, g' D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 (𝔡 D) d (τ' D)) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c₀ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ' g') *
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) ∈ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).range := by
  have hR := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_ratio_mul hα hι hW c₀ τ' g'
  have hc₀' : c₀ ∈ 𝔟 ^ α := Ideal.mul_le_left (I := 𝔟 ^ α) (J := IS ^ β) hc₀
  obtain ⟨t, ht⟩ := hRf c₀ hc₀'
  have htR : t * algebraMap A R (f ^ α) = algebraMap A R c₀ := hι (by
    rw [map_mul, AlgHom.commutes, AlgHom.commutes, map_pow]; exact ht)
  have hC : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A c₀ = algebraMap R (Localization.AtPrime 𝔓) t * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ α) := by
    show algebraMap R _ (algebraMap A R c₀) = _
    rw [← htR, map_mul]; rfl
  set b0 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions (Localization.AtPrime 𝔓) r :=
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (algebraMap R (Localization.AtPrime 𝔓) t * ((hsU.unit⁻¹ : (Localization.AtPrime 𝔓)ˣ) : _) ^ β) with hb0d
  have hb0 : b0 ∈ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).range := ⟨algebraMap _ _ _, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_algebraMap τ l hl _⟩
  have hsu : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A s * ((hsU.unit⁻¹ : (Localization.AtPrime 𝔓)ˣ) : _) = 1 := hsU.mul_val_inv
  have hb0e : b0 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ α * s ^ β)) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A c₀) := by
    rw [hb0d, hC, ← map_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (C := Localization.AtPrime 𝔓) (r := r))]
    show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r _ = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r _
    congr 1
    rw [map_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) (f ^ α), map_pow (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) s]
    rw [show algebraMap R (Localization.AtPrime 𝔓) t * ((hsU.unit⁻¹ : (Localization.AtPrime 𝔓)ˣ) : _) ^ β *
        (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ α) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A s ^ β) = algebraMap R (Localization.AtPrime 𝔓) t * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ α) *
        (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A s * ((hsU.unit⁻¹ : (Localization.AtPrime 𝔓)ˣ) : _)) ^ β by ring, hsu, one_pow, mul_one]
  choose b hbB hbe using fun D => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_ratio_mem_vertexRange (g := g) (τ := τ) l hl a 𝔞 𝔡 d h𝔞 h𝔡 cD hcD D (τ' D) (g' D) (hg' D)
  have hprod : (∏ D, b D) * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D = ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g' D) (τ' D) D := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun D _ => hbe D
  have hne : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ α * s ^ β)) * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D ≠ 0 := by
    rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_chartGenerator hα hι hW]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_chartGenerator_ne_zero hα hι hW
  have hΘ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c₀ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator τ' g') *
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) = b0 * ∏ D, b D := by
    refine mul_right_cancel₀ hne ?_
    rw [hR]
    calc _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A c₀) * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g' D) (τ' D) D =
        (b0 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ α * s ^ β))) * ((∏ D, b D) * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D) := by
          rw [hb0e, hprod]
      _ = b0 * (∏ D, b D) * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ α * s ^ β)) * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D) := by ring
  rw [hΘ]
  exact mul_mem hb0 (prod_mem fun D _ => hbB D)

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A : Type u} [CommRing A] {r : ℕ} {α β : ℕ} {m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {f s : A} {τ : Fin r → Fin 4} {g : Fin r → A}
  {R : Type u} [CommRing R] [Algebra A R] {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} {𝔓 : Ideal R} [𝔓.IsPrime]
  [IsDomain (Localization.AtPrime 𝔓)]

set_option maxHeartbeats 800000 in
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_mem_range_of_mem (hα : 1 ≤ α) (hι : Function.Injective ι)
    (hW : ∀ t : R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) (ι t) = 0 → t ∈ 𝔓)
    (l : Fin r → Localization.AtPrime 𝔓) (hl : ∀ D, l D ≠ 0) (a : Localization.AtPrime 𝔓)
    (𝔟 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ)
    (h𝔞 : 𝔞.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) = Ideal.span {a}) (h𝔡 : ∀ D, (𝔡 D).map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) = Ideal.span {a ^ d * l D})
    (cD : Fin r → (Localization.AtPrime 𝔓)ˣ)
    (hcD : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (g D) = a ^ (2 * d) * l D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D) * cD D) (hsU : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A s))
    (hRf : ∀ c ∈ 𝔟 ^ α, ∃ t : R, ι t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) f ^ α = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) c)
    {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hy' : y ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ y * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) ∈
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).range := by
  have hy'' : y ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔟 ^ α * IS ^ β) * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D) d D := hy'
  refine Submodule.mul_induction_on hy'' (fun c' hc' p hp => ?_) (fun x y hx hy => ?_)
  · obtain ⟨c₀, hc₀, rfl⟩ := Submodule.mem_map.1 hc'
    simp only [Algebra.linearMap_apply]
    have hp' := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.prod_weightedFactor_le_span_prod_generatorSet 𝔞 𝔡 d Finset.univ hp
    clear hp
    induction hp' using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨τ', g', hg', rfl⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_monomialGenerator_of_mem_prod 𝔞 𝔡 d hw
      exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_generatorTerm_mem_range hα hι hW l hl a 𝔟 𝔞 IS 𝔡 d h𝔞 h𝔡 cD hcD hsU hRf hc₀ τ' g' hg'
    | zero => rw [mul_zero, map_zero, zero_mul, map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add, map_add, add_mul, map_add]; exact add_mem hx hy
    | smul a' x _ hx =>
      have e : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c₀ * (a' • x) = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a' * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c₀ * x) := by
        rw [Algebra.smul_def]; ring
      have e2 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s)
          (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a' * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c₀ * x)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) =
          _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a')) *
          _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c₀ * x) *
            _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) := by
        rw [← map_mul]; congr 1; rw [map_mul (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s))]; ring
      rw [e, e2, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_algebraMap_base]
      exact mul_mem ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_algebraMap τ l hl (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A a')⟩ hx
  · rw [map_add, add_mul, map_add]; exact add_mem hx hy

set_option maxHeartbeats 800000 in
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_pow_mem_range (hα : 1 ≤ α) (hι : Function.Injective ι)
    (hW : ∀ t : R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) (ι t) = 0 → t ∈ 𝔓)
    (l : Fin r → Localization.AtPrime 𝔓) (hl : ∀ D, l D ≠ 0) (a : Localization.AtPrime 𝔓)
    (𝔟 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ)
    (h𝔞 : 𝔞.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) = Ideal.span {a}) (h𝔡 : ∀ D, (𝔡 D).map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) = Ideal.span {a ^ d * l D})
    (cD : Fin r → (Localization.AtPrime 𝔓)ˣ)
    (hcD : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (g D) = a ^ (2 * d) * l D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D) * cD D) (hsU : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A s))
    (hRf : ∀ c ∈ 𝔟 ^ α, ∃ t : R, ι t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) f ^ α = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) c) (N : ℕ) :
    ∀ y ∈ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d) ^ N,
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ y * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s ^ N) ∈
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).range := by
  induction N with
  | zero =>
    intro y hy'
    rw [pow_zero, Submodule.one_eq_range] at hy'
    obtain ⟨a', rfl⟩ := hy'
    rw [pow_zero, mul_one, Algebra.linearMap_apply, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_algebraMap_base]
    exact ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_algebraMap τ l hl (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A a')⟩
  | succ N ih =>
    intro y hy'
    rw [pow_succ] at hy'
    refine Submodule.mul_induction_on hy' (fun y₁ h₁ y₂ h₂ => ?_) (fun x y hx hy => ?_)
    · have e : algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) (y₁ * y₂) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s ^ (N + 1) =
          (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ y₁ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s ^ N) *
            (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ y₂ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) := by
        rw [map_mul, pow_succ]; ring
      rw [e, map_mul]
      exact mul_mem (ih y₁ h₁) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_mem_range_of_mem hα hι hW l hl a 𝔟 𝔞 IS 𝔡 d h𝔞 h𝔡 cD hcD hsU hRf h₂)
    · rw [map_add, add_mul, map_add]; exact add_mem hx hy

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A : Type u} [CommRing A] {r : ℕ} {α β : ℕ} {m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {f s : A} {τ : Fin r → Fin 4} {g : Fin r → A}
  {R : Type u} [CommRing R] [Algebra A R] {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} {𝔓 : Ideal R} [𝔓.IsPrime]
  [IsDomain (Localization.AtPrime 𝔓)]

set_option maxHeartbeats 800000 in
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isIntegralElem_awaySpecialization_of_mem (hα : 1 ≤ α) (hι : Function.Injective ι)
    (hW : ∀ t : R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) (ι t) = 0 → t ∈ 𝔓)
    (l : Fin r → Localization.AtPrime 𝔓) (hl : ∀ D, l D ≠ 0) (a : Localization.AtPrime 𝔓)
    (𝔟 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ)
    (h𝔞 : 𝔞.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) = Ideal.span {a}) (h𝔡 : ∀ D, (𝔡 D).map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) = Ideal.span {a ^ d * l D})
    (cD : Fin r → (Localization.AtPrime 𝔓)ˣ)
    (hcD : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (g D) = a ^ (2 * d) * l D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D) * cD D) (hsU : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A s))
    (hRf : ∀ c ∈ 𝔟 ^ α, ∃ t : R, ι t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) f ^ α = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) c)
    {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d) IS) {ν : ℕ × ℕ} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (hx : x ∈ Q.piece ν) :
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).IsIntegralElem (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW
      (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ x * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s ^ (ν.1 + ν.2))) := by
  obtain ⟨n, a', ha', he⟩ := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ ν x).1 hx
  set N := ν.1 + ν.2 with hN
  have hle : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d ^ N * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ ν.2 ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d ^ N :=
    (mul_le_mul' le_rfl (pow_le_one' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal_le_one IS) ν.2)).trans (mul_one _).le
  have hcoef : ∀ j, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW
      (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (a' j) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s ^ (N * j)) ∈ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).range := fun j =>
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_pow_mem_range hα hι hW l hl a 𝔟 𝔞 IS 𝔡 d h𝔞 h𝔡 cD hcD hsU hRf (N * j) _
      (by rw [pow_mul]; exact pow_le_pow_left' hle j (ha' j))
  choose b hb using hcoef
  refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isIntegralElem_of_monic_relation (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl) n b ?_
  set Θ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW with hΘ
  set W' := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s
  set ζ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s
  simp only [hb]
  have key : (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) W' x * ζ ^ N) ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
      algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) W' (a' (i + 1)) * ζ ^ (N * (i + 1)) * (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) W' x * ζ ^ N) ^ (n - i) =
      algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) W' (x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), a' (i + 1) * x ^ (n - i)) *
        ζ ^ (N * (n + 1)) := by
    rw [map_add, map_sum, add_mul, Finset.sum_mul]
    congr 1
    · rw [mul_pow, map_pow, ← pow_mul, mul_comm N]
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨k, rfl⟩ : ∃ k, n = i + k := ⟨n - i, by have := Finset.mem_range.1 hi; omega⟩
      rw [show i + k - i = k by omega, map_mul, map_pow, mul_pow, ← pow_mul,
        show N * (i + k + 1) = N * (i + 1) + k * N by ring, pow_add]
      ring
  rw [← map_pow]
  have e2 : ∀ i ∈ Finset.range (n + 1), Θ (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) W' (a' (i + 1)) * ζ ^ (N * (i + 1))) *
      Θ (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) W' x * ζ ^ N) ^ (n - i) = Θ (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) W' (a' (i + 1)) * ζ ^ (N * (i + 1)) *
        (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) W' x * ζ ^ N) ^ (n - i)) := fun i _ => by rw [← map_pow, ← map_mul]
  rw [Finset.sum_congr rfl e2, ← map_sum, ← map_add, key, he, map_zero, zero_mul, map_zero]

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.AwaySpecialization
