import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.AwaySpecialization
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartGenerators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.DegreeZeroSubring
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.LocalizationLifts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.MonomialGenerators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ParameterUnits
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RegularParameters
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexMonomials
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRegularity
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VariableTypes
universe u

section

open IsLocalRing

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.IsGoodAtPrime {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] {r : ℕ} (𝔓 : Ideal R) [𝔓.IsPrime]
    (𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) : Prop :=
  IsRegularLocalRing (Localization.AtPrime 𝔓) ∧ ∃ (a : Localization.AtPrime 𝔓) (l : Fin r → Localization.AtPrime 𝔓)
    (m : ℕ) (z : Fin m → Localization.AtPrime 𝔓),
    𝔞.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) = Ideal.span {a} ∧ (∀ D, (𝔡 D).map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) = Ideal.span {a ^ d * l D}) ∧
    Ideal.span (Set.range z) = maximalIdeal (Localization.AtPrime 𝔓) ∧ ringKrullDim (Localization.AtPrime 𝔓) = m ∧
    ∃ σ : {D : Fin r // ¬ IsUnit (l D)} → Fin m, Function.Injective σ ∧ ∀ D, Associated (l D.1) (z (σ D))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ne_zero_of_associated_parameters {C : Type u} [CommRing C] [IsRegularLocalRing C] {r m : ℕ} (l : Fin r → C) (z : Fin m → C)
    (hspan : Ideal.span (Set.range z) = maximalIdeal C) (hdim : ringKrullDim C = m)
    (σ : {D : Fin r // ¬ IsUnit (l D)} → Fin m) (hσ : ∀ D, Associated (l D.1) (z (σ D))) (D : Fin r) : l D ≠ 0 := by
  by_cases hu : IsUnit (l D)
  · exact hu.ne_zero
  · intro h0
    have := hσ ⟨D, hu⟩
    rw [h0] at this
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ne_zero_of_regular_parameters z hspan hdim _ (this.eq_zero_iff.1 rfl)

section

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.typeOfXVariable (t : Fin 4) : Fin 4 := if t = 0 then 1 else if t = 1 then 0 else if t = 2 then 3 else 2

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.typeOfYVariable (t : Fin 4) : Fin 4 := if t = 1 then 2 else 1

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexMonomial_typeOfXVariable {C : Type u} [CommRing C] {r : ℕ} (τ : Fin r → Fin 4) (l : Fin r → C) (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexMonomial τ l D (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.typeOfXVariable (τ D)) = Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)) := by
  rcases _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fin_four_cases (τ D) with h | h | h | h <;> simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexMonomial, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.typeOfXVariable, h]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexMonomial_typeOfYVariable {C : Type u} [CommRing C] {r : ℕ} (τ : Fin r → Fin 4) (l : Fin r → C) (D : Fin r)
    (hD : τ D = 1 ∨ τ D = 2) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexMonomial τ l D (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.typeOfYVariable (τ D)) = Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D)) := by
  rcases hD with h | h <;> simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexMonomial, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.typeOfYVariable, h]

end

section
set_option synthInstance.maxHeartbeats 400000

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isRegularLocalRing_of_embedding_into_chartLocalization {A : Type u} [CommRing A] {r : ℕ} (𝔟 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d α β : ℕ)
    (hα : 1 ≤ α) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d) IS) {n n' : ℕ}
    {m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {f s : A}
    (τ : Fin r → Fin 4) (g : Fin r → A) (hg : ∀ D, g D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 (𝔡 D) d (τ D))
    (hy : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s ∈ Q.piece (0, 1))
    {R : Type u} [CommRing R] [Algebra A R] (ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) (hι : Function.Injective ι)
    (hRf : ∀ c ∈ 𝔟 ^ α, ∃ t : R, ι t * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) f ^ α = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) c)
    (hGood : ∀ (𝔓 : Ideal R) [𝔓.IsPrime], algebraMap A R s ∉ 𝔓 → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.IsGoodAtPrime 𝔓 𝔞 𝔡 d)
    (hVert : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRingRegularity.{u})
    {E : Type u} [CommRing E] (jE : E →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) (hjE : Function.Injective jE)
    (lam : R →+* E) (hlam : ∀ t, jE (lam t) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) (ι t))
    (sInv : E) (hsInv : jE sInv * algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s) = 1)
    (hratio : ∀ D i x, x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 (𝔡 D) d i → ∃ e : E, jE e = algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s (Function.update τ D i) (Function.update g D x)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s)
    (u uinv : E) (hu : jE u = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartUnitValue n n' m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) (huinv : u * uinv = 1)
    (hstr : ∀ e : E, ∃ k : ℕ, ∃ x ∈ Q.piece (k • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductDegree n n'), jE e * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartUnitValue n n' m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s ^ k =
      algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _ x * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s ^ ((k • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductDegree n n').1 + (k • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductDegree n n').2))
    (P : Ideal E) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  classical
  let 𝔓 : Ideal R := P.comap lam
  have hsE : IsUnit (lam (algebraMap A R s)) := by
    refine isUnit_iff_exists_inv.2 ⟨sInv, hjE ?_⟩
    rw [map_mul, hlam, AlgHom.commutes, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway_algebraMap, map_one, mul_comm]; exact hsInv
  have hsP : algebraMap A R s ∉ 𝔓 := fun h =>
    (Ideal.IsPrime.ne_top (inferInstance : P.IsPrime)) (Ideal.eq_top_of_isUnit_mem P h hsE)
  have hG := hGood 𝔓 hsP
  haveI := hG.1
  obtain ⟨a, l, m, zc, h𝔞, h𝔡, hspan, hdim, σ, hσ, hass⟩ := hG.2
  have hl : ∀ D, l D ≠ 0 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ne_zero_of_associated_parameters l zc hspan hdim σ hass
  have hW : ∀ t : R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) (ι t) = 0 → t ∈ 𝔓 := fun t ht => by
    show lam t ∈ P
    rw [show lam t = 0 from hjE (by rw [hlam, ht, map_zero])]; exact P.zero_mem
  let ΘE : E →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime 𝔓 r := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW).comp jE
  have hker : ∀ e, ΘE e = 0 → ∃ s', s' ∉ P ∧ s' * e = 0 := by
    intro e he
    obtain ⟨t, ht, h0⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_of_awaySpecialization_eq_zero f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW he
    exact ⟨lam t, ht, hjE (by rw [map_mul, hlam, map_zero]; exact h0)⟩
  have hsU : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A s) := IsLocalization.map_units (Localization.AtPrime 𝔓)
    (⟨algebraMap A R s, hsP⟩ : 𝔓.primeCompl)
  let cE : Localization.AtPrime 𝔓 →+* Localization.AtPrime P := Localization.localRingHom 𝔓 P lam rfl
  have hcE : (maximalIdeal (Localization.AtPrime P)).comap cE = maximalIdeal (Localization.AtPrime 𝔓) :=
    IsLocalRing.maximalIdeal_comap cE
  have hc : ∀ c, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker (cE c) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions c := by
    have : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker).comp cE = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions := by
      refine IsLocalization.ringHom_ext 𝔓.primeCompl (RingHom.ext fun t => ?_)
      rw [RingHom.comp_apply, RingHom.comp_apply, Localization.localRingHom_to_map, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift_algebraMap]
      show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (jE (lam t)) = _
      rw [hlam]
      exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW t
    exact fun c => congrArg (fun φ => φ c) this
  have hV : ∀ D i, ∃ ρ : Localization.AtPrime P, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker ρ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D =
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (a ^ (2 * d) * l D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType i) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedVariable 𝔓 D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType i := by
    intro D i
    refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_witness_of_mem_map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) cE (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker) _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions hc (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedVariable 𝔓 D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType i)
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 (𝔡 D) d i) (fun x hx => ?_) _ ?_
    · obtain ⟨e, he⟩ := hratio D i x hx
      refine ⟨algebraMap E _ e, ?_⟩
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift_algebraMap]
      show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (jE e) * _ = _
      rw [he]
      exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_update_mul_eq hα hι hW D i x
    · rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.map_idealOfType (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) 𝔞 (𝔡 D) d a (l D) h𝔞 (h𝔡 D) i]
      exact Ideal.mem_span_singleton_self _
  have hφne : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D ≠ 0 := by
    intro D h0
    apply _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_chartGenerator_ne_zero hα hι hW (m₁ := m₁) (m₂ := m₂)
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_chartGenerator hα hι hW, Finset.prod_eq_zero (f := fun D => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D) (Finset.mem_univ D) h0, mul_zero]
  have hcD : ∀ D, ∃ c : (Localization.AtPrime 𝔓)ˣ,
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (g D) = a ^ (2 * d) * l D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D) * c := by
    intro D
    have hmem : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (g D) ∈ Ideal.span {a ^ (2 * d) * l D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D)} := by
      rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.map_idealOfType (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A) 𝔞 (𝔡 D) d a (l D) h𝔞 (h𝔡 D)]; exact Ideal.mem_map_of_mem _ (hg D)
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 hmem
    obtain ⟨ρ, hρ⟩ := hV D (τ D)
    have hφ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions c * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (a ^ (2 * d) * l D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedVariable 𝔓 D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType (τ D)) := by
      show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (g D)) * _ = _
      rw [← hc', map_mul, mul_assoc]
    have hne : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (a ^ (2 * d) * l D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedVariable 𝔓 D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType (τ D) ≠ 0 := fun h0 =>
      hφne D (by rw [hφ, h0, mul_zero])
    rw [hφ] at hρ
    have h1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker (ρ * cE c) = 1 := by
      rw [map_mul, hc]
      refine mul_right_cancel₀ hne ?_
      rw [one_mul, mul_assoc]; exact hρ
    have h2 : ρ * cE c = 1 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift_injective P ΘE hker (by rw [h1, map_one])
    have hcu : IsUnit c := by
      by_contra hcn
      have hcm : c ∈ maximalIdeal (Localization.AtPrime 𝔓) := (mem_maximalIdeal _).2 hcn
      rw [← hcE] at hcm
      exact (mem_maximalIdeal _).1 hcm (isUnit_of_mul_isUnit_right (h2 ▸ isUnit_one))
    exact ⟨hcu.unit, by rw [← hc', mul_comm]; rfl⟩
  choose cD hcD' using hcD
  choose ρ hρ using hV
  have hLX : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (l D) ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedVariable 𝔓 D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType (τ D) ≠ 0 := fun D =>
    mul_ne_zero (pow_ne_zero _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constant_parameter_ne_zero l hl D)) (pow_ne_zero _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variable_ne_zero D))
  have key : ∀ D i, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker (ρ D i) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions ((cD D : (Localization.AtPrime 𝔓)ˣ) : Localization.AtPrime 𝔓) *
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (l D) ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedVariable 𝔓 D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType (τ D)) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (l D) ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType i * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedVariable 𝔓 D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType i := by
    intro D i
    have h1 := hρ D i
    have hφ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (a ^ (2 * d)) * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (l D) ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterExponentOfType (τ D) *
        _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions ((cD D : (Localization.AtPrime 𝔓)ˣ) : Localization.AtPrime 𝔓) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedVariable 𝔓 D ^ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exponentOfType (τ D)) := by
      show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (g D)) * _ = _
      rw [hcD' D]; simp only [map_mul, map_pow]; ring
    rw [hφ] at h1
    have hA : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (a ^ (2 * d)) ≠ 0 := fun h0 => hφne D (by rw [hφ, h0, zero_mul])
    refine mul_left_cancel₀ hA ?_
    rw [map_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (C := Localization.AtPrime 𝔓) (r := r)) (a ^ (2 * d)), map_pow _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (l D)] at h1
    linear_combination h1
  let ξ : Fin r → Localization.AtPrime P := fun D => ρ D (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.typeOfXVariable (τ D)) * cE (cD D)
  let η : Fin r → Localization.AtPrime P := fun D =>
    if τ D = 1 ∨ τ D = 2 then ρ D (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.typeOfYVariable (τ D)) * cE (cD D) else 0
  have hξ : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker (ξ D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D))) := by
    intro D
    show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker (ρ D (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.typeOfXVariable (τ D)) * cE (cD D)) = _
    rw [map_mul, hc]
    have h2 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_vertexMonomial_mul τ l hl D (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.typeOfXVariable (τ D))
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexMonomial_typeOfXVariable] at h2
    exact mul_right_cancel₀ (hLX D) ((key D _).trans h2.symm)
  have hη : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker (η D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D))) := by
    intro D
    by_cases hD : τ D = 1 ∨ τ D = 2
    · show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker (if τ D = 1 ∨ τ D = 2 then ρ D (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.typeOfYVariable (τ D)) * cE (cD D) else 0) = _
      rw [if_pos hD, map_mul, hc]
      have h2 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_vertexMonomial_mul τ l hl D (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.typeOfYVariable (τ D))
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexMonomial_typeOfYVariable τ l D hD] at h2
      exact mul_right_cancel₀ (hLX D) ((key D _).trans h2.symm)
    · show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker (if τ D = 1 ∨ τ D = 2 then ρ D (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.typeOfYVariable (τ D)) * cE (cD D) else 0) = _
      rw [if_neg hD, map_zero, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.yVariable_eq_zero_of_not_mem τ l (fun h => hD (Finset.mem_filter.1 h).2), map_zero]
  have huU : IsUnit u := isUnit_of_mul_isUnit_left (huinv ▸ isUnit_one)
  have hu' : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).IsIntegralElem (ΘE u) := by
    show (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).IsIntegralElem (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (jE u))
    rw [hu]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isIntegralElem_awaySpecialization_of_mem hα hι hW l hl a 𝔟 𝔞 IS 𝔡 d h𝔞 h𝔡 cD hcD' hsU hRf hQ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProduct_mem Q h₁ h₂ hy)
  have hstruct : ∀ e : E, ∃ (k : ℕ) (w : E), e * u ^ k = w ∧ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).IsIntegralElem (ΘE w) := by
    intro e
    obtain ⟨k, x, hx, heq⟩ := hstr e
    refine ⟨k, e * u ^ k, rfl, ?_⟩
    show (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).IsIntegralElem (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (jE (e * u ^ k)))
    rw [map_mul, map_pow, hu, heq]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isIntegralElem_awaySpecialization_of_mem hα hι hW l hl a 𝔟 𝔞 IS 𝔡 d h𝔞 h𝔡 cD hcD' hsU hRf hQ hx
  exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isRegularLocalRing_of_vertexRing_regular P τ l hl ΘE hker cE hcE hc ξ η hξ hη u huU hu' hstruct
    (fun P' _ hP' => hVert (Localization.AtPrime 𝔓) l m zc hspan hdim ⟨σ, hσ, hass⟩ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ) P' hP')

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VariableTypes
