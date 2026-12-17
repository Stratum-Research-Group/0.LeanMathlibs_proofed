import Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness.DilatationData.Surjectivity
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes MvPolynomial

noncomputable section

namespace DilatationSmoothness

lemma smooth_algebraMap_frameRing {k R : Type u} [Field k] [CommRing R] [Algebra k R] {d : ℕ} (τ : Fin d → R)
    (hτ : @Algebra.Etale (MvPolynomial (Fin d) k) R _ _ (aeval τ).toRingHom.toAlgebra) (r : ℕ) (f : R) :
    (algebraMap k (MatrixCoordinateLocalization R r f)).Smooth := by
  have h1 : (algebraMap k (MvPolynomial (Fin d) k)).Smooth := smooth_algebraMap_mvPolynomial (Fin d)
  have h2 : (aeval (R := k) τ).toRingHom.Smooth := by
    let := (aeval (R := k) τ).toRingHom.toAlgebra
    exact (inferInstance : Algebra.Smooth (MvPolynomial (Fin d) k) R)
  have h3 : (algebraMap R (MvPolynomial (Option (Fin r × Fin r)) R)).Smooth :=
    smooth_algebraMap_mvPolynomial _
  have h4 : (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r f)).Smooth :=
    RingHom.Smooth.holdsForLocalizationAway _ (X none * (Matrix.of fun i j => X (some (i, j))).det * C f)
  have e : algebraMap k (MatrixCoordinateLocalization R r f) =
      (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r f)).comp
        ((algebraMap R (MvPolynomial (Option (Fin r × Fin r)) R)).comp
          ((aeval (R := k) τ).toRingHom.comp (algebraMap k (MvPolynomial (Fin d) k)))) := by
    ext x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
    rw [← IsScalarTower.algebraMap_apply k R (MvPolynomial (Option (Fin r × Fin r)) R),
      ← IsScalarTower.algebraMap_apply k (MvPolynomial (Option (Fin r × Fin r)) R)]
  rw [e]
  exact ((h1.comp h2).comp h3).comp h4

lemma nontrivial_frameRing {R : Type u} [CommRing R] [IsDomain R] (r : ℕ) (f : R) (hf : f ≠ 0) :
    Nontrivial (MatrixCoordinateLocalization R r f) := by
  have hdet : ((Matrix.of fun i j => X (some (i, j))).det : MvPolynomial (Option (Fin r × Fin r)) R) ≠ 0 := by
    intro h0
    apply Matrix.det_mvPolynomialX_ne_zero (Fin r) R
    apply rename_injective (σ := Fin r × Fin r) some (Option.some_injective _)
    rw [map_zero, AlgHom.map_det]
    convert h0 using 2
    ext i j
    simp [Matrix.mvPolynomialX]
  have hx : (X none * (Matrix.of fun i j => X (some (i, j))).det * C f :
      MvPolynomial (Option (Fin r × Fin r)) R) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (X_ne_zero _) hdet) (by simpa using hf)
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  exact inferInstance

end DilatationSmoothness

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

abbrev toDilatationData : DilatationSmoothness.DilatationData k (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) where
  numBaseVars := S.L
  numFiberVars := S.jetData.rank
  exponent := S.M
  baseMap := S.coefficientMap
  definingIdeal := S.quotientIdealI
  baseMap_eq_zero_of_mem := by
    obtain ⟨-, -, -, -, -, -, -, ⟨hker, -⟩, -⟩ := S.quotient
    exact hker

lemma frameDenominator_ne_zero : S.f ≠ 0 := by
  exact S.quotient.1

lemma smooth_dilatationBase : ∀ h ∈ S.quotientIdealA, Algebra.Smooth k (S.toDilatationData.BaseChart h) := by
  intro h hh
  exact S.quotient.2.2.2.2.1 h hh

lemma smooth_dilatationBaseMap : ∀ h ∈ S.quotientIdealA, (S.toDilatationData.baseToFiber h).Smooth := by
  intro h hh
  have hsm := S.quotient.2.2.2.2.2.2.2.1.choose_spec h hh
  unfold DilatationSmoothness.DilatationData.baseToFiber DilatationSmoothness.DilatationData.coordinateQuotientHom
  exact hsm

lemma jetFrameRing_comap_surjective : ∀ h ∈ S.quotientIdealA, ∀ P : PrimeSpectrum (MvPolynomial (Fin S.L) k), S.quotientIdealI ≤ P.asIdeal →
    h ∉ P.asIdeal → ∃ Q : PrimeSpectrum (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f),
      PrimeSpectrum.comap S.coefficientMap.toRingHom Q = P := by
  intro h hh P hI hP
  obtain ⟨-, -, -, -, -, -, -, -, hsurj, -⟩ := S.quotient
  exact hsurj P hI fun hle => hP (hle hh)

lemma smooth_jetFrameRing_algebraMap : (algebraMap k (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f)).Smooth := by
  exact DilatationSmoothness.smooth_algebraMap_frameRing S.etaleCoordinates S.etaleCoordinates_etale S.jetData.rank S.f

instance nontrivial_jetFrameRing : Nontrivial (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) :=
  DilatationSmoothness.nontrivial_frameRing (R := powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f S.frameDenominator_ne_zero

theorem exists_smooth_chart_on_dilatation : ∀ h ∈ S.quotientIdealA, ∃ φ : MvPolynomial (Fin S.jetData.rank) (S.chartDilatation h) →+*
      Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)),
    (∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p)) ∧
    (∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j)))) ∧
    φ.Smooth ∧ Function.Surjective (PrimeSpectrum.comap φ) := by
  intro h hh
  refine ⟨S.toDilatationData.chartMap h, fun p => S.toDilatationData.chartMap_C h p,
    fun j => S.toDilatationData.chartMap_X h j, ?_, ?_⟩
  · exact S.toDilatationData.chartMap_smooth S.smooth_jetFrameRing_algebraMap h (S.smooth_dilatationBaseMap h hh)
  · exact S.toDilatationData.chartMap_comap_surjective h (S.smooth_dilatationBase h hh)
      (S.jetFrameRing_comap_surjective h hh)

theorem smoothChartsExist_of_parameter
    (hT : ∃ φ : MvPolynomial (Fin S.jetData.rank) (Localization.Away S.parameterVariable) →+*
        Localization.Away (MvPolynomial.X none : S.ParameterRing),
      (∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap S.ParameterPolynomialRing _ p)) = algebraMap S.ParameterRing _ (S.parameterSubstitution p)) ∧
      (∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j)))) ∧
      φ.Smooth ∧ Function.Surjective (PrimeSpectrum.comap φ)) : S.SmoothChartsExist := by
  exact And.intro S.exists_smooth_chart_on_dilatation hT

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
