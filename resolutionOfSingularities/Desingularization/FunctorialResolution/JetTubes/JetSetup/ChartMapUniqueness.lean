import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalizedCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.SmoothCharts
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

private theorem mvPolynomial_X_mem_nonZeroDivisors {R : Type*} {σ : Type*} [CommRing R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R) ∈ nonZeroDivisors (MvPolynomial σ R) := by
  classical
  refine mem_nonZeroDivisors_iff.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · ext n
    have := congrArg (MvPolynomial.coeff (Finsupp.single i 1 + n)) ha
    rw [MvPolynomial.coeff_X_mul, MvPolynomial.coeff_zero_apply] at this
    simpa using this
  · rw [mul_comm] at ha
    ext n
    have := congrArg (MvPolynomial.coeff (Finsupp.single i 1 + n)) ha
    rw [MvPolynomial.coeff_X_mul, MvPolynomial.coeff_zero_apply] at this
    simpa using this

private theorem chart_map_unique (h : MvPolynomial (Fin S.L) k)
    (φ ψ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (g1 : ∀ p : S.ParameterPolynomialRing, ψ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (h2 : ∀ j, φ (MvPolynomial.X j) = ψ (MvPolynomial.X j)) : φ = ψ := by
  classical
  let ι := algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
  have hloc : φ.comp (MvPolynomial.C.comp ι) = ψ.comp (MvPolynomial.C.comp ι) := by
    apply IsLocalization.ringHom_ext
      (Submonoid.powers (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing))
    ext p
    · simp only [RingHom.comp_apply]
      exact (h1 _).trans (g1 _).symm
    · simp only [RingHom.comp_apply]
      exact (h1 _).trans (g1 _).symm
  have hT : φ.comp (MvPolynomial.C.comp ι)
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable) ∈
      nonZeroDivisors (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) := by
    rw [RingHom.comp_apply, RingHom.comp_apply, h1]
    have hsub : S.parameterSubstitution S.parameterVariable = MvPolynomial.X none := by
      simp [JetSetup.parameterSubstitution, JetSetup.parameterVariable]
    rw [hsub]
    have hX : (MvPolynomial.X none : S.ParameterRing) ∈ nonZeroDivisors S.ParameterRing :=
      mvPolynomial_X_mem_nonZeroDivisors
        (R := MatrixCoordinateLocalization (↥(powerSubalgebra k Q.baseIdeal q)) S.jetData.rank S.f)
        (σ := Option (Fin S.L ⊕ Fin S.jetData.rank)) none
    exact IsLocalization.map_nonZeroDivisors_le
      (Submonoid.powers (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) _ ⟨_, hX, rfl⟩
  have hC : φ.comp MvPolynomial.C = ψ.comp MvPolynomial.C :=
    ((FormalTubes.dilatationUniversalProperty _ _ _ _ _ (φ.comp (MvPolynomial.C.comp ι)) hT).2
      (φ.comp MvPolynomial.C) (ψ.comp MvPolynomial.C) rfl hloc.symm)
  exact MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun hC r) h2

theorem chart_map_unique_extension (h : MvPolynomial (Fin S.L) k) (hh : h ∈ S.quotientIdealA)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (h2 : ∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j)))) :
    φ.Smooth ∧ Function.Surjective (PrimeSpectrum.comap φ) := by
  obtain ⟨ψ, g1, g2, hs, hsurj⟩ := S.exists_smooth_chart_on_dilatation h hh
  obtain rfl : φ = ψ := chart_map_unique S h φ ψ h1 g1 (fun j => (h2 j).trans (g2 j).symm)
  exact ⟨hs, hsurj⟩

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
