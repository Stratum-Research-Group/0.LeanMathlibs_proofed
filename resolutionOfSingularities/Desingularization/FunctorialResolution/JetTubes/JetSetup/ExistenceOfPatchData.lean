import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoveringChoice.CoveringChoices
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

theorem patch_data_exists (Hm : S.AmbientFunctionField → Prop) : S.PatchDataExists Hm := by
  intro T6 hL62 hJJ hGA hGJ hInj H0 H0T hH1 hHb
  have : PerfectField k := S.perfectField
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  classical
  obtain ⟨Hs, hHs, hrad⟩ := hH1
  have hHb' : ∀ h : MvPolynomial (Fin S.L) k, ∃ (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (Bs : Finset (S.DilatationPolynomialRing h)),
      ∀ hx : h ∈ S.quotientIdealA ∧ S.baseEmbedding h ≠ 0 ∧ Hm (S.baseEmbedding h), S.chartParameter h ^ S.innerBound ∈ 𝔞 ∧
        (∀ φ', S.IsCoordinateCompatible h φ' → S.BlowupChartCharacterizesFrameLocus h φ' 𝔞 𝔟) ∧ (Bs : Set (S.DilatationPolynomialRing h)) ⊆ 𝔟 ∧
        (∀ b ∈ Bs, Hm (toField hx.2.1 b)) ∧ 𝔟 ≤ (Ideal.span (Bs : Set (S.DilatationPolynomialRing h))).radical := by
    intro h
    by_cases hx : h ∈ S.quotientIdealA ∧ S.baseEmbedding h ≠ 0 ∧ Hm (S.baseEmbedding h)
    · obtain ⟨𝔞, 𝔟, Bs, p⟩ := hHb h hx.1 hx.2.1 hx.2.2
      exact ⟨𝔞, 𝔟, Bs, fun _ => p⟩
    · exact ⟨⊥, ⊥, ∅, fun hx' => absurd hx' hx⟩
  choose 𝔞F 𝔟F BsF hF using hHb'
  have hsub : ∀ h ∈ Hs.filter (· ≠ 0), h ∈ S.quotientIdealA ∧ S.baseEmbedding h ≠ 0 ∧ Hm (S.baseEmbedding h) := fun h hh =>
    ⟨(hHs h (Finset.mem_filter.1 hh).1).1, embed_ne_zero (Finset.mem_filter.1 hh).2,
      (hHs h (Finset.mem_filter.1 hh).1).2⟩
  have hφ : ∀ h, h ∈ Hs.filter (· ≠ 0) →
      ∃ φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)), S.IsCoordinateCompatible h φ :=
    fun h hh => by
      have e := hL62.1 h (hsub h hh).1
      exact e.elim fun φ hφ => ⟨φ, hφ.1, hφ.2.1⟩
  choose φF hφF using hφ
  have hJ : ∀ h (hh : h ∈ Hs.filter (· ≠ 0)) (b : S.DilatationPolynomialRing h), b ∈ BsF h →
      ∃ (n : ℕ) (jj nf : Ideal (S.normalizedChart h (𝔞F h) b)), S.IsFittingIdealPair h (φF h hh) (𝔞F h) b n jj nf :=
    fun h hh b hb => hJJ h (hsub h hh).1 (φF h hh) (hφF h hh).1 (hφF h hh).2 (𝔞F h) (𝔟F h)
      (hF h (hsub h hh)).1 ((hF h (hsub h hh)).2.1 _ (hφF h hh)) b ((hF h (hsub h hh)).2.2.1 hb)
  choose nF jjF nfF hjj using hJ
  have hT : Hm S.tCoordinate := by simpa using H0T 1
  have hrad' : S.quotientIdealA ≤ (Ideal.span ((Hs.filter (· ≠ 0) : Finset _) : Set (MvPolynomial (Fin S.L) k))
      ⊔ S.quotientIdealI).radical := by
    have e : Ideal.span ((Hs.filter (· ≠ 0) : Finset _) : Set (MvPolynomial (Fin S.L) k)) =
        Ideal.span (Hs : Set (MvPolynomial (Fin S.L) k)) := by
      rw [show ((Hs.filter (· ≠ 0) : Finset _) : Set (MvPolynomial (Fin S.L) k)) = (Hs : Set _) \ {0} by
        ext; simp [and_comm]]
      exact Submodule.span_sdiff_singleton_zero
    rw [e]; exact hrad
  exact CoveringChoice.exists_good_patchData ⟨Hs.filter (· ≠ 0), fun h hh => (hsub h hh).1, fun h hh => (hsub h hh).2.1,
    fun h hh => (hsub h hh).2.2, 𝔞F, 𝔟F, BsF, fun h hh => (hF h (hsub h hh)).1,
    fun h hh => (hF h (hsub h hh)).2.1,
    fun h hh => (hF h (hsub h hh)).2.2.1, fun h hh => (hF h (hsub h hh)).2.2.2.1,
    fun h hh => (hF h (hsub h hh)).2.2.2.2,
    φF, hφF, nF, jjF, nfF, hjj⟩ T6 hL62 hGA hGJ hInj H0 hT hrad'

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
