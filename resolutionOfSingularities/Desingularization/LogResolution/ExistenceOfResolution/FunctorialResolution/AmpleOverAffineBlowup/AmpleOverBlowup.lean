import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupProper
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.AffineGeneratorNeighborhoods
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.GeneratorLocusImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PullbackToAffine.PullbackToAffine
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.AffineBlowupSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.AmpleOverBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.ample_over_affine_blowup : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.NormalizedBlowupAmple.{u} := by
  intro S W _ π K hNBl
  have hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (K.comap π) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup hNBl
  obtain ⟨B, b, ν, hb, hνb, hfin, -, -⟩ := hNBl
  have : IsFinite ν := hfin
  have hbH : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b K := hb
  have : QuasiCompact b := _root_.Desingularization.Blowup.quasiCompact_of_isBlowupAlongIdealSheaf hbH
  subst hνb
  refine ⟨hEC, inferInstance, ?_⟩
  intro U O y hyO hOle
  have hU := U.2
  let e := hU.fromSpec
  have : IsOpenImmersion e := hU.isOpenImmersion_fromSpec
  have : IsNoetherianRing Γ(S, U.1) := IsLocallyNoetherian.component_noetherian U
  let J : Ideal Γ(S, U.1) := K.ideal U
  have hbU : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd b e) (_root_.Desingularization.Blowup.specIdealSheaf J) := by
    have := hbH.pullback_snd_of_isOpenImmersion e
    rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.comap_fromSpec_eq_specIdealSheaf K hU] at this
  obtain ⟨θ, hθ⟩ := hbU.exists_iso (_root_.Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec J)
  let j := pullback.fst ν (pullback.fst b e)
  have : IsOpenImmersion j := by simp only [j]; infer_instance
  let νU := pullback.snd ν (pullback.fst b e)
  let h := νU ≫ θ.hom
  have : IsAffineHom h := inferInstance
  have := _root_.Desingularization.Blowup.isProper_affineBlowup_toSpec J
  have hkey : (_root_.Desingularization.Blowup.specIdealSheaf J).comap (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J) =
      (K.comap (ν ≫ b)).comap j := by
    have h1 : h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J = νU ≫ pullback.snd b e := by
      simp only [h, Category.assoc, hθ]
    have h2 : νU ≫ pullback.snd b e ≫ e = j ≫ ν ≫ b := by
      rw [← pullback.condition, ← Category.assoc, ← pullback.condition, Category.assoc]
    rw [h1, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.comap_fromSpec_eq_specIdealSheaf K hU,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Category.assoc, h2, Scheme.IdealSheafData.comap_comp]
  have hEC' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor
      ((_root_.Desingularization.Blowup.specIdealSheaf J).comap (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J)) := by
    rw [hkey]; exact _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hEC j
  have : CompactSpace (pullback ν (pullback.fst b e) : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J)
  have : QuasiSeparatedSpace (pullback ν (pullback.fst b e) : Scheme.{u}) :=
    quasiSeparatedSpace_of_quasiSeparated (h ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J)
  have hrange : j ''ᵁ ⊤ = (ν ≫ b) ⁻¹ᵁ U.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_pullbackFst,
      Scheme.Hom.opensRange_pullbackFst, hU.opensRange_fromSpec]
    rfl
  have hyr : y ∈ j ''ᵁ ⊤ := hrange ▸ hOle hyO
  obtain ⟨y', -, rfl⟩ := hyr
  obtain ⟨n, hn, s', hs', hy', hle', haff'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.exists_affine_generator_locus_nbhd J h hEC' (j ⁻¹ᵁ O) y' hyO
  rw [hkey, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.comap_pow_of_isOpenImmersion] at hs' hy' hle' haff'
  obtain ⟨s, hs, hnv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.exists_section_generator_locus_image j ((K.comap (ν ≫ b)) ^ n) ((ν ≫ b) ⁻¹ᵁ U.1) hrange s' hs'
  refine ⟨n, hn, s, hs, ?_, ?_, ?_⟩
  · rw [hnv]; exact ⟨y', hy', rfl⟩
  · rw [hnv]; exact (j.image_mono hle').trans (j.image_preimage_le O)
  · rw [hnv]; exact haff'.image_of_isOpenImmersion j

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.AmpleOverBlowup
