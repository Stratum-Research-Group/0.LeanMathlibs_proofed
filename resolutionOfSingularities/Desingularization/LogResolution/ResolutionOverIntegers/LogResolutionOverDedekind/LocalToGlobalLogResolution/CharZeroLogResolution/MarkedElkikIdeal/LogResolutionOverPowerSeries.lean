import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CompleteIntersectionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.EffectiveCartierBlowup.LogResolutionOverPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.EffectiveCartierBlowup.EffectiveCartierBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.EffectiveCartierBlowup.SncOfLocallySncUnion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.EffectiveCartierBlowup.SncComponents
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.SncAtIsoStalkMap
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.LogResolutionOverPowerSeries

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SupportComplement Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.GoodPullbackGluing

theorem logResolutionOverPowerSeries_of_existsBlowupIsEffectiveCartier (hC : ExistsBlowupIsEffectiveCartier.{u}) (hL : IsSncAtOfIsLocallySncUnionAt.{u}) (hP : ExistsBlowupIsSncAtAlongSpecialFiber.{u}) (hF : ExistsComponentsSncOfIsSncAt.{u}) (h1 : IsIsoRestrictOfIsInvertibleAt.{u})
    (hK : IsInvertibleAtBlowupComp.{u}) (hG : IsSncAtIffOfIsIsoStalkMap.{u}) (hE : IsInvertibleAtIffIsEffectiveCartier.{u}) : LogResolutionOverPowerSeries.{u} := by
  intro κ _ _ m₀ X _ f _ hXi E hEc ht m D _ hoff V hV
  have := hXi
  let dd0 : Fin m → X.IdealSheafData := fun i => Scheme.IdealSheafData.vanishingIdeal (D i)
  have gOff : ∀ x : X, x ∉ E.support → IsSncAt E dd0 x ∧ IsSncAt ⊤ dd0 x := fun x hx =>
    hL X E hEc m D x (isLocallySncUnionAt_of_not_mem E.support D x hx (hoff x hx))
  have gV : ∀ x ∈ V, IsSncAt E dd0 x ∧ IsSncAt ⊤ dd0 x := fun x hx => hL X E hEc m D x (hV x hx)
  let T : Set X := (E.support : Set X) \ (V : Set X)
  have hTc : IsClosed T := E.support.isClosed.sdiff V.isOpen
  have hTu : T ≠ Set.univ := by
    intro h
    apply support_ne_univ_of_isInvertibleAt_genericPoint E ((hE X E).2 hEc (genericPoint X))
    refine Set.eq_univ_of_forall fun x => ?_
    have hx : x ∈ T := by rw [h]; trivial
    exact hx.1
  have hinv0 : ∀ j x, x ∉ T → IsInvertibleAt (dd0 j) x := by
    intro j x hx
    by_cases hxE : x ∈ E.support
    · have hxV : x ∈ V := by
        by_contra h'; exact hx ⟨hxE, h'⟩
      exact isInvertibleAt_of_isSncAt dd0 x (gV x hxV).2 j
    · exact isInvertibleAt_of_isSncAt dd0 x (gOff x hxE).2 j
  obtain ⟨a, W₁, ρ₁, hb₁, ha₁, hec₁⟩ := hC X T hTc hTu m dd0 hinv0
  have : IsNoetherian W₁ := isNoetherian_of_isBlowupAlongIdealSheaf hb₁
  have := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb₁
  let E₁ : W₁.IdealSheafData := E.comap ρ₁
  let dd : Fin m → W₁.IdealSheafData := comapFamily dd0 ρ₁
  have hE₁ : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E₁ := CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf hb₁ hEc
  have iso₁ : ∀ y : W₁, ρ₁.base y ∉ T → IsIso (ρ₁.stalkMap y) := fun y hy =>
    isIso_stalkMap_of_not_mem_support h1 hb₁ y (fun h => hy (ha₁ h))
  have gOff₁ : ∀ y : W₁, y ∉ E₁.support → IsSncAt E₁ dd y := by
    intro y hy
    have hy' : ρ₁.base y ∉ E.support := fun h => hy ((mem_support_comap_iff ρ₁ E y).2 h)
    have := iso₁ y (fun h => hy' h.1)
    exact (isGoodPullback_iff_isSncAt hG E dd0 ρ₁ y).2 (gOff _ hy').1
  have gV₁ : ∀ y ∈ ρ₁ ⁻¹ᵁ V, IsSncAt E₁ dd y ∧ IsSncAt ⊤ dd y := by
    intro y hy
    have hy' : ρ₁.base y ∈ V := hy
    have := iso₁ y (fun h => h.2 hy')
    refine ⟨(isGoodPullback_iff_isSncAt hG E dd0 ρ₁ y).2 (gV _ hy').1, ?_⟩
    have h2 := (isGoodPullback_iff_isSncAt hG ⊤ dd0 ρ₁ y).2 (gV _ hy').2
    unfold IsGoodPullback at h2
    rwa [Scheme.IdealSheafData.comap_top] at h2
  have ht₁ : ∀ i : Fin m₀, (Desingularization.Blowup.specIdealSheaf (Ideal.span {(MvPowerSeries.X i : PowerSeriesRing κ m₀)})).comap (ρ₁ ≫ f) ≤ E₁ := by
    intro i
    rw [Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono ρ₁ (ht i)
  obtain ⟨a₂, W₂, ρ₂, hb₂, ha₂, hinv₂, hgood₂⟩ :=
    hP κ m₀ W₁ (ρ₁ ≫ f) E₁ hE₁ ht₁ m dd hec₁ gOff₁ (ρ₁ ⁻¹ᵁ V) gV₁
  obtain ⟨K, hbK, hKs⟩ := CohenRingPBasis.CohenStructureAndGRings.blowupCompIsBlowup X W₁ W₂ ρ₁ ρ₂ a a₂ hb₁ hb₂
  have : IsNoetherian W₂ := isNoetherian_of_isBlowupAlongIdealSheaf hb₂
  refine ⟨K, W₂, ρ₂ ≫ ρ₁, ?_, hbK, ?_, ?_⟩
  · intro x hx
    rcases hKs hx with h | ⟨w, hw, rfl⟩
    · exact (ha₁ h).1
    · exact (mem_support_comap_iff ρ₁ E w).1 (ha₂ hw)
  · refine h1 X W₂ (ρ₂ ≫ ρ₁) K hbK V fun y hy => ?_
    refine hK X W₁ W₂ ρ₁ ρ₂ a K a₂ hb₁ hb₂ hbK y (isInvertibleAt_of_not_mem_support a y fun h => (ha₁ h).2 hy) ?_
    intro w hw
    exact hinv₂ w (show ρ₁.base w ∈ V by rw [hw]; exact hy)
  · have gAll : ∀ w : W₂, IsSncAt (E₁.comap ρ₂) (comapFamily dd ρ₂) w := by
      intro w
      by_cases hw : ρ₂.base w ∈ E₁.support
      · exact hgood₂ w hw
      · have := isIso_stalkMap_of_not_mem_support h1 hb₂ w (fun h => hw (ha₂ h))
        exact (isGoodPullback_iff_isSncAt hG E₁ dd ρ₂ w).2 (gOff₁ _ hw)
    obtain ⟨q, Vs, hirr, hU, hls⟩ := hF W₂ (E₁.comap ρ₂) m (comapFamily dd ρ₂) gAll
    refine ⟨q, Vs, hirr, ?_, fun w => ?_⟩
    · rw [hU]
      ext w
      rw [SetLike.mem_coe, mem_support_comap_iff, mem_support_comap_iff]
      exact Iff.rfl
    · have hst : (fun i => (⟨closure ((((comapFamily dd ρ₂) i).support : Set W₂) \ ((E₁.comap ρ₂).support : Set W₂)),
          isClosed_closure⟩ : Closeds W₂)) = strictTransforms (ρ₂ ≫ ρ₁) (E.support : Set X) D := by
        funext i
        apply TopologicalSpace.Closeds.ext
        show closure _ = closure _
        congr 1
        ext y
        simp only [Set.mem_sdiff, Set.mem_preimage, SetLike.mem_coe, comapFamily, dd, dd0, E₁, mem_support_comap_iff, mem_support_vanishingIdeal_iff]
        exact Iff.rfl
      rw [← hst]
      exact hls w

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.LogResolutionOverPowerSeries

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem logResolutionOverPowerSeries_of_existsBlowupGoodAlongSpecialFiber (hP : ExistsBlowupIsSncAtAlongSpecialFiber.{u}) : LogResolutionOverPowerSeries.{u} :=
  LogResolutionOverPowerSeries.logResolutionOverPowerSeries_of_existsBlowupIsEffectiveCartier existsBlowupIsEffectiveCartier (isSncAtOfIsLocallySncUnionAt memStalkVanishingIdealIff memSupportIffStalkIdealNeTop existsGeneralizationOfPrimeStalk stalkIdealGeneralizationEqMap) hP (existsComponentsSncOfIsSncAt memStalkVanishingIdealIff stalkIdealGeneralizationEqMap memSupportIffStalkIdealNeTop) isIso_restrict_of_isInvertibleAt isInvertibleAt_blowup_comp isSncAt_iff_of_isIso_stalkMap isInvertibleAt_iff_isEffectiveCartier

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
