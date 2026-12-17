import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.EffectiveCartierBlowup.StrictTransformClosedFiber
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjIsProper
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CompleteIntersectionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CharZeroResolutionPropositions
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupPreimage Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.StrictTransformClosedFiber

theorem oneComponentLogResolution_of_logResolutionOverCompleteLocalRing (hT : LogResolutionOverCompleteLocalRing.{u}) : OneComponentLogResolutionOfCharZero.{u} := by
  intro A _ _ _ hA h0 X f hint _hnorm hproj hZint _hreg m D hDcl hD l I hI
  have : IsIntegral X := hint
  obtain ⟨N, j, hj, hjf⟩ := hproj
  have := Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceProper.isProper_projectiveSpace_toSpec A N
  have : IsClosedImmersion j := hj
  have : IsProper f := by rw [← hjf]; infer_instance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  let Zc : TopologicalSpace.Closeds X := ⟨closedFiber f, isClosed_closedFiber f⟩
  have hZne : closedFiber f ≠ Set.univ := by
    intro hu
    rw [hu, interior_univ] at hZint
    exact Set.univ_nonempty.ne_empty hZint
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∉ closedFiber f := by
    by_contra hc
    push Not at hc
    exact hZne (Set.eq_univ_of_forall hc)
  let M : X.IdealSheafData := (Desingularization.Blowup.specIdealSheaf (maximalIdeal A)).comap f
  have hMs : (M.support : Set X) = closedFiber f := support_comap_specIdealSheaf_maximalIdeal f
  obtain ⟨K, X', b, hb, hKZ, hinv⟩ := exists_blowup_isLocallyGeneratedByNonZeroDivisor_comap (l + 1) X (closedFiber f) hZne
    (Fin.cons M I : Fin (l + 1) → X.IdealSheafData) (fun i => by
      induction i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact hMs.subset
      | succ k => simp only [Fin.cons_succ]; exact hI k)
  have hKne : (K.support : Set X) ≠ Set.univ :=
    fun hu => hZne (Set.eq_univ_of_univ_subset (hu ▸ hKZ))
  have : IsIntegral X' := (Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X X' b K hb hKne).1
  have : IsProper b := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian b
  have := Desingularization.Blowup.blowupIsIsoOffCenter X X' b K hb
  have hoff : ∀ y : X, y ∉ closedFiber f → y ∈ K.support.compl := fun y hy h' => hy (hKZ h')
  let E : X'.IdealSheafData := M.comap b
  have hE : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E := by simpa only [Fin.cons_zero] using hinv 0
  have hEs : (E.support : Set X') = b.base ⁻¹' closedFiber f := by
    rw [Scheme.IdealSheafData.support_comap]
    show b.base ⁻¹' (M.support : Set X) = _
    rw [hMs]
  have hEne : (E.support : Set X') ≠ Set.univ := by
    obtain ⟨w, hw⟩ := exists_preimage_of_isIso_restrict b K.support.compl y₀ (hoff y₀ hy₀)
    intro hu
    have hwE : w ∈ (E.support : Set X') := hu ▸ Set.mem_univ w
    rw [hEs] at hwE
    exact hy₀ (hw ▸ hwE)
  let D' := strictTransforms b (closedFiber f) D
  have : IsProper (b ≫ f) := inferInstance
  obtain ⟨J₂, W, ν, hJ₂s, hν, -, hlog⟩ := hT A hA h0 X' (b ≫ f) inferInstance E hE
    (le_of_eq (Scheme.IdealSheafData.comap_comp _ _ _)) m D'
    (fun i => by rw [hEs]; exact closure_strictTransform_diff_preimage b _ _ (D i).2)
    (fun x hx => by
      have hx' : x ∉ b.base ⁻¹' closedFiber f := by rw [← hEs]; exact hx
      exact isStrictNormalCrossingsFamilyAt_strictTransforms_of_isIso b K.support.compl Zc D x (hoff _ hx') hx' (hD _ hx'))
    ⊥ (fun x hx => absurd hx (by simp))
  have hJ₂ne : (J₂.support : Set X') ≠ Set.univ :=
    fun hu => hEne (Set.eq_univ_of_univ_subset (hu ▸ hJ₂s))
  have : IsIntegral W := (Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X' W ν J₂ hν hJ₂ne).1
  obtain ⟨KK, hKK, hKKs⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.blowupCompIsBlowup X X' W b ν K J₂ hb hν
  refine ⟨KK, W, ν ≫ b, ?_, hKK, ?_, ?_⟩
  · intro y hy
    rcases hKKs hy with h1 | ⟨w, hw, rfl⟩
    · exact hKZ h1
    · have := hJ₂s hw
      rw [hEs] at this
      exact this
  · obtain ⟨q, V, hVirr, hVun, hV⟩ := hlog
    refine ⟨q, V, hVirr, ?_, ?_⟩
    · rw [hVun, hEs]
      rfl
    · have hst : strictTransforms (ν ≫ b) (closedFiber f) D = strictTransforms ν (E.support : Set X') D' := by
        funext i
        rw [hEs]
        exact strictTransform_comp ν b _ _ (D i).2
      rw [hst]
      exact hV
  · intro i
    rw [Scheme.IdealSheafData.comap_comp]
    have hi : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((I i).comap b) := by
      simpa only [Fin.cons_succ] using hinv i.succ
    exact isLocallyGeneratedByNonZeroDivisor_comap _ hi ν (preimage_nonempty_of_isBlowupAlongIdealSheaf ν J₂ hν hJ₂ne)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
