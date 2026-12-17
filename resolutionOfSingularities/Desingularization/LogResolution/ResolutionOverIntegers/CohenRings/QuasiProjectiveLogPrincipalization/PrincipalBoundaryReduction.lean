import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereGermGluing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryReduction
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealProducts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.Patching Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization Set
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem isPrincipalAt_factor_of_isPrincipalAt_idealProd (hBa : ChartAxioms Λ) (hId : IdealSheafProperties Λ) (F : EquivariantBoundaryVariety Λ K 0) : ∀ (l : ℕ) (I : Fin l → IdealSheaf Λ K), (∀ i, IsCoherentIdeal F.X (I i)) →
    ∀ {S : Subalgebra Λ K}, IsLocalSubalgebra S → (∃ R ∈ F.X, Dominates S R) →
    IsPrincipalAt (pullback F.X (idealProd l I)) S → ∀ i, IsPrincipalAt (pullback F.X (I i)) S
  | 0, _, _, _, _, _, _, i => i.elim0
  | l+1, I, hI, S, hL, hS, hp, i => by
    have hne : ∃ f ∈ pullback F.X (idealMul (I 0) (idealProd l (Fin.tail I))) S, f ≠ 0 := by
      obtain ⟨R, hR, hD⟩ := hS
      obtain ⟨f, hf, hf0⟩ := exists_ne_zero_mem_idealProd F (l+1) I hI hR
      exact ⟨f, Submodule.subset_span ⟨R, hR, hD, hf⟩, hf0⟩
    obtain ⟨h0, h1⟩ := Domination.isPrincipalAt_pullback_of_isPrincipalAt_idealMul hBa hId F.var hL hS hne hp
    refine Fin.cases h0 (fun j => ?_) i
    exact isPrincipalAt_factor_of_isPrincipalAt_idealProd hBa hId F l (Fin.tail I) (fun j => hI j.succ) hL hS h1 j
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem logPrincipalizationOfPrincipalBoundary_of_normSphereGerm (hNF : NormalizationFinite Λ) (hA : PrincipalBoundaryGermConditions Λ p κ red s t φ) (hG : NormSphereGermGlues Λ p κ red s t φ)
    (hF : NormSphereGermHasLeaflessFamilyExtension Λ p κ red s t φ) (hJ : NormSphereGermHasJoinAtBase Λ p κ red s t φ) (hS : SncPrincipalizingModelsExist Λ p κ red s t φ) :
    LogPrincipalizationOfPrincipalBoundary Λ p κ red s t φ := by
  intro hB K _ _ _ F hQP hπ hN l I hI
  have hP : ValuativePointProperties Λ := valuativePointProperties_of_frobeniusLiftBase hB
  have hM : ModelProperties Λ := modelProperties_of_frobeniusLiftBase hNF hB
  have hX : IsQuasiProjectivePrincipalBoundary Λ p t F := ⟨hQP, hπ⟩
  have h := hA hB K F hQP hπ
  have hG' := hG hB K F h hP hM hX
  have hPF := hF hB K F h hP hM hX
  have hJ00 := TorsorLogResolution.join_zero_zero_of_joinDom hG' hPF (hJ hB K F h hP hM hX)
  have hE := TorsorLogResolution.e_of_join_zero (Desingularization.Patching.UniformizationData.hasBumpFunctions _) hG' (hasLocalCharts_germOfNormSphere F.toEquivariantBoundaryVariety h hP hM hPF hN) hPF hJ00
  have hQ : F.IsAdmissibleIdeal F.X (idealProd l I) := isAdmissibleIdeal_idealProd F.toEquivariantBoundaryVariety hM l I fun i => isAdmissibleIdeal_of_isCosupportedIn F.toEquivariantBoundaryVariety (hI i).1 (hI i).2
  have hW : Desingularization.Patching.UniformizationData.HasWalls (G := germOfNormSphere F.toEquivariantBoundaryVariety h hP hM) (univ : Set ((germOfNormSphere F.toEquivariantBoundaryVariety h hP hM).L 0)) 0 :=
    ⟨Fin.elim0, Fin.elim0, fun l => l.elim0, by
      exact (linearIndependent_unique_iff (ι := Fin 1) (R := ℚ)
        (v := (Fin.cons (1 : ℝ) (Fin.elim0 : Fin 0 → ℝ) : Fin 1 → ℝ))).2 (by simp)⟩
  obtain ⟨s', hs⟩ := hE univ ⟨isCompact_univ, fun _ _ => subset_univ _⟩ hW
    (⟨idealProd l I, 1, hQ, le_rfl⟩ : RationalIdeal F.toEquivariantBoundaryVariety)
  have hps : ∀ w : NormSphere F.toEquivariantBoundaryVariety, IsMonomiallyBoundedAt s' (idealProd l I) w := fun w =>
    @interior_subset (NormSphere F.toEquivariantBoundaryVariety) (NormSphere.topology F.toEquivariantBoundaryVariety) _ w (hs (mem_univ w))
  obtain ⟨J', hJ', hR⟩ := hS hB K F hX s' (idealProd l I) hQ hps
  refine ⟨J', hJ', fun R hR' => ⟨(hR R hR').1, ?_⟩⟩
  obtain ⟨R0, hR0, -, -, -, -, -, -, hD⟩ := id hR'
  have hL : IsLocalSubalgebra R := LiftedSeminorms.isLocalSubalgebra_of_mem (hM.var ⟨J', hJ', rfl⟩).1 hR'
  exact isPrincipalAt_factor_of_isPrincipalAt_idealProd (chartAxioms_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) F.toEquivariantBoundaryVariety l I (fun i => (hI i).1) hL ⟨R0, hR0, hD⟩ (hR R hR').2

theorem baseGermJoinsAtLevelZero_of_baseGermFills (hG : BaseGermGlues Λ p κ red s t φ) (hS : BaseGermSlices Λ p κ red s t φ) (hE : BaseGermEventuallyEmpty Λ p κ red s t φ)
    (hP : BaseGermHasFamilyExtension Λ p κ red s t φ) (hF : BaseGermFills Λ p κ red s t φ) : BaseGermJoinsAtLevelZero Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ V B T h hV hOK
  obtain ⟨D, hD⟩ := hE hB K O V B T h hOK
  have hG' := hG hB K O V B T h hV hOK
  have hS' := hS hB K O V B T h hV hOK
  exact Desingularization.Patching.UniformizationData.joinOfExtendsOverCube _ hG' hS' 0 0
    (extendsOverCube_of_wallsEmptyAboveDim hG' hS' hD (fun i => hP hB K O V B T h hV hOK i)
      (fun i k' hk => hF hB K O V B T h hV hOK i k' hk) D 1 (by omega) 0 le_rfl)

theorem reducesToPrincipalBoundary : ReducesToPrincipalBoundary Λ p κ red s t φ :=
  fun hE hB K _ _ _ F hqp hn l I hI => hE hB K F hqp F.pinv hn l I hI
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryReduction
