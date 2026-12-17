import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianNeighborhoodGenerator
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

namespace JacobianIdeal
section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

set_option maxHeartbeats 1600000 in
theorem jacobianIdealOfChartIndependence_of_normMonomialNearPoint (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ)
    (hJM : JacobianNormMonomialNearPoint Vp κ red s t φ F) : JacobianIdealOfChartIndependence Vp κ red s t φ F := by
  intro hAC hSF hCy hRes hBig hsc hpinv hInd hB V W hV hW hWV
  classical
  have hFN : FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have hM : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hPt : ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
  have hVT : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativeCriterion Λ hB
  have hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB
  have hMI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialIdealInvariant Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.monomialIdealInvariant Λ hB
  have hMono : LogCoordinatesMonomialUnderDomination (p := p) F := logCoordinatesMonomialUnderDomination_of_frobeniusLiftBase F hB hM
  obtain ⟨⟨W0, hW0m, hWW0⟩, -, hsncW, hInvW⟩ := id hW
  have hWW : IsOpenSubspace W W := ⟨subset_rfl, hWW0.2⟩
  have hvar := hM.var hW0m
  have hIW0 : IsCoherentIdeal W0 (pullback F.X F.π) := hvar.2.2.2.1.1
  have hIV : IsCoherentIdeal W (pullback F.X F.π) := fun A hA hAV => hIW0 A hA (hAV.trans hWW0.1)
  have hex : ∀ R, (R ∈ W ∧ F.p = p ∧ (1 : K) ∉ frameBoundaryIdeal F R) → ∃ g, IsJacobianNeighborhoodGenerator Vp t F V W R g := by
    rintro R ⟨hR, hFp, h1⟩
    obtain ⟨c, c', h, L, D, hRc', hA, hσ, hD⟩ := exists_chart_pair_isJacobianElement Vp F hB hZ hRk hFp hsc hpinv hMono hV hW hWV hR h1
    obtain ⟨a, haA, b, hbA, hbU, hmono, hnb⟩ :=
      hJM hAC hSF hCy hRes hBig hB hFp V W hV hW hWV c c' h L D R hR hRc' h1 hA hσ hD
    exact ⟨a, c, c', h, L, D, hRc', hA, hσ, hD, haA, b, hbA, hbU, hmono, hnb⟩
  let gen : Subalgebra Λ K → K := fun R =>
    if hR : (R ∈ W ∧ F.p = p ∧ (1 : K) ∉ frameBoundaryIdeal F R) then Classical.choose (hex R hR) else 1
  have hgenP : ∀ R (hR : R ∈ W ∧ F.p = p ∧ (1 : K) ∉ frameBoundaryIdeal F R), IsJacobianNeighborhoodGenerator Vp t F V W R (gen R) := by
    intro R hR; simp only [gen, dif_pos hR]; exact Classical.choose_spec (hex R hR)
  have hgen1 : ∀ R, ¬ (R ∈ W ∧ F.p = p ∧ (1 : K) ∉ frameBoundaryIdeal F R) → gen R = 1 := by
    intro R hR; simp only [gen, dif_neg hR]
  have hmono : ∀ R ∈ W, gen R ∈ boundaryMonoid (pullback F.X F.π) R := by
    intro R hR
    by_cases hg : (R ∈ W ∧ F.p = p ∧ (1 : K) ∉ frameBoundaryIdeal F R)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hm, -⟩ := hgenP R hg
      exact hm
    · rw [hgen1 R hg]
      refine ⟨one_mem _, one_ne_zero, fun f hf => ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.mem_of_mem_coherentIdeal_of_chartCover hWW0.2 hIV hR hf, 1, ?_⟩⟩
      rw [pow_one]
      exact Submodule.mem_span_singleton.2 ⟨⟨f, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.mem_of_mem_coherentIdeal_of_chartCover hWW0.2 hIV hR hf⟩, by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  have hIdl : IsCoherentIdeal W (fun R => spanIn R {gen R}) := by
    apply hI.loc
    intro R hR
    by_cases hg : (R ∈ W ∧ F.p = p ∧ (1 : K) ∉ frameBoundaryIdeal F R)
    · exact exists_chart_generating_jacobianIdeal Vp t F hM hPt hVT hAC hBig hInd hV hW hWV gen
        (fun R'' hR'' h1'' => hgenP R'' ⟨hR'', hg.2.1, h1''⟩)
        (fun R'' _ h1'' => hgen1 R'' (fun hh => hh.2.2 h1'')) hR hg.2.2
    · have hopen : ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧
          ∀ R'' ∈ spec A, ¬ (R'' ∈ W ∧ F.p = p ∧ (1 : K) ∉ frameBoundaryIdeal F R'') := by
        by_cases hFp : F.p = p
        · have h1 : (1 : K) ∈ frameBoundaryIdeal F R := by
            by_contra h1; exact hg ⟨hR, hFp, h1⟩
          obtain ⟨A, hA, hRA, hsub⟩ := (hI.unit_open hWW hIV).1.2 R ⟨hR, h1⟩
          exact ⟨A, hA, hRA, fun R'' hR'' hh => hh.2.2 (hsub hR'').2⟩
        · obtain ⟨A, hA, hRA, -⟩ := hWW0.2 R hR
          exact ⟨A, hA, hRA, fun R'' _ hh => hFp hh.2.1⟩
      obtain ⟨A, hA, hRA, hA1⟩ := hopen
      refine ⟨A, {1}, hA, hRA, ⟨?_, fun R'' hR'' => ?_⟩, 1, rfl, one_ne_zero⟩
      · rintro x rfl; exact one_mem _
      · show spanIn R'' {gen R''} = spanIn R'' {1}
        rw [hgen1 R'' (hA1 R'' hR'')]
  have hInv : F.G.IsHomogeneousIdeal W (fun R => spanIn R {gen R}) := by
    refine hMI K j F W0 W _ hW0m hWW0 hInvW (fun R hR => ⟨(hsncW R hR).1.choose⟩) hIdl fun R hR => ?_
    show spanIn R {gen R} = spanIn R (spanIn R {gen R} ∩ boundaryMonoid (pullback F.X F.π) R)
    unfold spanIn
    rw [SetLike.coe_set_eq]
    apply le_antisymm
    · exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.subset_span rfl, hmono R hR⟩)
    · exact Submodule.span_le.2 fun x hx => hx.1
  refine ⟨fun R => spanIn R {gen R}, ⟨hIdl, hInv, fun R hR => ⟨gen R, hmono R hR, rfl⟩⟩, ?_⟩
  intro hFp R' hR'W h1'
  obtain ⟨c, c', h, L, D, hRc', hA, hσ, hD, haA, b, -, hbU, -, hnb⟩ := hgenP R' ⟨hR'W, hFp, h1'⟩
  exact ⟨c, c', h, L, D, hRc', hA, hσ, hD, ⟨gen R', haA⟩, fun P hP hc j' τ' hj => hnb R' hRc' hbU P hP hc j' τ' hj, rfl⟩
end
end JacobianIdeal

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem jacobianNormMonomialNearPointAtAllTowerLevels_of_ballCoords (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ)
    (h5 : FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
      [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K) (T : CubeTower B.F), BaseGermAxioms V t B T →
      IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, ∀ (_ : FaithfulSMul Λ (T.Kf i)), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BallCoordinatesExistWithDistinguishedRelation V t (T.X' i).F) :
    JacobianNormMonomialNearPointAtAllTowerLevels Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ V B T hG hGood hOK i hF
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianMonomialNeighborhood.jacobianMonomialNeighborhood_of_ballCoordinates V hRk (T.X' i).F (h5 hB K O V B T hG hGood hOK i hF)

theorem jacobianIdealOfChartIndependenceAtAllTowerLevels_of_monomial (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ)
    (g : JacobianNormMonomialNearPointAtAllTowerLevels Λ p κ red s t φ) : JacobianIdealOfChartIndependenceAtAllTowerLevels Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ V B T hG hGood hOK _ i hF
  exact JacobianIdeal.jacobianIdealOfChartIndependence_of_normMonomialNearPoint V (T.X' i).F hZ hRk (g hB K O V B T hG hGood hOK i hF)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
