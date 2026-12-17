import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.FlatBaseChangeConjugatePair
import Desingularization.LogResolution.ContractionFlows.FlatQuotientConditions
import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows

theorem baseMapHomogeneous_of_fiberSystemHomogeneous {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hVol : FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystemHomogeneous k) : BaseMapHomogeneous k p := by
  intro K P _ _ _ _ _ v G η hV hT hη hSm n t j hj S hP ht
  obtain ⟨-, y, hy, -⟩ := hSep K n j S.a t S.M S.base_mem ht S.pow_mem
  have hR : IsRelativePBasis (⊥ : IntermediateField k S.M) (modelBasis S y) := by
    rw [modelBasis_eq S y hj]
    exact isRelativePBasis_comp_equiv hy _
  have hF := (hVC S.M P n _ S.Φ S.vc (Desingularization.LogResolution.ArtinSchreierFlows.PBasisCardinalRange.cardLtResidueField_range_comp η S.M.val hSm)).1 _
    (isSeparatingBasis_of_isRelativePBasis_bot hR)
  have hCN := hasConstantNorm_jacobian_baseMap hVC hFH S hj hP hSm y hy
  refine ⟨hasBoundedCoeffs_baseMap S hj, hCN, ?_⟩
  intro Q _ _ instQ i hQ hi a ha
  obtain ⟨hac, hsph, hon, -, -⟩ := hQ
  clear instQ
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  let i' : P →ₐ[k] Q := { i with commutes' := fun _ => rfl }
  have hQ' : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q := isLargeValuedField_of_isometry hP i' hi hac hsph hon
  obtain ⟨g, τ, hc, hconj⟩ := exists_isConjugatePair_baseMap hVol hFH S hj hP hSm y hR hF hCN i' hi hQ' a ha
  exact ⟨g, τ, hc, hconj⟩

theorem flatLevelEtaleInjective_of_quotientStableUnderBaseChange {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPts : QuotientSurjectiveFiniteFibers k p) (hQBC : QuotientStableUnderBaseChange k p) (hBC : DeckTransformations.StateBaseChangeExists k p) : FlatLevelEtaleInjective k p := by
  intro K P _ _ _ _ _ v G η hV hT hη hSm n t j hj S w β' hP hJ hSt
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have hfac : (fun m => subst w (β' m)) = DeckTransformations.baseMap S hj := funext fun m => ((hSt.fac m).2).symm
  refine ⟨hasConstantNorm_jacobian_of_jacobian_subst hSt.quot (fun m => (hSt.fac m).1) (by rw [hfac]; exact hJ), ?_⟩
  intro E a a' ha ha' heq
  haveI : CompleteSpace E.Q := completeSpace_of_sphericallyComplete E.big.sph
  have hQ := hQBC j P w E hP hSt.quot
  obtain ⟨⟨b, hb, hbw⟩, -⟩ := (hPts j E.Q _ E.big hQ).2 a ha
  obtain ⟨⟨b', hb', hbw'⟩, -⟩ := (hPts j E.Q _ E.big hQ).2 a' ha'
  obtain ⟨S', hS', -⟩ := hBC K P v G η hV hT hη hSm n t j S E hP
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hSt.quot.1 m).2
  have hval : ∀ c : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum c (DeckTransformations.baseMap S' hj m) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum c (map (E.i : P →+* E.Q) (w l))) (map (E.i : P →+* E.Q) (β' m)) := by
    intro c hc m
    rw [baseMap_of_isBaseChange S hj E S' hS', (hSt.fac m).2, map_subst (hasSubst_of_constantCoeff_zero hw0)]
    exact evalTsum_subst hQ.1 hc (hasBoundedCoeffs_map _ E.iso (hSt.fac m).1)
  have hpair : DeckTransformations.QuotientRel S' hj .flat b b' := by
    show DeckTransformations.SameBetaValues S' hj b b'
    refine ⟨hb, hb', fun m => ?_⟩
    rw [hval b hb, hval b' hb', show (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E.i : P →+* E.Q) (w l))) = a from
      funext hbw, show (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum b' (map (E.i : P →+* E.Q) (w l))) = a' from funext hbw']
    exact heq m
  have hww := (hSt.sepE E S' hS' b b' hb hb').2 hpair
  funext m
  rw [← hbw m, ← hbw' m]
  exact hww m

theorem homogeneousOfFlatQuotientCoordinates_of_constantOnFibers {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hVol : FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystemHomogeneous k)
    (hCF : DescendsOfConstantOnFibers k p) (hPts : QuotientSurjectiveFiniteFibers k p) (hQBC : QuotientStableUnderBaseChange k p) (hBC : DeckTransformations.StateBaseChangeExists k p) :
    HomogeneousOfFlatQuotientCoordinates k p := by
  intro K P _ _ _ _ _ v G η hV hT hη hSm n t j hj S hP ht w β' hSt
  obtain ⟨-, y, hy, -⟩ := hSep K n j S.a t S.M S.base_mem ht S.pow_mem
  have hR : IsRelativePBasis (⊥ : IntermediateField k S.M) (modelBasis S y) := by
    rw [modelBasis_eq S y hj]
    exact isRelativePBasis_comp_equiv hy _
  have hF := (hVC S.M P n _ S.Φ S.vc (Desingularization.LogResolution.ArtinSchreierFlows.PBasisCardinalRange.cardLtResidueField_range_comp η S.M.val hSm)).1 _
    (isSeparatingBasis_of_isRelativePBasis_bot hR)
  have hCN := hasConstantNorm_jacobian_baseMap hVC hFH S hj hP hSm y hy
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have hfac : (fun m => subst w (β' m)) = DeckTransformations.baseMap S hj := funext fun m => ((hSt.fac m).2).symm
  have hJ' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') :=
    hasConstantNorm_jacobian_of_jacobian_subst hSt.quot (fun m => (hSt.fac m).1) (by rw [hfac]; exact hCN)
  intro Q _ _ instQ i hQ hi a ha
  obtain ⟨hac, hsph, hon, -, -⟩ := hQ
  clear instQ
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  let i' : P →ₐ[k] Q := { i with commutes' := fun _ => rfl }
  have hQ' : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q := isLargeValuedField_of_isometry hP i' hi hac hsph hon
  let E : DeckTransformations.BigIsometricExtension k P := ⟨Q, hQ', i', hi⟩
  obtain ⟨S', hS', -⟩ := hBC K P v G η hV hT hη hSm n t j S E hP
  obtain ⟨g, τ, hc, hconj⟩ :=
    exists_isConjugatePair_baseChange_flat hVol hFH hCF hPts hQBC S hj hP hSm y hR hF hCN hSt hJ' E S' hS' a ha
  exact ⟨g, τ, hc, hconj⟩

end Desingularization.LogResolution.ArtinSchreierFlows
