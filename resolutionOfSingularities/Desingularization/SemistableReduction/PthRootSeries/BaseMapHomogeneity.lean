import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.QuotientCoordsConjugation
import Desingularization.SemistableReduction.PthRootSeries.QuotientBaseChange
import Desingularization.SemistableReduction.OrthonormalFrames.FieldTower
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseChangeJacobian

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs

theorem baseMapHomogeneous_of_fiberSystemHomogeneous {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : ExistsSeparatingBasisOfIntermediate k p) (hVC : VirtualCoordinatesAreUniversalPolydiscFibers k p) (hVol : UniversalPolydiscFiberBaseChangeAndVolume k p) (hFH : UniversalPolydiscFiberIsHomogeneous k) : BaseMapHomogeneous k p := by
  intro K P _ _ _ _ _ v η hV hT hη n t j hj S hP ht
  obtain ⟨-, y, hy, -⟩ := hSep K n j S.a t S.M S.base_mem ht hV.1 S.pow_mem
  have hR : IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k S.M) (modelBasis S y) := by
    rw [modelBasis_eq_sumElim_comp S y hj]; exact isSeparatingTranscendenceBasisOver_comp_equiv hy _
  have hF := (hVC S.M P n _ S.Φ S.vc).1 _ (isSeparatingTranscendenceBasis_of_bot hR)
  have hCN := constNorm_jacobian_baseMap hVC hFH S hj hP y hy
  refine ⟨isBounded_baseMap S hj, hCN, ?_⟩
  intro Q _ _ instQ i hQ hi a ha
  obtain ⟨hac, hsph, hon, -, -⟩ := hQ
  clear instQ
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  let i' : P →ₐ[k] Q := { i with commutes' := fun _ => rfl }
  have hQ' : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q := big_of_isometry hP i' hi hac hsph hon
  obtain ⟨g, τ, hc, hconj⟩ := exists_isConjugatePair_map_baseMap_constantCoeff_eq hVol hFH S hj hP y hR hF hCN i' hi hQ' a ha
  exact ⟨g, τ, hc, hconj⟩

theorem flatBaseMapEtaleInjective_of_quotientBaseChange {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPts : QuotientPolydiscSurjectiveIsometric k p) (hQBC : QuotientBaseChange k p) (hBC : AffinoidFrames.StateBaseChangeExists k p) : FlatBaseMapEtaleInjective k p := by
  intro K P _ _ _ _ _ v η hV hT hη n t j hj S w β' hP hJ hSt
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have hfac : (fun m => subst w (β' m)) = AffinoidFrames.baseMap S hj := funext fun m => ((hSt.fac m).2).symm
  refine ⟨constNorm_jacobian_of_subst_quot hSt.quot (fun m => (hSt.fac m).1) (by rw [hfac]; exact hJ), ?_⟩
  intro E a a' ha ha' heq
  haveI : CompleteSpace E.Q := completeSpace_of_sphericallyComplete E.big.sph
  have hQ := hQBC j P w E hP hSt.quot
  obtain ⟨⟨b, hb, hbw⟩, -⟩ := (hPts j E.Q _ E.big hQ).2 a ha
  obtain ⟨⟨b', hb', hbw'⟩, -⟩ := (hPts j E.Q _ E.big hQ).2 a' ha'
  obtain ⟨S', hS', -⟩ := hBC K P v η hV hT hη n t j S E hP
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hSt.quot.1 m).2
  have hval : ∀ c : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum c (AffinoidFrames.baseMap S' hj m) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum c (map (E.i : P →+* E.Q) (w l))) (map (E.i : P →+* E.Q) (β' m)) := by
    intro c hc m
    rw [baseMap_baseChange S hj E S' hS', (hSt.fac m).2, map_subst (hasSubst_of_constantCoeff_zero hw0)]
    exact evalAt_subst hQ.1 hc (isBounded_map_of_isometry _ E.iso (hSt.fac m).1)
  have hpair : AffinoidFrames.DiscQuotientRel S' hj .flat b b' := by
    show AffinoidFrames.SameBaseValue S' hj b b'
    refine ⟨hb, hb', fun m => ?_⟩
    rw [hval b hb, hval b' hb', show (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E.i : P →+* E.Q) (w l))) = a from
      funext hbw, show (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum b' (map (E.i : P →+* E.Q) (w l))) = a' from funext hbw']
    exact heq m
  have hww := (hSt.sepE E S' hS' b b' hb hb').2 hpair
  funext m
  rw [← hbw m, ← hbw' m]
  exact hww m

theorem flatQuotientCoordsHomogeneous_of_fiberConstantDescends {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : ExistsSeparatingBasisOfIntermediate k p) (hVC : VirtualCoordinatesAreUniversalPolydiscFibers k p) (hVol : UniversalPolydiscFiberBaseChangeAndVolume k p) (hFH : UniversalPolydiscFiberIsHomogeneous k)
    (hCF : FactorsThroughQuotientPolydiscOfFiberConstant k p) (hPts : QuotientPolydiscSurjectiveIsometric k p) (hQBC : QuotientBaseChange k p) (hBC : AffinoidFrames.StateBaseChangeExists k p) :
    FlatQuotientCoordsHomogeneous k p := by
  intro K P _ _ _ _ _ v η hV hT hη n t j hj S hP ht w β' hSt
  obtain ⟨-, y, hy, -⟩ := hSep K n j S.a t S.M S.base_mem ht hV.1 S.pow_mem
  have hR : IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k S.M) (modelBasis S y) := by
    rw [modelBasis_eq_sumElim_comp S y hj]; exact isSeparatingTranscendenceBasisOver_comp_equiv hy _
  have hF := (hVC S.M P n _ S.Φ S.vc).1 _ (isSeparatingTranscendenceBasis_of_bot hR)
  have hCN := constNorm_jacobian_baseMap hVC hFH S hj hP y hy
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have hfac : (fun m => subst w (β' m)) = AffinoidFrames.baseMap S hj := funext fun m => ((hSt.fac m).2).symm
  have hJ' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') :=
    constNorm_jacobian_of_subst_quot hSt.quot (fun m => (hSt.fac m).1) (by rw [hfac]; exact hCN)
  intro Q _ _ instQ i hQ hi a ha
  obtain ⟨hac, hsph, hon, -, -⟩ := hQ
  clear instQ
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  let i' : P →ₐ[k] Q := { i with commutes' := fun _ => rfl }
  have hQ' : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q := big_of_isometry hP i' hi hac hsph hon
  let E : AffinoidFrames.BigIsometricExtension k P := ⟨Q, hQ', i', hi⟩
  obtain ⟨S', hS', -⟩ := hBC K P v η hV hT hη n t j S E hP
  obtain ⟨g, τ, hc, hconj⟩ :=
    exists_conj_quotientCoords_of_isBaseChange hVol hFH hCF hPts hQBC S hj hP y hR hF hCN hSt hJ' E S' hS' a ha
  exact ⟨g, τ, hc, hconj⟩

end Desingularization.SemistableReduction.ArtinSchreierDiscs
