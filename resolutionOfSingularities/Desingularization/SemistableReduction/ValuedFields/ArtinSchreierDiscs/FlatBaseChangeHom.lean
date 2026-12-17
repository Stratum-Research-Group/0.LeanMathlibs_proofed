import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.HomOfFlat
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.QuotientPoints
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SphericallyCompleteTower
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting

theorem hom_baseChange {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : SeparableIntermediate k p) (hVC : valuationCompatibleFiber k p) (hVol : fiberVolume k p) (hFH : fiberHom k) : HomsAgreeOnBase k p := by
  intro K P _ _ _ _ _ v η hV hT hη n t j hj S hP ht
  obtain ⟨-, y, hy, -⟩ := hSep K n j S.a t S.M S.base_mem ht hV.1 S.pow_mem
  have hR : IsRelativelySeparating (⊥ : IntermediateField k S.M) (baseTranslation S y) := by
    rw [translation_eq S y hj]
    exact isSeparable_comp hy _
  have hF := (hVC S.M P n _ S.Φ S.vc).1 _ (isSeparableBasis_of_isSeparable hR)
  have hCN := norm_constantCoeff_jacobian_inverse hVC hFH S hj hP y hy
  refine ⟨hasBoundedCoeffs_inverse S hj, hCN, ?_⟩
  intro Q _ _ instQ i hQ hi a ha
  obtain ⟨hac, hsph, hon, -, -⟩ := hQ
  clear instQ
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  let i' : P →ₐ[k] Q := { i with commutes' := fun _ => rfl }
  have hQ' : LargeAction k Q := le_norm_of_hom hP i' hi hac hsph hon
  obtain ⟨g, τ, hc, hconj⟩ := hom_of_forall hVol hFH S hj hP y hR hF hCN i' hi hQ' a ha
  exact ⟨g, τ, hc, hconj⟩

theorem flat_injective {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPts : quotientPoints k p) (hQBC : quotientBaseChange k p) (hBC : AffineSemistableModels.StandardBaseChange k p) : InjectiveOfFlat k p := by
  intro K P _ _ _ _ _ v η hV hT hη n t j hj S w β' hP hJ hSt
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have hfac : (fun m => subst w (β' m)) = AffineSemistableModels.beta S hj := funext fun m => ((hSt.fac m).2).symm
  refine ⟨norm_constantCoeff_jacobian_quotient hSt.quot (fun m => (hSt.fac m).1) (by rw [hfac]; exact hJ), ?_⟩
  intro E a a' ha ha' heq
  haveI : CompleteSpace E.Q := completeSpace_of_sphericallyComplete E.big.sph
  have hQ := hQBC j P w E hP hSt.quot
  obtain ⟨⟨b, hb, hbw⟩, -⟩ := (hPts j E.Q _ E.big hQ).2 a ha
  obtain ⟨⟨b', hb', hbw'⟩, -⟩ := (hPts j E.Q _ E.big hQ).2 a' ha'
  obtain ⟨S', hS', -⟩ := hBC K P v η hV hT hη n t j S E hP
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hSt.quot.1 m).2
  have hval : ∀ c : Fin j → E.Q, GlobalFrames.IsInDomain c → ∀ m, evalAt c (AffineSemistableModels.beta S' hj m) =
      evalAt (fun l => evalAt c (map (E.i : P →+* E.Q) (w l))) (map (E.i : P →+* E.Q) (β' m)) := by
    intro c hc m
    rw [inverse_baseChange S hj E S' hS', (hSt.fac m).2, map_subst (hasSubst_of_constantCoeff_zero hw0)]
    exact evalAt_subst hQ.1 hc (hasBoundedCoeffs_map _ E.iso (hSt.fac m).1)
  have hpair : AffineSemistableModels.IsRelated S' hj .flat b b' := by
    show AffineSemistableModels.pairing S' hj b b'
    refine ⟨hb, hb', fun m => ?_⟩
    rw [hval b hb, hval b' hb', show (fun l => evalAt b (map (E.i : P →+* E.Q) (w l))) = a from
      funext hbw, show (fun l => evalAt b' (map (E.i : P →+* E.Q) (w l))) = a' from funext hbw']
    exact heq m
  have hww := (hSt.sepE E S' hS' b b' hb hb').2 hpair
  funext m
  rw [← hbw m, ← hbw' m]
  exact hww m

theorem hom_flat {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : SeparableIntermediate k p) (hVC : valuationCompatibleFiber k p) (hVol : fiberVolume k p) (hFH : fiberHom k)
    (hCF : HasConstantFibers k p) (hPts : quotientPoints k p) (hQBC : quotientBaseChange k p) (hBC : AffineSemistableModels.StandardBaseChange k p) :
    IsFlatMorphism k p := by
  intro K P _ _ _ _ _ v η hV hT hη n t j hj S hP ht w β' hSt
  obtain ⟨-, y, hy, -⟩ := hSep K n j S.a t S.M S.base_mem ht hV.1 S.pow_mem
  have hR : IsRelativelySeparating (⊥ : IntermediateField k S.M) (baseTranslation S y) := by
    rw [translation_eq S y hj]
    exact isSeparable_comp hy _
  have hF := (hVC S.M P n _ S.Φ S.vc).1 _ (isSeparableBasis_of_isSeparable hR)
  have hCN := norm_constantCoeff_jacobian_inverse hVC hFH S hj hP y hy
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have hfac : (fun m => subst w (β' m)) = AffineSemistableModels.beta S hj := funext fun m => ((hSt.fac m).2).symm
  have hJ' : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian β') :=
    norm_constantCoeff_jacobian_quotient hSt.quot (fun m => (hSt.fac m).1) (by rw [hfac]; exact hCN)
  intro Q _ _ instQ i hQ hi a ha
  obtain ⟨hac, hsph, hon, -, -⟩ := hQ
  clear instQ
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  let i' : P →ₐ[k] Q := { i with commutes' := fun _ => rfl }
  have hQ' : LargeAction k Q := le_norm_of_hom hP i' hi hac hsph hon
  let E : AffineSemistableModels.FieldExtensionData k P := ⟨Q, hQ', i', hi⟩
  obtain ⟨S', hS', -⟩ := hBC K P v η hV hT hη n t j S E hP
  obtain ⟨g, τ, hc, hconj⟩ :=
    hom_of_flat hVol hFH hCF hPts hQBC S hj hP y hR hF hCN hSt hJ' E S' hS' a ha
  exact ⟨g, τ, hc, hconj⟩

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
