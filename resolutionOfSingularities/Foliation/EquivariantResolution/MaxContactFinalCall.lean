import Mathlib
import Foliation.EquivariantResolution.MaxContactLoopLift

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

theorem coverCorrection_opensCoprod (hCC : ExistsChartCorrectedDerivation.{u}) (hSG : SigmaDerivationsGlue.{u}) (hSP : SigmaPreservesOfSummands.{u})
    (hSI : SigmaLocallyInIdealDerOfSummands.{u}) {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (ι : Type u) (U : ι → X.Opens)
    (E : List X.IdealSheafData)
    (hch : ∀ α : ι, IsAffineOpen (U α) ∧
        ∃ (m : ℕ) (c : EtaleChart p (U α) m) (a : ℕ → Option (Fin m)),
          (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
          (∀ i, ∀ h : i < E.length, a i = none → restrictIdeal (E[i]'h) (U α) = ⊤) ∧
          (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
            restrictIdeal (E[i]'h) (U α) = c.coordIdeal {t}))
    (H : X.IdealSheafData) (F : List X.IdealSheafData) (hE : E = H :: F)
    (W : X.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hHN : H ≤ derivIdealSheafIter k p (μ - 1) W)
    (θ : SchemeDerivation k X p) (hW : θ.Preserves W) (hF : ∀ D ∈ F, θ.Preserves D)
    (Θ : SchemeDerivation k (opensCoprod X U) (opensCoprodDesc X U ≫ p))
    (hΘ : Θ.IsLift (opensCoprodDesc X U) θ) :
    ∃ Θ' : SchemeDerivation k (opensCoprod X U) (opensCoprodDesc X U ≫ p),
      (∀ s : ℕ, Θ'.Preserves ((tunedSheaf k p W μ s).comap (opensCoprodDesc X U))) ∧
      (∀ D ∈ E, Θ'.Preserves (D.comap (opensCoprodDesc X U))) ∧
      LocallyInIdealDerivations (SchemeDerivation.sub Θ Θ') ((derivIdealSheafIter k p (μ - 1) W).comap (opensCoprodDesc X U)) := by
  let Fam : ι → Scheme.{u} := fun i => (U i).toScheme
  have hιp : ∀ α, Sigma.ι Fam α ≫ opensCoprodDesc X U ≫ p = (U α).ι ≫ p :=
    fun α => sigmaι_opensCoprodDesc_assoc X U α p
  have hιc : ∀ α (J : X.IdealSheafData),
      (J.comap (opensCoprodDesc X U)).comap (Sigma.ι Fam α) = J.comap (U α).ι := by
    intro α J
    rw [← Scheme.IdealSheafData.comap_comp, sigmaι_opensCoprodDesc]

  have hres : ∀ α, ∃ θα : SchemeDerivation k (Fam α) (Sigma.ι Fam α ≫ opensCoprodDesc X U ≫ p),
      θα.IsLift (Sigma.ι Fam α) Θ := fun α =>
    (existsUniqueLiftOpenImmersion k _ _ (opensCoprodDesc X U ≫ p) (Sigma.ι Fam α) Θ).exists
  choose θα hθα using hres
  have hθαX : ∀ α, (withStructMap' (hιp α) (θα α)).IsLift (U α).ι θ := by
    intro α
    have := derivationLiftComp k X _ _ p _ _ (opensCoprodDesc X U) (Sigma.ι Fam α) θ Θ (θα α) hΘ (hθα α)
    rw [sigmaι_opensCoprodDesc] at this
    exact this
  have hcorr : ∀ α, ∃ θ' : SchemeDerivation k (U α).toScheme ((U α).ι ≫ p),
      (∀ s : ℕ, θ'.Preserves ((tunedSheaf k p W μ s).comap (U α).ι)) ∧
      (∀ D ∈ E, θ'.Preserves (D.comap (U α).ι)) ∧
      LocallyInIdealDerivations (SchemeDerivation.sub (withStructMap' (hιp α) (θα α)) θ') ((derivIdealSheafIter k p (μ - 1) W).comap (U α).ι) := by
    intro α
    obtain ⟨hUa, m, c, a, h1, h2, h3⟩ := hch α
    exact hCC k X p (U α) hUa m c E a h1 h2 h3 H F hE W μ hμ hHN θ hW hF _ (hθαX α)
  choose θ' hθ'T hθ'E hθ'N using hcorr
  let θ'' : ∀ α, SchemeDerivation k (Fam α) (Sigma.ι Fam α ≫ opensCoprodDesc X U ≫ p) :=
    fun α => withStructMap' (hιp α).symm (θ' α)
  obtain ⟨Θ', hΘ'⟩ := hSG k ι Fam (opensCoprodDesc X U ≫ p) θ''
  refine ⟨Θ', fun s => ?_, fun D hD => ?_, ?_⟩
  · refine hSP k ι Fam _ Θ' θ'' hΘ' _ (fun α => ?_)
    rw [hιc]
    exact hθ'T α s
  · refine hSP k ι Fam _ Θ' θ'' hΘ' _ (fun α => ?_)
    rw [hιc]
    exact hθ'E α D hD
  · refine hSI k ι Fam _ (SchemeDerivation.sub Θ Θ') (fun α => SchemeDerivation.sub (θα α) (θ'' α))
      (fun α => (derivationLiftAddSub k _ _ _ _ _ Θ Θ' (θα α) (θ'' α) (hθα α) (hΘ' α)).2) _ (fun α => ?_)
    rw [hιc]
    exact locallyInIdealDerivations_congr_der _ _ rfl _ (locallyInIdealDerivations_withStructMap' (hιp α).symm _ _ (hθ'N α))

theorem liftsAlongBlowupData_finalCall (hM : LiftsPreserveMarkedIdealAndBoundary.{u}) (hT : LiftsAlongStrictPullbackSeqIff.{u}) (hCL : OpensCoprodDescIsLocalIso.{u})
    (hFA : ExistsFiniteAffineSNCChartCover.{u}) (hHyp : AdmissibleHypersurfaceLeDerivIdealIter.{u}) (hCC : ExistsChartCorrectedDerivation.{u})
    (hSG : SigmaDerivationsGlue.{u}) (hSP : SigmaPreservesOfSummands.{u}) (hSIN : SigmaLocallyInIdealDerOfSummands.{u}) (hCl : LiftsAlongMarkedSeqOfDifferenceInDerivIdealIter.{u})
    (hMI : IsMarkedAlongSeqOfBlowupDataIsMarked.{u}) (hMP : IsMarkedAlongSeqStrictPullbackOfLocalIso.{u})
    (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) (n : ℕ)
    (hD : ∀ j : ℕ, DivisorReductionLiftsDerivations (fun d => d ≤ n) j ((kollarRules hres).stageDivisor n j))
    (T S : MarkedTriple.{u}) (hTn : T.dim ≤ n) (hVS : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @IsAdmissibleHypersurface S.base _ S.scheme S.structMap hVS.locallyOfFiniteType S.ideal S.mult H)
    (hHsnc : IsSNCPosition S.structMap [H])
    (θS : SchemeDerivation S.base S.scheme S.structMap) (hSI : θS.Preserves S.ideal)
    (hSB : ∀ D ∈ S.boundary, θS.Preserves D)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (θs : ∀ i, SchemeDerivation S.base (s.obj i) (BlowupData.proj s.toBlowupData i ≫ S.structMap))
    (h0 : (θs 0).IsLift s.isoZero.hom θS)
    (hs : ∀ i, i < s.length → (θs i).Preserves (s.center i) ∧ (θs (i + 1)).IsLift (s.map i) (θs i))
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hdim : (MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length).dim ≤ T.dim)
    (hmk : (BlowupData.ofSeq ((kollarRules hres).stageDivisor n 0
        (MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length)).toBlowupSeq).IsMarked
        (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult (s.boundary s.length)) :
    LiftsAlongBlowupSeq ((kollarRules hres).stageDivisor n 0
        (MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length)).toBlowupSeq
      (BlowupData.proj s.toBlowupData s.length ≫ S.structMap) (θs s.length) := by
  have e : BlowupData.proj s.toBlowupData s.length ≫ S.structMap = s.proj s.length ≫ S.structMap := by
    rw [MarkedBlowupData.proj_eq]
  have : CharZero S.base := hVS.charZero
  let θr : SchemeDerivation S.base (s.obj s.length) (s.proj s.length ≫ S.structMap) := withStructMap' e (θs s.length)
  have hpres := liftsPreserveMarkedIdealAndBoundary_blowupData hM s θS θs h0 hs hSI hSB s.length le_rfl
  have hsnc := isSNCPosition_trackedIdeal_cons_drop OrderRedBody.starFacts S hVS hO H hH s
    (MaxContactStepTwo.isSNCPosition_trackedIdeal_zero S s H hHsnc) s.length le_rfl
  have hVc : (MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length).Valid :=
    MaxContactStepTwo.valid_callTriple OrderRedBody.starFacts S hVS s hft _ _ hsnc
  have hOc := CallStep.orderBounded_callTriple OrderRedBody.starFacts S hVS hVS.one_le_mult hO s hft _ _ hVc
  have hDc := CallStep.dBalanced_callTriple OrderRedBody.starFacts S hVS hVS.one_le_mult hO s hft _ _ hVc
  have hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap) := hVc.smooth
  have hadm := @isAdmissibleHypersurface_trackedIdeal OrderRedBody.starFacts S hVS hO H hH s s.length le_rfl hft
  have hHN := hHyp S.base (s.obj s.length) (s.proj s.length ≫ S.structMap) (s.ideal s.length)
    (MaxContactBody.trackedIdeal s H s.length) S.mult hVS.one_le_mult hadm
  have hcomp : CompactSpace ↥(s.obj s.length) := by
    have : QuasiCompact (s.proj s.length ≫ S.structMap) := hVc.quasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (s.proj s.length ≫ S.structMap)
  obtain ⟨ι, hfin, U, hU, hch⟩ := hFA S.base (s.obj s.length) (s.proj s.length ≫ S.structMap)
    (MaxContactBody.trackedIdeal s H s.length :: (s.boundary s.length).drop S.boundary.length) hcomp hsnc.2
  have hloc := hCL (s.obj s.length) ι U
  have hsurjM := surjective_opensCoprodDesc (s.obj s.length) U hU
  have het : AlgebraicGeometry.Etale (opensCoprodDesc (s.obj s.length) U) := etale_opensCoprodDesc _ U
  obtain ⟨Θr, hΘr, -⟩ := existsUniqueLiftLocalIso S.base (s.obj s.length) _ (s.proj s.length ≫ S.structMap)
    (opensCoprodDesc (s.obj s.length) U) hloc θr
  obtain ⟨Θ', hΘ'T, hΘ'E, hΘ'N⟩ := coverCorrection_opensCoprod hCC hSG hSP hSIN (s.proj s.length ≫ S.structMap) ι U _ hch
    _ _ rfl (s.ideal s.length) S.mult hVS.one_le_mult hHN θr hpres.1
    (fun D hD => hpres.2 D (List.mem_of_mem_drop hD)) Θr hΘr
  have haff : IsAffine (opensCoprod (s.obj s.length) U) := isAffine_opensCoprod _ U (fun α => (hch α).1)
  have hqc : QuasiCompact (opensCoprodDesc (s.obj s.length) U ≫ s.proj s.length ≫ S.structMap) := inferInstance
  have hsmh : AlgebraicGeometry.Smooth (opensCoprodDesc (s.obj s.length) U) := by infer_instance
  have hVSP := OrderRedBody.validSmoothPullback.{u}
  unfold OrderRed.ValidSmoothPullback at hVSP
  have hVf' := @hVSP
    (MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length) hVc
    (opensCoprod (s.obj s.length) U) (opensCoprodDesc (s.obj s.length) U ≫ s.proj s.length ≫ S.structMap)
    (opensCoprodDesc (s.obj s.length) U) hsmh hqc rfl
  have hnoeth0 : AlgebraicGeometry.IsNoetherian (s.obj s.length) := hVc.isNoetherian
  have hnoeth : IsLocallyNoetherian (s.obj s.length) := inferInstance
  have hPf' : ((MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length).pullbackAlong
      (opensCoprod (s.obj s.length) U) (opensCoprodDesc (s.obj s.length) U ≫ s.proj s.length ≫ S.structMap)
      (opensCoprodDesc (s.obj s.length) U)).dim ≤ n :=
    ((schemeDim_le_of_etale (opensCoprodDesc (s.obj s.length) U) hVc.topologicalKrullDim_lt_top).trans
      hdim).trans hTn
  have hOf' : ((MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length).pullbackAlong
      (opensCoprod (s.obj s.length) U) (opensCoprodDesc (s.obj s.length) U ≫ s.proj s.length ≫ S.structMap)
      (opensCoprodDesc (s.obj s.length) U)).OrderBounded := by
    intro y
    have h1 := @orderAt_comap S.base _ _ (s.obj s.length) _ (s.proj s.length ≫ S.structMap) hsm
      (opensCoprodDesc (s.obj s.length) U) hsmh
      (MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length).ideal y
    exact h1.trans_le (hOc _)
  have hDf' : ((MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length).pullbackAlong
      (opensCoprod (s.obj s.length) U) (opensCoprodDesc (s.obj s.length) U ≫ s.proj s.length ≫ S.structMap)
      (opensCoprodDesc (s.obj s.length) U)).DBalanced hVf'.locallyOfFiniteType := by
    have key := @CorrectnessProofs.dBalanced_comap
      (MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length) hVc
      (opensCoprod (s.obj s.length) U) (opensCoprodDesc (s.obj s.length) U ≫ s.proj s.length ≫ S.structMap)
      (opensCoprodDesc (s.obj s.length) U) hsmh rfl hft hVf'.locallyOfFiniteType hDc
    exact key
  have hjf' : 0 < ((MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length).pullbackAlong
      (opensCoprod (s.obj s.length) U) (opensCoprodDesc (s.obj s.length) U ≫ s.proj s.length ≫ S.structMap)
      (opensCoprodDesc (s.obj s.length) U)).boundary.length := by
    show 0 < (([MaxContactBody.finalTracked s H] ++ (s.boundary s.length).drop S.boundary.length).map
      (fun D => D.comap (opensCoprodDesc (s.obj s.length) U))).length
    simp
  have hj0 : 0 < (MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length).boundary.length := by
    show 0 < ([MaxContactBody.finalTracked s H] ++ (s.boundary s.length).drop S.boundary.length).length
    simp
  have hPf : (MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length).dim ≤ n :=
    hdim.trans hTn
  have hLf' := hD 0 _ hVf' hPf' hOf' hDf' hjf' Θ' (hΘ'T (tuneExp S.mult)) (by
    intro D hD'
    obtain ⟨D0, hD0, rfl⟩ := List.mem_map.1 hD'
    exact hΘ'E D0 hD0)
  have hsurjI : AlgebraicGeometry.Surjective (opensCoprodDesc (s.obj s.length) U) := hsurjM
  have hsp := @IsDivisorRedSpec.strictPullback_of_smooth _ _ _ _ (stageDivisorIsDivisorRedSpec hres n 0)
    (MaxContactStep.callTriple S s hft [MaxContactBody.finalTracked s H] S.boundary.length) hVc hPf hOc hDc hj0
    (opensCoprod (s.obj s.length) U) (opensCoprodDesc (s.obj s.length) U ≫ s.proj s.length ≫ S.structMap)
    (opensCoprodDesc (s.obj s.length) U) hsmh hsurjI rfl hVf' hPf' hOf' hDf' hjf'
  have hMA := hMI S.base (s.obj s.length) (s.proj s.length ≫ S.structMap) _ (s.ideal s.length) S.mult
    (s.boundary s.length) hmk
  have hMA' := hMP S.base (s.obj s.length) _ (s.proj s.length ≫ S.structMap) (opensCoprodDesc (s.obj s.length) U)
    hloc _ _ (s.ideal s.length) S.mult hsp hMA
  have hsmq : AlgebraicGeometry.Smooth (opensCoprodDesc (s.obj s.length) U ≫ s.proj s.length ≫ S.structMap) :=
    inferInstance
  have hInN : LocallyInIdealDerivations (SchemeDerivation.sub Θr Θ') (derivIdealSheafIter S.base
      (opensCoprodDesc (s.obj s.length) U ≫ s.proj s.length ≫ S.structMap) (S.mult - 1)
      ((s.ideal s.length).comap (opensCoprodDesc (s.obj s.length) U))) := by
    rw [derivIdealSheafIter_comap S.base (s.proj s.length ≫ S.structMap) (opensCoprodDesc (s.obj s.length) U)]
    exact hΘ'N
  have hLr' := hCl S.base _ _ _ _ S.mult hVS.one_le_mult hMA' Θr Θ' hLf' hInN
  have hLr := (hT S.base (s.obj s.length) _ (s.proj s.length ≫ S.structMap) _ hsurjM.surj hloc _ _ hsp θr Θr hΘr).2 hLr'
  exact liftsAlongBlowupSeq_congr_der _ e θr (θs s.length) rfl hLr

end Foliation.EquivariantResolution
