import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UnitDiscPointLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace LiftConstOnBlowupTransfer

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ KV Kh : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] [Field Kh] [Algebra Λ Kh]
  {mt : ℕ} {t : Fin mt → Λ}

noncomputable def restrictUntiltPoint (ι : KV →ₐ[Λ] Kh) (Q' : UntiltPoint Vp Λ Kh t) : UntiltPoint Vp Λ KV t where
  ξ := Q'.ξ
  dist := Q'.dist
  R := Q'.R.comap ι
  η := Q'.η.comp (AlgHom.codRestrict (ι.comp (Subalgebra.val _)) Q'.R (fun x => x.2)).toRingHom
  ker := fun x => by
    rw [LiftNormAndSncPrincipalTransfer.isUnitIn_comap_iff]
    exact Q'.ker ⟨ι x, x.2⟩
  adm := fun i => by
    have h := Q'.adm i
    rw [← AlgHom.commutes (AlgHom.codRestrict (ι.comp (Subalgebra.val (Q'.R.comap ι))) Q'.R (fun x => x.2)) (t i)] at h
    exact h
  bdd := fun c => by
    have h := Q'.bdd c
    rw [← AlgHom.commutes (AlgHom.codRestrict (ι.comp (Subalgebra.val (Q'.R.comap ι))) Q'.R (fun x => x.2)) c] at h
    exact h

theorem isRestriction_restrictPoint (ι : KV →ₐ[Λ] Kh) (Q' : UntiltPoint Vp Λ Kh t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι Q' (restrictUntiltPoint ι Q') :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem algebraMap_cast {a b : WittVector p O} (h : a = b) (c : WittVector p O) :
    algebraMap (UntiltRing Vp a) (UntiltField Vp a) (Ideal.Quotient.mk _ c) =
      cast (congrArg (UntiltField Vp) h.symm) (algebraMap (UntiltRing Vp b) (UntiltField Vp b) (Ideal.Quotient.mk _ c)) := by
  subst h; rfl

theorem cast_sub {a b : WittVector p O} (h : a = b) (z w : UntiltField Vp b) :
    (cast (congrArg (UntiltField Vp) h.symm) z : UntiltField Vp a) - cast (congrArg (UntiltField Vp) h.symm) w =
      cast (congrArg (UntiltField Vp) h.symm) (z - w) := by
  subst h; rfl

theorem eq_of_cast_eq {a b : WittVector p O} (h : a = b) (z w : UntiltField Vp b)
    (e : (cast (congrArg (UntiltField Vp) h.symm) z : UntiltField Vp a) = cast (congrArg (UntiltField Vp) h.symm) w) : z = w := by
  subst h; exact e

theorem untiltFieldNorm_sub_eq_of_isRestriction {ι : KV →ₐ[Λ] Kh} {P' : UntiltPoint Vp Λ Kh t} {P : UntiltPoint Vp Λ KV t} (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P)
    (x : KV) (hx : x ∈ P.R) (hx' : ι x ∈ P'.R) (c : WittVector p O) :
    untiltFieldNorm Vp P.ξ (P.η ⟨x, hx⟩ - algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ c)) =
      untiltFieldNorm Vp P'.ξ (P'.η ⟨ι x, hx'⟩ - algebraMap (UntiltRing Vp P'.ξ) (UntiltField Vp P'.ξ) (Ideal.Quotient.mk _ c)) := by
  obtain ⟨h, -, hη⟩ := hr
  rw [hη x hx hx', algebraMap_cast h c, cast_sub h, LiftNormAndSncPrincipalTransfer.untiltFieldNorm_cast h]

theorem algebraMap_eq_of_isRestriction {ι : KV →ₐ[Λ] Kh} {P' : UntiltPoint Vp Λ Kh t} {P : UntiltPoint Vp Λ KV t} (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P)
    (x : KV) (hx : x ∈ P.R) (hx' : ι x ∈ P'.R) (c : WittVector p O)
    (e : algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ c) = P.η ⟨x, hx⟩) :
    algebraMap (UntiltRing Vp P'.ξ) (UntiltField Vp P'.ξ) (Ideal.Quotient.mk _ c) = P'.η ⟨ι x, hx'⟩ := by
  obtain ⟨h, -, hη⟩ := hr
  rw [hη x hx hx', algebraMap_cast h c] at e
  exact eq_of_cast_eq h _ _ e

theorem mem_of_isRestriction {ι : KV →ₐ[Λ] Kh} {P' : UntiltPoint Vp Λ Kh t} {P : UntiltPoint Vp Λ KV t} (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P)
    {x : KV} (hx : x ∈ P.R) : ι x ∈ P'.R := by
  have := hr.2.1; rw [this] at hx; exact hx

theorem sameGeometricCenter_of_isRestriction {ι : KV →ₐ[Λ] Kh} {P' Q' : UntiltPoint Vp Λ Kh t} {P Q : UntiltPoint Vp Λ KV t} (hrP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P)
    (hrQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι Q' Q) {R' : Subalgebra Λ Kh} {R : Subalgebra Λ KV}
    (h1 : ∀ x ∈ R, ι x ∈ R') (h2 : ∀ x ∈ nonUnitsIn R, ι x ∈ nonUnitsIn R') (hs : HasSameGeometricCenter P' Q' R') :
    HasSameGeometricCenter P Q R := by
  have d := LiftNormAndSncPrincipalTransfer.dominates_comap h1 h2
  refine ⟨LiftNormAndSncPrincipalTransfer.isCenter_of_dominates (LiftNormAndSncPrincipalTransfer.isCenter_comap_of_isRestriction hrP hs.1) d,
    LiftNormAndSncPrincipalTransfer.isCenter_of_dominates (LiftNormAndSncPrincipalTransfer.isCenter_comap_of_isRestriction hrQ hs.2.1) d, fun f hP hQ hf a ha => ?_⟩
  have hP' := mem_of_isRestriction hrP hP
  have hQ' := mem_of_isRestriction hrQ hQ
  rw [untiltFieldNorm_sub_eq_of_isRestriction hrQ f hQ hQ']
  exact hs.2.2 (ι f) hP' hQ' (h1 f hf) a (algebraMap_eq_of_isRestriction hrP f hP hP' a ha)

end

end LiftConstOnBlowupTransfer

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
