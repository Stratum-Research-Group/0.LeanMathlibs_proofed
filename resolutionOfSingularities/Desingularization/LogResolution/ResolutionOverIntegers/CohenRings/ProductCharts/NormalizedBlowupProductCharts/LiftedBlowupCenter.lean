import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupSeparated
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupLocalizationConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CenterUnderRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.DominationOfValuationRings
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NormalizeIntegral
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LocalSubalgebras
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.centerOnLiftedBlowupIsPolynomialLocalization (hstd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltFrame Vp Λ kb red F V Tv r₀ om) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CenterOnLiftedBlowupIsPolynomialLocalization yy := by
  intro I _ P P' _ hr _ R hR hc R' hR' hc'
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have hsep := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.eq_of_dominates_of_valuationRing hstd
  set ι := yy.tiltData.ι with hιdef
  have hι : ∀ x, algebraMap KV yy.tiltData.Kh x = ι x := yy.tiltData.clauses.1
  obtain ⟨R₀, hR₀, h1, h2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.exists_mem_normalizedBlowup_dominated ι V I yy.tiltData.T.F.X (R' := R') (by exact hR')
  have cR₀ : IsCenter P R₀ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftNormAndSncPrincipalTransfer.isCenter_of_dominates (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftNormAndSncPrincipalTransfer.isCenter_comap_of_isRestriction hr hc') (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftNormAndSncPrincipalTransfer.dominates_comap h1 h2)
  have hRR₀ : R₀ = R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.center_unique hCy (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.TraceNonUnitsIdeal.normalizedBlowup_separated hsep I) P hR₀ hR cR₀ hc
  subst hRR₀
  obtain ⟨R₂, hR₂, j₂, hj₂, hj₂0, A₂, hA₂, ⟨pR, hpR, hRpR⟩, dRR₂⟩ := hR₀
  obtain ⟨S, hS, jS, hjS, hjS0, A', hA', ⟨p', hp', rfl⟩, dRS⟩ := hR'
  have cS : IsCenter P' S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftNormAndSncPrincipalTransfer.isCenter_of_dominates hc' dRS
  have cS₀ : IsCenter P (S.comap ι) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftNormAndSncPrincipalTransfer.isCenter_comap_of_isRestriction hr cS
  have cR₂ : IsCenter P R₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftNormAndSncPrincipalTransfer.isCenter_of_dominates cR₀ dRR₂
  have hLocallyMixedLaurent : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsLocallyMixedLaurentOver yy.FV.X yy.tiltData.T.F.X := yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [yy.FV_X] at hLocallyMixedLaurent
  obtain ⟨Ach, e₁, e₂, z, h, hAch, hAchV, hzind, hh, hh0, ⟨qS, hqS, hSq⟩, -⟩ := hLocallyMixedLaurent S hS
  subst hSq
  have hzC : ∀ i, z i ∈ localizationAt (Algebra.adjoin Λ ((mapToExtensionField (K' := yy.tiltData.Kh) Ach : Set yy.tiltData.Kh) ∪ Set.range z ∪
      {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹} ∪ {h⁻¹})) qS := fun i =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt _ _ (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
  have hAS : ∀ a ∈ Ach, ι a ∈ localizationAt (Algebra.adjoin Λ ((mapToExtensionField (K' := yy.tiltData.Kh) Ach : Set yy.tiltData.Kh) ∪ Set.range z ∪
      {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹} ∪ {h⁻¹})) qS := fun a ha => by
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt _ _ (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ?_))))
    rw [← hι]; exact Subalgebra.mem_map.2 ⟨a, ha, rfl⟩
  obtain ⟨p₀, hp₀, dom0⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.AdjoinLocalization.exists_prime_dominates_localizationAt ι hqS hAS
  have cS0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftNormAndSncPrincipalTransfer.isCenter_of_dominates cS₀ dom0
  have e0 : localizationAt Ach p₀ = R₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.center_unique hCy hsep P (hAchV ⟨p₀, hp₀, rfl⟩) hR₂ cS0 cR₂
  have hAchR : ∀ a ∈ Ach, a ∈ R₀ := fun a ha => dRR₂.1 (e0 ▸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt Ach p₀ ha)
  have dS0R2 := e0 ▸ dom0
  have hzR' : ∀ i, z i ∈ localizationAt A' p' := fun i => dRS.1 (hzC i)
  have hBR' : Algebra.adjoin Λ (ι '' (R₀ : Set KV) ∪ Set.range z) ≤ localizationAt A' p' := Algebra.adjoin_le (by
    rintro y (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · exact h1 a ha
    · exact hzR' i)
  have hLR' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.TraceNonUnitsIdeal.localizationAt_traceNonUnitsIdeal_le hp' hBR'
  have hBL : Algebra.adjoin Λ (ι '' (R₀ : Set KV) ∪ Set.range z) ≤ localizationAt _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.TraceNonUnitsIdeal.traceNonUnitsIdeal hp' hBR') :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt _ _
  have hΘ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.AdjoinLocalization.eval₂Hom_injective_of_algebraicIndependent ι hι hzind
  have hfr := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.AdjoinLocalization.algebraicIndependent_of_injective_eval₂Hom ι hΘ
  have hcl : Subfield.closure (Set.range ι ∪ Set.range z) = ⊤ := by
    have hk : ∀ c : Λ, algebraMap Λ yy.tiltData.Kh c ∈ (Subfield.closure (Set.range ι ∪ Set.range z)).toSubsemiring :=
      fun c => by rw [← ι.commutes c]; exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
    let FA : Subalgebra Λ yy.tiltData.Kh := ⟨_, hk⟩
    have hCF := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.AdjoinLocalization.adjoin_inv_le_of_inv_mem (M := FA) ι hι (fun a _ => Subfield.subset_closure (Or.inl ⟨a, rfl⟩))
      (fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
      (fun y hy _ => (Subfield.closure (Set.range ι ∪ Set.range z)).inv_mem hy) hh
    have hLocalizationLe : localizationAt _ qS ≤ FA := Algebra.adjoin_le (by
      rintro x (hx | ⟨c, -, rfl⟩)
      · exact hCF hx
      · exact (Subfield.closure (Set.range ι ∪ Set.range z)).inv_mem (hCF c.2))
    have hAAc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart yy.tiltData.AA := yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.2.2.1
    have hXAA : yy.tiltData.T.F.X = spec yy.tiltData.AA := yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hAAS : yy.tiltData.AA ≤ localizationAt _ qS := by
      have hS' := hS
      rw [hXAA] at hS'
      obtain ⟨q', -, hq'⟩ := hS'
      rw [hq']; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt _ _
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hAAc.2.1 y
    exact (Subfield.closure (Set.range ι ∪ Set.range z)).div_mem (hLocalizationLe (hAAS ha)) (hLocalizationLe (hAAS hb))
  set L := localizationAt (Algebra.adjoin Λ (ι '' (R₀ : Set KV) ∪ Set.range z)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.TraceNonUnitsIdeal.traceNonUnitsIdeal hp' hBR') with hL
  have hRn : ∀ x : KV, IsIntegral R₀ x → x ∈ R₀ := by
    rw [hRpR]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_of_isIntegral hpR (by rw [hA₂]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.mem_normalization_of_isIntegral _)
  have hBn := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.AdjoinLocalization.mem_adjoin_of_isIntegral ι z hRn hfr hcl
  have hLn : ∀ x, IsIntegral L x → x ∈ L := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_of_isIntegral (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.TraceNonUnitsIdeal.traceNonUnitsIdeal_isPrime hp' hBR') hBn
  have hCL := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.AdjoinLocalization.adjoin_inv_le_of_inv_mem ι hι (M := L) (fun a ha => hBL (Algebra.subset_adjoin (Or.inl ⟨a, hAchR a ha, rfl⟩)))
    (fun i => hBL (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
    (fun y hy hy' => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.TraceNonUnitsIdeal.inv_mem_localizationAt_traceNonUnitsIdeal_of_inv_mem hp' hBR' hy (dRS.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt _ qS hy'))) hh
  have hSL : localizationAt _ qS ≤ L := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.TraceNonUnitsIdeal.localizationAt_le_localizationAt_traceNonUnitsIdeal hp' hBR' hCL dRS.1
  have hι0 : ι j₂ ≠ 0 := (map_ne_zero ι).2 hj₂0
  have hR2R : ∀ f ∈ I R₂, ι f * (ι j₂)⁻¹ ∈ L := fun f hf => by
    have hfR : f / j₂ ∈ R₀ := by
      rw [hRpR]; refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt _ _ ?_
      rw [hA₂]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
    rw [← div_eq_mul_inv, ← map_div₀]
    exact hBL (Algebra.subset_adjoin (Or.inl ⟨_, hfR, rfl⟩))
  have hpull : ∀ g ∈ pullback V I ((localizationAt _ qS).comap ι), ι g * (ι j₂)⁻¹ ∈ L :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.AdjoinLocalization.mul_mem_of_mem_spanIn ι (fun r hr => hSL hr) (fun x ⟨T, hT, dT, hxT⟩ => by
      have eT : T = R₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.center_unique hCy hsep P hT hR₂ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftNormAndSncPrincipalTransfer.isCenter_of_dominates cS₀ dT) cR₂
      subst eT; exact hR2R x hxT)
  have hJ : ∀ y ∈ liftIdeal yy I (localizationAt _ qS), y * (ι j₂)⁻¹ ∈ L := fun y hy => by
    have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.AdjoinLocalization.mul_mem_of_mem_spanIn (AlgHom.id Λ yy.tiltData.Kh) (L := L) (fun r hr => hSL hr)
      (X := ι '' (pullback V I ((localizationAt _ qS).comap ι) : Set KV)) (c := (ι j₂)⁻¹)
      (by rintro x ⟨g, hg, rfl⟩; exact hpull g hg) y hy
    simpa using this
  have hj2J : ι j₂ ∈ liftIdeal yy I (localizationAt _ qS) :=
    Submodule.subset_span ⟨j₂, Submodule.subset_span ⟨R₂, hR₂, dS0R2, hj₂⟩, rfl⟩
  have hdivR' : ∀ y ∈ liftIdeal yy I (localizationAt _ qS), y / jS ∈ localizationAt A' p' := fun y hy => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt _ _ (by
    rw [hA']; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)))
  have hu' : (jS * (ι j₂)⁻¹)⁻¹ ∈ L := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.TraceNonUnitsIdeal.inv_mem_localizationAt_traceNonUnitsIdeal_of_inv_mem hp' hBR' (hJ jS hjS) (by
    rw [mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]; exact hdivR' _ hj2J)
  have hJL : ∀ y ∈ liftIdeal yy I (localizationAt _ qS), y / jS ∈ L := fun y hy => by
    have e : y / jS = (y * (ι j₂)⁻¹) * (jS * (ι j₂)⁻¹)⁻¹ := by field_simp
    rw [e]; exact mul_mem (hJ y hy) hu'
  have hA'L : A' ≤ L := by
    rw [hA']
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.TraceNonUnitsIdeal.normalization_le_of_integrallyClosed (Algebra.adjoin_le ?_) hLn
    rintro y (hy | ⟨f, hf, rfl⟩)
    · exact hSL hy
    · exact hJL f hf
  have heq : localizationAt A' p' = L := le_antisymm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.TraceNonUnitsIdeal.localizationAt_le_localizationAt_traceNonUnitsIdeal hp' hBR' hA'L le_rfl) hLR'
  refine ⟨?_, e₁ + e₂, z, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.TraceNonUnitsIdeal.traceNonUnitsIdeal hp' hBR', hfr, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.TraceNonUnitsIdeal.traceNonUnitsIdeal_isPrime hp' hBR', heq⟩
  ext x
  refine ⟨fun hx => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.AdjoinLocalization.mem_of_mem_localizationAt_adjoin ι z hΘ hp' hzR' h2 hBR' ?_, fun hx => h1 x hx⟩
  rw [← hL, ← heq]; exact hx

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
