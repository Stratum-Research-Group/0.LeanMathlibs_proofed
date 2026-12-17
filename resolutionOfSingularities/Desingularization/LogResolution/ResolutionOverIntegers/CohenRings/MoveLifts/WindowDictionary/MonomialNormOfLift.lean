import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.MonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ModelSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra

universe u

namespace monomialNormEqLiftValue

theorem prod_pow_mem {K : Type*} [Field K] {Λ : Type*} [CommRing Λ] [Algebra Λ K] {R : Subalgebra Λ K} {r : ℕ}
    {X : Fin r → K} (hX : ∀ i, X i ∈ R) (b : Fin r → ℕ) : (∏ i, X i ^ b i) ∈ R :=
  prod_mem fun i _ => pow_mem (hX i) _

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K'] {m : ℕ} {t : Fin m → Λ}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem untiltFieldNorm_cast {ξ ξ' : WittVector p O} (h : ξ = ξ') (z : UntiltField Vp ξ') :
    untiltFieldNorm Vp ξ (cast (congrArg (UntiltField Vp) h.symm) z) = untiltFieldNorm Vp ξ' z := by
  subst h; rfl

theorem seminorm_eq_of_isRestriction {ι : K →ₐ[Λ] K'} {P' : UntiltPoint Vp Λ K' t} {P : UntiltPoint Vp Λ K t} (h : UntiltPointRestriction.IsRestriction ι P' P) (f : K) :
    P.seminorm f = P'.seminorm (ι f) := by
  obtain ⟨hξ, hR, hη⟩ := h
  unfold UntiltPoint.seminorm
  by_cases hf : f ∈ P.R
  · have hf' : ι f ∈ P'.R := by rw [hR] at hf; exact hf
    rw [dif_pos hf, dif_pos hf', hη f hf hf', untiltFieldNorm_cast hξ]
  · have hf' : ι f ∉ P'.R := fun h' => hf (by rw [hR]; exact h')
    rw [dif_neg hf, dif_neg hf']

theorem isCenter_of_isRestriction {ι : K →ₐ[Λ] K'} {P' : UntiltPoint Vp Λ K' t} {P : UntiltPoint Vp Λ K t} (h : UntiltPointRestriction.IsRestriction ι P' P)
    {R' : Subalgebra Λ K'} {R₀ : Subalgebra Λ K} (hc : IsCenter P' R') (h1 : ∀ x ∈ R₀, ι x ∈ R')
    (h2 : ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R') : IsCenter P R₀ := by
  have hR := h.2.1
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hR]; exact hc.1 (h1 f hf)
  · rw [seminorm_eq_of_isRestriction h]
    refine ⟨(hc.2 _ (h1 f hf)).1, fun hlt hu => ?_, fun hnu => ?_⟩
    · refine (hc.2 _ (h1 f hf)).2.1 hlt ⟨h1 f hf, ?_, ?_⟩
      · exact (map_ne_zero ι).2 hu.2.1
      · rw [← map_inv₀]; exact h1 _ hu.2.2
    · exact (hc.2 _ (h1 f hf)).2.2 (h2 f ⟨hf, hnu⟩).2
end

theorem le_of_mem_spec {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A R : Subalgebra k K}
    (h : R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

end monomialNormEqLiftValue

theorem monomialNormEqLiftValue : MonomialNormEqLiftValue.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy aa haa b hmp P hP P' D jl hPr hD hj
  classical
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  letI := D.instCommRingChartRing
  obtain ⟨w', hw'⟩ := OrderReductionOnBalls.PointShadow.exists_localSeminorm_eq P'
  have cy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp P'.ξ P'.dist
  obtain ⟨hR, -, -, -, hη⟩ := hj
  have hle1 : ∀ f ∈ D.R, w'.v f ≤ 1 := by
    intro f hf
    rw [hw'.2]; unfold UntiltPoint.seminorm; rw [dif_pos (hR ⟨f, hf⟩)]
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨f, hf⟩)
    rw [hη ⟨f, hf⟩ s hs]
    exact_mod_cast (cy.2.2.2.2.2.2 _).2 ⟨_, rfl⟩
  obtain ⟨R', hR'sp, hc'⟩ := ValuativePointProperties.exists_mem_spec_isCentredAt (w := w') (A := D.R)
    (fun x hx => by rw [hw'.1]; exact hR ⟨x, hx⟩) hle1
  have hc'u : IsCenter P' R' := (OrderReductionOnBalls.PointShadow.isCenteredAt_iff_isCenter hw' R').1 hc'
  have hR'X : R' ∈ yy.tiltData.T.F.X := (yy.tiltData.T.chR D hD).2.1 hR'sp
  obtain ⟨R₀, hR₀, hι1, hι2⟩ := yy.tiltData.clauses.2.2.2.1 R' hR'X
  have hR₀V : R₀ ∈ V := yy.FV_X ▸ hR₀
  have hcP0 : IsCenter P R₀ := monomialNormEqLiftValue.isCenter_of_isRestriction hPr hc'u hι1 hι2
  obtain ⟨⟨W, hWm, hVW⟩, -⟩ := hstd.2.2.2.2.2.2.2.1
  have huniq : ∀ R ∈ V, IsCenter P R → R = R₀ := fun R hRV hc =>
    MoveInvariantSeminorm.center_unique hCy (fun R1 h1 R2 h2 O' hO d1 d2 =>
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.modelsSeparated Λ KV j F W hWm R1 (hVW.1 h1) R2 (hVW.1 h2) O' hO d1 d2) P hRV hR₀V hc hcP0
  obtain ⟨m', hmM, hm⟩ := haa.2.2 R₀ hR₀V
  obtain ⟨uu, hu, hum⟩ := hmp R' hR'X R₀ hR₀ hι1 hι2 m' hm
  have hS : ({m'} : Set KV) ⊆ R₀ := Set.singleton_subset_iff.2 hmM.1
  have hmaa : m' ∈ aa R₀ := by rw [hm]; exact Submodule.subset_span rfl
  have e1 : untiltIdealNorm V aa P = P.seminorm m' := le_antisymm
    (MoveInvariantSeminorm.untiltIdealNorm_le_of_valuation_le_generators hCy P hR₀V hcP0 huniq hS hm _ (valuation_nonneg P m') (fun s hs => by rw [hs]))
    (MoveInvariantSeminorm.valuation_le_untiltIdealNorm_of_mem hCy P hR₀V hcP0 huniq hS hm hmaa)
  rw [e1, monomialNormEqLiftValue.seminorm_eq_of_isRestriction hPr m', hum]
  obtain ⟨-, ⟨e, -, hxX⟩, -⟩ := yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD
  have hDR' := monomialNormEqLiftValue.le_of_mem_spec hR'sp
  have hgR' : (∏ i, yy.tiltData.coord i ^ b i) ∈ R' :=
    monomialNormEqLiftValue.prod_pow_mem (fun a => hDR' (show ((yy.tiltData.XA a : yy.tiltData.AA) : yy.tiltData.Kh) ∈ D.R from (hxX a).1 ▸ (D.XR (e a)).2)) b
  rw [valuation_mul hCy P' (hc'u.1 hu.1) (hc'u.1 hgR')]
  have ha := (hc'u.2 uu hu.1).1
  have hb := (hc'u.2 uu⁻¹ hu.2.2).1
  have hab : P'.seminorm uu * P'.seminorm uu⁻¹ = 1 := by
    rw [← valuation_mul hCy P' (hc'u.1 hu.1) (hc'u.1 hu.2.2), mul_inv_cancel₀ hu.2.1, valuation_one hCy]
  have h1 : P'.seminorm uu = 1 := by nlinarith [valuation_nonneg P' uu, valuation_nonneg P' uu⁻¹]
  rw [h1, one_mul]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
