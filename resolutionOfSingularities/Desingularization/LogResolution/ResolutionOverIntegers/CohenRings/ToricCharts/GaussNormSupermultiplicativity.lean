import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartMonomialProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.WeightLtSet
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

theorem toricChartGaussNormSupermultiplicative_of_hypotheses (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hC : FlatToricBoundaryHypothesesOfToricChart.{u}) : ToricChartGaussNormSupermultiplicative Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ A r Q e α _hpu T R hR W hpos hle hU hmul s s' s'' h h' h'' hE hE' hE'' hprod
    x0 hx0 hxm y0 hy0 hym
  have hR' := hR
  obtain ⟨P, hP, rfl⟩ := hR'
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ localizationAt A P := fun q hq => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P (T.emem q hq)
  by_cases hu : IsUnitIn (localizationAt A P) (unitMonomial e α)
  · have hall := MonomialIdealExpansion.isUnitIn_unitMonomial _ e hQR T.αint hu
    obtain ⟨v, -, hv0, hv⟩ := MonomialIdealExpansion.exists_valuation_of_isUnitIn _ e hQR T.αint hu 0 (fun _ _ => le_rfl) (fun _ _ _ => rfl)
      (fun q hq hn => (hn.2 (hall q hq)).elim)
    have hne : ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion (localizationAt A P) e Q s h → ∀ x ∈ s,
        (∑ q ∈ s, unitMonomial e q * h q) ≠ 0 := fun s h hE x hx h0 => by
      have h1 := hv s h hE
      rw [h0, (hv0 0 (zero_mem _)).2 rfl] at h1
      exact absurd (h1 ▸ Finset.inf_le hx) (by simp)
    have h0 : (∑ q ∈ s'', unitMonomial e q * h'' q) ≠ 0 := by
      rw [← hprod]
      exact mul_ne_zero (hne s h hE x0 hx0) (hne s' h' hE' y0 hy0)
    obtain ⟨q, hq⟩ : s''.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact h0 (by simp)
    refine ⟨q, hq, ?_⟩
    rw [hU q (hE''.1 hq) (hall q (hE''.1 hq))]
    nlinarith [hle x0 (hE.1 hx0), hle y0 (hE'.1 hy0), hpos x0 (hE.1 hx0), hpos y0 (hE'.1 hy0)]
  · have hN : unitMonomial e α ∈ nonUnitsIn (localizationAt A P) := ⟨hQR α T.αint.1, hu⟩
    obtain ⟨z, hz, hBoundaryPrime, φ, hloc, hflat, hcomp⟩ := existsFlatLocalMapToToricChart Λ p κ red ee m sb t ph hB K A Q e α T _ hR hN
    letI := algebraMonoidAlgebra T.T.toToricFPair
    have H := hC p Q T.S T.T z hBoundaryPrime
    letI : Algebra A (localizationAt A P) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)).toRingHom.toAlgebra
    haveI : IsLocalization.AtPrime (localizationAt A P) P := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hP (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)
    haveI : IsLocalRing (localizationAt A P) := IsLocalization.AtPrime.isLocalRing (localizationAt A P) P
    have hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z T.T.definingElement) q := by
      intro q
      rw [hcomp ⟨unitMonomial e q, T.emem q q.2⟩ (hQR q q.2) _ (T.echi q), MonomialIdealExpansion.monomial_localizationQuotient, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial,
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction.algebraMonoidAlgebra_single T.T.toToricFPair q]
    obtain ⟨y, hy, e1⟩ := MonomialIdealExpansion.exists_expansion_map_eq_sum _ e φ hQR hchi s h hE.1 fun q hq => (hE.2.2 q hq).1
    obtain ⟨y', hy', e2⟩ := MonomialIdealExpansion.exists_expansion_map_eq_sum _ e φ hQR hchi s' h' hE'.1 fun q hq => (hE'.2.2 q hq).1
    obtain ⟨y'', hy'', e3⟩ := MonomialIdealExpansion.exists_expansion_map_eq_sum _ e φ hQR hchi s'' h'' hE''.1 fun q hq => (hE''.2.2 q hq).1
    have hyy : y * y' = y'' := Subtype.ext (by rw [Subalgebra.coe_mul, hy, hy', hy'', hprod])
    exact GaussNorm.exists_mul_weight_le_of_mul_eq_sum (quotientMonomialIdealProperties ULiftInt.{u}) H W hpos hle
      (fun q hq => hU q hq.fst ((MonomialIdealExpansion.isUnitIn_unitMonomial_iff_mem_unitFace H _ e φ hQR hchi ⟨q, hq.fst⟩).2 hq)) hmul
      hE.1 (MonomialIdealExpansion.isAntichainModFace_of_isMonomialAntichain H _ e φ hQR hchi hE.1 hE.2.1) (MonomialIdealExpansion.coeffPushforward_notMem_monomialIdeal H _ e φ hflat hQR hchi hE)
      hE'.1 (MonomialIdealExpansion.isAntichainModFace_of_isMonomialAntichain H _ e φ hQR hchi hE'.1 hE'.2.1) (MonomialIdealExpansion.coeffPushforward_notMem_monomialIdeal H _ e φ hflat hQR hchi hE')
      hE''.1 (MonomialIdealExpansion.isAntichainModFace_of_isMonomialAntichain H _ e φ hQR hchi hE''.1 hE''.2.1) (MonomialIdealExpansion.coeffPushforward_notMem_monomialIdeal H _ e φ hflat hQR hchi hE'')
      (by rw [← e1, ← e2, ← e3, ← map_mul, hyy]) hx0 hxm hy0 hym

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
