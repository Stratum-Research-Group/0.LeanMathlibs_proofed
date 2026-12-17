import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ComapBaseDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace TorsorBlowupDescent
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem isNormalVariety_of_torsorDescentHypotheses (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ}
    {T : K'} {F' : EquivariantBoundaryVariety k K' (j + 1)} {Jp : IdealSheaf k K'} (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Jp) : IsNormalVariety V' := by
  obtain ⟨⟨J, hJ0, rfl⟩, hV', hne, -⟩ := H
  exact hV.openVar K V' _ (hN.var F.var hJ0.1).1 hV' hne

theorem isNormalVariety_normalizedBlowup_and_isModification (hN : NormalizedBlowupProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ}
    {T : K'} {F' : EquivariantBoundaryVariety k K' (j + 1)} {Jp : IdealSheaf k K'} (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Jp) :
    IsNormalVariety (normalizedBlowup F'.X Jp) ∧ IsModification (normalizedBlowup F'.X Jp) F'.X :=
  ⟨(hN.var F'.var H.2.2.2.2.2.2.2.1).1, (hN.var F'.var H.2.2.2.2.2.2.2.1).2.1⟩
end

variable (k : Type u) [CommRing k]

theorem memOfComapEqOfHomogeneousOpen_of_chartAxioms (hB : ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k) (hN : NormalizedBlowupProperties k) (hNN : NormalizedBlowupIntegrallyClosed k) (hU : ExistsHomogeneousUnitOnFiber k)
    (hW0 : TorsorWeightZeroMemRange k) : MemOfComapEqOfHomogeneousOpen k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H O' hO hOi R'' hR'' R' hR' he
  have hr : 0 < r := H.2.2.2.2.1
  obtain ⟨u, du, hu, hdu, hU'⟩ := hU K K' j F W V' Nn Dd r T F' Jp H R'' hR''
  have huR' : IsUnitIn R' u := hU' R' (hO.1 hR') he.symm
  have huR'' : IsUnitIn R'' u := hU' R'' hR'' rfl
  obtain ⟨A, hAc, hAi, hRA, hAO⟩ := hOi R' hR'
  obtain ⟨B2, hBc, hBi, hRB, hBA, hBu⟩ := exists_isHomogeneous_chart_isUnitIn hB hG hAc hAi hRA hu huR'
  have key : ∀ (l : Fin (j + 1) → ℤ) (c : K'), c ∈ F'.G.pc l → c ∈ B2 → c ∈ R'' := by
    intro l c hcl hcB
    have hw : c ^ r * u ^ (-(l (Fin.last j))) ∈ F'.G.pc (r • l + (-(l (Fin.last j))) • du) :=
      F'.G.mul _ _ _ _ (pow_mem_piece F'.G hcl r) (zpow_mem_piece F'.G hu _)
    have hlast : (r • l + (-(l (Fin.last j))) • du) (Fin.last j) = 0 := by
      show r • l (Fin.last j) + (-(l (Fin.last j))) • du (Fin.last j) = 0
      rw [hdu, nsmul_eq_mul, smul_eq_mul]; ring
    obtain ⟨g, hg⟩ := hW0 K K' j F W V' Nn Dd r T F' Jp H _ _ hw hlast
    have hgB : algebraMap K K' g ∈ B2 := hg ▸ mul_mem (pow_mem hcB r) (zpow_mem_of_inv_mem hBu.1 hBu.2.2 _)
    have hgR : g ∈ comapBase (K := K) R' := le_of_mem_spec hB hRB hgB
    rw [← he] at hgR
    have hcr : c ^ r ∈ R'' := by
      have e : c ^ r = algebraMap K K' g * u ^ (l (Fin.last j)) := by
        rw [← hg, mul_assoc, ← zpow_add₀ hBu.2.1, neg_add_cancel, zpow_zero, mul_one]
      rw [e]; exact mul_mem hgR (zpow_mem_of_inv_mem huR''.1 huR''.2.2 _)
    have hint : IsIntegral R'' c := by
      refine ⟨Polynomial.X ^ r - Polynomial.C ⟨c ^ r, hcr⟩, Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
      simp [Polynomial.eval₂_sub]
    exact hNN K' F'.X Jp R'' hR'' c hint
  have hsub : B2 ≤ R'' := by
    intro x hx
    obtain ⟨s, c, hc, rfl⟩ := hG.decomp hBi hx
    exact Subalgebra.sum_mem _ fun l _ => key l (c l) (hc l).1 (hc l).2
  exact hAO (hBA (hV.chart_mem (isNormalVariety_normalizedBlowup_and_isModification hN H).1 (hBA.trans (hAO.trans hO.1)) hR'' hsub))

theorem quotientOpenOfHomogeneousOpen_of_chartAxioms (hB : ChartAxioms k) (hG : GradingProperties k) (hU : ExistsHomogeneousUnitOnFiber k) (hQuotientOfHomogChartIsChart : QuotientOfHomogeneousChartIsChart k) : QuotientOpenOfHomogeneousOpen k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H O' hO hOi
  refine ⟨fun _ ⟨x, hx, e⟩ => ⟨x, hO.1 hx, e⟩, ?_⟩
  rintro S ⟨R', hR', rfl⟩
  obtain ⟨u, du, hu, hdu, hU'⟩ := hU K K' j F W V' Nn Dd r T F' Jp H R' (hO.1 hR')
  obtain ⟨A, hAc, hAi, hRA, hAO⟩ := hOi R' hR'
  obtain ⟨B2, hBc, hBi, hRB, hBA, hBu⟩ := exists_isHomogeneous_chart_isUnitIn hB hG hAc hAi hRA hu (hU' R' (hO.1 hR') rfl)
  have hpos : 0 < du (Fin.last j) := by rw [hdu]; exact_mod_cast H.2.2.2.2.1
  obtain ⟨hc, heq⟩ := hQuotientOfHomogChartIsChart K K' j F W V' Nn Dd r T F' Jp H B2 u du hBc hBi hBu hu hpos
  refine ⟨comapBase B2, hc, ?_, ?_⟩
  · rw [← heq]; exact ⟨R', hRB, rfl⟩
  · rw [← heq]; exact fun _ ⟨x, hx, e⟩ => ⟨x, (hBA.trans hAO) hx, e⟩

theorem torsorBlowupComapMem_of_chartAxioms (hB : ChartAxioms k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hNN : NormalizedBlowupIntegrallyClosed k) (hQ : WeightZeroIdealIsAdmissible k) (hTr : ComapBaseMemOfTorsorPoint k)
    (hJP : WeightZeroIdealPrincipalOnBlowup k) (hTO : ExistsLocalLiftOverBlowupPoint k) (hPU : IdealPrincipalOfComapMemBlowup k) : TorsorBlowupComapMem k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H R' hR'
  have hJ := H.2.2.2.2.2.2.2
  have hWv := (isNormalVariety_normalizedBlowup_and_isModification hN H).1
  have hloc : IsLocalSubalgebra R' := isLocalSubalgebra_of_mem hB hV hWv hR'
  obtain ⟨O', hO'v, hO'd⟩ := hB.val_ex hloc
  obtain ⟨R0, hR0, _, _, _, _, _, _, hdom⟩ := id hR'
  have hR0V := hTr K K' j F W V' Nn Dd r T F' Jp H R0 hR0
  have hSd : Dominates (comapBase (K := K) R') (comapBase (K := K) R0) := dominates_comapBase hdom
  obtain ⟨g, hg⟩ := hJP K K' j F W V' Nn Dd r T F' Jp H R' hR' _ hR0V hSd
  have hJbI := (hQ K K' j F W V' Nn Dd r T F' Jp H).1
  obtain ⟨P, hP, hSP⟩ := hN.up (isNormalVariety_of_torsorDescentHypotheses hV hN H) hJbI hR0V (isLocalSubalgebra_comapBase hloc)
    (isNormal_comapBase (hNN K' F'.X Jp R' hR')) hSd ⟨g, hg⟩
  have hO'P : Dominates (comapBase (K := K) O') P := dominates_trans (dominates_comapBase hO'd) hSP
  obtain ⟨Q, hQl, hQn, hO'Q, hQP, R1, hR1, hQR1⟩ :=
    hTO K K' j F W V' Nn Dd r T F' Jp H P hP O' hO'v ⟨R0, hR0, dominates_trans hO'd hdom⟩ hO'P
  obtain ⟨g', hg'⟩ := hPU K K' j F W V' Nn Dd r T F' Jp H Q hQl hQn R1 hR1 hQR1 (hQP ▸ hP)
  obtain ⟨R3, hLiftMemVar, hQR3⟩ := hN.up F'.var hJ.1 hR1 hQl hQn hQR1 ⟨g', hg'⟩
  have e : R' = R3 := hV.dom_eq hWv hR' hLiftMemVar (hB.val hO'v).1 hO'd (dominates_trans hO'Q hQR3)
  have hle : comapBase (K := K) R' ≤ P := by rw [e, ← hQP]; exact comapBase_mono hQR3.1
  rw [le_antisymm hle hSP.1]; exact hP

theorem torsorBlowupComapSurjective_of_chartAxioms (hB : ChartAxioms k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hQ : WeightZeroIdealIsAdmissible k) (hIn : TorsorBlowupComapMem k)
    (hVE : ExistsValuationOverBlowupPoint k) : TorsorBlowupComapSurjective k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H P hP
  obtain ⟨O', hv, ⟨R0, hR0, hO'R0⟩, hdP⟩ := hVE K K' j F W V' Nn Dd r T F' Jp H P hP
  obtain ⟨R', hR', hO'R'⟩ := (isNormalVariety_normalizedBlowup_and_isModification hN H).2.2 O' hv ⟨R0, hR0, hO'R0⟩
  have hin := hIn K K' j F W V' Nn Dd r T F' Jp H R' hR'
  have hJbv := (hN.var (isNormalVariety_of_torsorDescentHypotheses hV hN H) (hQ K K' j F W V' Nn Dd r T F' Jp H).1).1
  exact ⟨R', hR', hV.dom_eq hJbv hin hP (hB.val (isValuationSubalgebra_comapBase hv)).1 (dominates_comapBase hO'R') hdP⟩

end TorsorBlowupDescent
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
