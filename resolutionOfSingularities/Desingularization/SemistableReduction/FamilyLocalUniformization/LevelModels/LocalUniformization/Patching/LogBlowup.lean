import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.Patching.SubstitutionCoeffSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

section
variable (L : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas vk)
include L

theorem pullback_subset_and_span_of_dominates {j} {F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary vk K j} {s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf F.X J)
    {R S : Subalgebra vk.integer K} (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X s) (lS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra S) (hSR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates S R) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X J R ⊆ R ∧ (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X J R, f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X J S) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X J S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X J R) := by
  have hX := F.var
  have ptR := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isPoint_of_mem_normalizedBlowup L hX hs.1 hR
  have lR := (L.base.pt ptR).1
  obtain ⟨R0, hR0, -, -, -, -, -, -, dRR0⟩ := hR
  have e1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (J R0) := L.idls.pull_at hX hR0 lR dRR0
  have e2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X J S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (J R0) := L.idls.pull_at hX hR0 lS (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.dominates_trans hSR dRR0)
  have h0 : J R0 ⊆ R0 := (L.idls.at_pt (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.isOpenSubspace_self L F) hJ hR0).1
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_of_mem_span_of_subset (fun x hx => dRR0.1 (h0 hx)) f hf
  · intro f hf; rw [e1] at hf; rw [e2]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.span_subset_of_le hSR.1 _ hf
  · rw [e2]; exact fun x hx => Submodule.span_mono (fun y hy => e1 ▸ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.subset_span R _ hy) hx

theorem hasLogCoordinates_and_pointwiseEquivalent_of_isPointOfLogBlowup (FC : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FamilyLemmas vk) (T : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.TaylorMapComputesNorms vk) (D : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogOrderNumericalProperties vk) (hCn : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.CenterProperties vk) {j} {F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary vk K j} {s s' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K}
    {w : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {R S : Subalgebra vk.integer K} (hPi : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.BoundaryIdealIsPrincipal F) (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    (hw : w ∈ F.tube F.X) (cR : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel F s w R) (cS : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCenterOnModel F s' w S) (hg : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) R)
    (hLogBlowupPoint : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsPointOfLogBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) R S) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) S ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.PointwiseEquivalent F s s' w ∧ ∀ J, F.IsAdmissibleIdeal F.X J → (∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.maxTaylorCoeffNorm F s' J n w = Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.maxTaylorCoeffNorm F s J n w) ∧
      ∀ r, 0 ≤ r → r ≤ 1 → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.supNormOnBall F s' J r w = Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.supNormOnBall F s J r w := by
  have hB := L.base
  obtain ⟨C⟩ := hg
  have ptR := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isPoint_of_mem_normalizedBlowup L F.var hs.1 cR.1
  have ptS := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isPoint_of_mem_normalizedBlowup L F.var hs'.1 cS.1
  have lS := (hB.pt ptS).1
  obtain ⟨dSR, E, hEf, hEm, hSE⟩ := hLogBlowupPoint
  obtain ⟨hπR, hπRS, hπSR⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.pullback_boundaryIdeal_subset_and_span_of_dominates L hs cR.1 lS dSR
  have hCut : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.SaturationAdjoinIsPolytopeMonoid vk := L.cut
  obtain ⟨D0, hDf, hD00, hD⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.exists_adjoin_ratios_eq_adjoin_monomialTerm C.e (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) R)
    (fun m hm => let ⟨q, _, h0, h⟩ := L.monoForm K _ R ptR C m hm; ⟨q, h0, h⟩) hEf hEm
  rw [hD] at hSE
  obtain ⟨-, C', φ, -, -, hT⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.exists_logCoordinates_of_mem_spec_adjoin_monomialTerm hB hCut L.goodChart L.chartGood L.chartSat ptR dSR hπR hπRS hπSR C D0 hDf hD00 hSE
  obtain ⟨τR, hcR, hTR, hRR⟩ := (L.taylorPt K _ R ptR C).1 1
  obtain ⟨τS, hcS, hTS, hSS⟩ := (L.taylorPt K _ S ptS C').1 1
  have hτS : ∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (S : Set K) (τS f) := hSS (one_mem _)
  obtain ⟨cc, hcc, hRS⟩ := hT τR τS ⟨hcR, hTR.1, hTR.2.1, hTR.2.2⟩ ⟨hcS, hTS.1, hTS.2.1, hTS.2.2⟩
  obtain ⟨-, -, hinv⟩ := L.reparam K S w cS.2 cc 0 hcc.1 (fun d => by rw [map_zero]; exact zero_mem _)
  obtain ⟨cc', hcc', hcc'e⟩ := hinv hcc
  have hSR' : ∀ f ∈ S, τS f = subst cc' (τR f) := fun f hf => by rw [hRS f, hcc'e _ (hτS f hf)]
  have hτRS : ∀ r ∈ S, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (S : Set K) (τR r) := by
    intro r hr d
    rw [hRS r]
    have h := FC.seriesExpansion_exists.coefIn_subst (R := S) (S := {1}) hcc.1 (fun e => Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.mem_span_one.2 (hτS r hr e)) d
    exact Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.mem_span_one.1 h
  have key : ∀ J, F.IsAdmissibleIdeal F.X J → (∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.maxTaylorCoeffNorm F s' J n w = Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.maxTaylorCoeffNorm F s J n w) ∧
      ∀ r, 0 ≤ r → r ≤ 1 → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.supNormOnBall F s' J r w = Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.supNormOnBall F s J r w := by
    intro J hJ
    obtain ⟨hJR, hJRS, hJSR⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.pullback_subset_and_span_of_dominates L hs hJ.1 cR.1 lS dSR
    have hJS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X J S ⊆ S := fun x hx => Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_of_mem_span_of_subset (fun y hy => dSR.1 (hJR hy)) x (hJSR hx)
    have hJRS' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X J R ⊆ S := fun x hx => dSR.1 (hJR hx)
    have TR := T K j F s J hs hJ w hw R cR C τR hcR hTR
    have TS := T K j F s' J hs' hJ w hw S cS C' τS hcS hTS
    refine ⟨fun n => ?_, fun r hr0 hr1 => ?_⟩
    · obtain ⟨upR, f0, hf0, d0, hd0, eR⟩ := TR.1 n
      obtain ⟨upS, f1, hf1, d1, hd1, eS⟩ := TS.1 n
      apply le_antisymm
      · rw [← eS]
        have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.toFun_coeff_subst_mul_le_of_mem_span FC.seriesExpansion_exists cS.2 τS τR cc' hcc'.1 hSR' hτRS hJRS' n zero_le_one
          (show (0 : ℝ) ≤ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.maxTaylorCoeffNorm F s J n w by rw [← eR]; exact w.nonneg _)
          (fun g hg e he => by rw [mul_one]; exact upR g hg e he)
          f1 (hJSR hf1) d1 hd1
        simpa using this
      · rw [← eR]
        have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.toFun_coeff_subst_mul_le_of_mem_span FC.seriesExpansion_exists cS.2 τR τS cc hcc.1 (fun f _ => hRS f) hτS hJS n zero_le_one
          (show (0 : ℝ) ≤ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.maxTaylorCoeffNorm F s' J n w by rw [← eS]; exact w.nonneg _)
          (fun g hg e he => by rw [mul_one]; exact upS g hg e he)
          f0 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.subset_span S _ (hJRS f0 hf0)) d0 hd0
        simpa using this
    · obtain ⟨upR, f0, hf0, d0, eR⟩ := TR.2 r hr0 hr1
      obtain ⟨upS, f1, hf1, d1, eS⟩ := TS.2 r hr0 hr1
      apply le_antisymm
      · rw [← eS]
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.toFun_coeff_subst_mul_le_of_mem_span FC.seriesExpansion_exists cS.2 τS τR cc' hcc'.1 hSR' hτRS hJRS' (Finsupp.degree d1) (pow_nonneg hr0 _)
          (show (0 : ℝ) ≤ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.supNormOnBall F s J r w by rw [← eR]; exact mul_nonneg (w.nonneg _) (pow_nonneg hr0 _))
          (fun g hg e he => (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 he) (w.nonneg _)).trans
            (upR g hg e)) f1 (hJSR hf1) d1 le_rfl
      · rw [← eR]
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.toFun_coeff_subst_mul_le_of_mem_span FC.seriesExpansion_exists cS.2 τR τS cc hcc.1 (fun f _ => hRS f) hτS hJS (Finsupp.degree d0) (pow_nonneg hr0 _)
          (show (0 : ℝ) ≤ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.supNormOnBall F s' J r w by rw [← eS]; exact mul_nonneg (w.nonneg _) (pow_nonneg hr0 _))
          (fun g hg e he => (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 he) (w.nonneg _)).trans
            (upS g hg e)) f0 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.subset_span S _ (hJRS f0 hf0)) d0 le_rfl
  refine ⟨⟨C'⟩, ?_, key⟩
  have prR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X s) R := (L.normalizedBlowup_properties.var F.var hs.1).2.2.1 R cR.1
  have prS' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X s') S := (L.normalizedBlowup_properties.var F.var hs'.1).2.2.1 S cS.1
  have prS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X s) S := hCn.pr_up hs hs' cR.1 cS.1 dSR prR
  have gdS : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.HasLogCoordinatesAtCenter F s' w := ⟨S, cS, ⟨C'⟩⟩
  have gdR : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.HasLogCoordinatesAtCenter F s w := ⟨R, cR, ⟨C⟩⟩
  have p1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.ModelBoundsIdealAt F s' s w := hCn.pr_see hPi hs' hs hw gdS ⟨S, cS, prS⟩
  have p2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.ModelBoundsIdealAt F s' s' w := hCn.pr_see hPi hs' hs' hw gdS ⟨S, cS, prS'⟩
  have b2 := ((D K j F s' s' hs' hs' w hw).1.1 p2).2
  have e := (key s' hs').2 1 zero_le_one le_rfl
  have p3 : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.ModelBoundsIdealAt F s s' w := (D K j F s s' hs hs' w hw).1.2 ⟨gdR, e ▸ b2⟩
  exact ⟨p3, p1⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem logBlowupProperties (L : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas vk) (FC : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FamilyLemmas vk) (T : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.TaylorMapComputesNorms vk) (D : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogOrderNumericalProperties vk) (Cn : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.CenterProperties vk) : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupProperties vk where
  refl := fun hR => Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isPointOfLogBlowup_self L hR
  trans := fun _ hs hR hg h1 h2 => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.isPointOfLogBlowup_trans L hs hR hg h1 h2
  good := fun hPi hs hs' hw cR cS hg hLogBlowupPoint => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.hasLogCoordinates_and_pointwiseEquivalent_of_isPointOfLogBlowup L FC T D Cn hPi hs hs' hw cR cS hg hLogBlowupPoint
  mono := fun hs hs' hw cR cS hSR hT hicl => Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isPointOfLogBlowup_of_integralClosureIdeal_eq_monomials L hs hs' hw cR cS hSR hT hicl
  base := fun hs hs' hW hw cy cy' cx cx' hLogBlowupPoint hxy => Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isPointOfLogBlowup_idealMul_of_dominates L hs hs' hW hw cy cy' cx cx' hLogBlowupPoint hxy

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers
