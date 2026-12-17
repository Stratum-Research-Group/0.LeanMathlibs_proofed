import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.BlowupOfVariety
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealModification
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealPrincipal
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizedBlowupIdealOperations
noncomputable section

namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal

open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra

universe u

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_mem_normalizedBlowup_hasCenter (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hP : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.RealPointProperties vk K) {W : ModelSpace vk K} {J : IdealSheaf vk K}
    (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) (w : SeminormPoint vk K) {R0 : Subalgebra vk.integer K} (hR0 : R0 ∈ W)
    (hc : w.HasCenter R0) (hwR : w.R ∈ W) (h1 : (1 : K) ∈ J w.R) : ∃ R', R' ∈ normalizedBlowup W J ∧ w.HasCenter R' := by
  obtain ⟨A, hA, hR0A, hAW⟩ := hV.pt hW hR0
  obtain ⟨S, hSf, hSA, ⟨f, hfS, -⟩, hJS⟩ := hJ A hA hAW
  have hAR0 : A ≤ R0 := le_of_mem_spec hB hR0A
  have hAw : A ≤ w.R := hAR0.trans hc.1
  have hAball : A ≤ closedUnitBall w := fun x hx => ⟨hAw hx, (hc.2 x (hAR0 hx)).1⟩
  have hwA : w.R ∈ spec A := hV.chart_mem hW hAW hwR hAw
  rw [hJS w.R hwA] at h1
  obtain ⟨s, hs, hmax⟩ := Set.exists_max_image S w.v hSf ⟨f, hfS⟩
  have hsR : s ∈ w.R := hAw (hSA hs)
  have hpos : 0 < w.v s := by
    by_contra hle
    have hz : ∀ t ∈ S, t ∈ nonunitsIn w.R := fun t ht =>
      ⟨hAw (hSA ht), (w.supp t (hAw (hSA ht))).1
        (le_antisymm ((hmax t ht).trans (not_lt.1 hle)) (w.nonneg t))⟩
    have hL := hP.loc w
    have h1n : (1 : K) ∈ nonunitsIn w.R := by
      rw [← hB.nonU_add hL]
      exact span_mono hz h1
    exact one_not_mem_nonunitsIn h1n
  have hsU : IsUnitIn w.R s := by
    by_contra hu
    exact hpos.ne' ((w.supp s hsR).2 hu)
  have s0 : s ≠ 0 := hsU.2.1
  have hn : IsNormal w.R := normal_of_isSeparatedVariety hB hV hW hwR
  have hle := normalizedBlowupChart_le_closedUnitBall hB w hn hAball hSA hmax hsU hpos
  obtain ⟨R', hR'B, hcR'⟩ := hP.cen_ex (A := normalizedBlowupChart A S s) (hle.trans (closedUnitBall_le_support w)) fun x hx => (hle hx).2
  exact ⟨R', ((hN.charts hW hAW ⟨hSA, hJS⟩).2 ⟨s, hs, s0, hR'B⟩).1, hcR'⟩

theorem normalizedBlowupIsVariety_of_realPointProperties (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hP : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.RealPointProperties vk K) : Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup.NormalizedBlowupIsVariety vk K := by
  intro j F W J hW hG hJ hGJ
  have vN := hN.var hW hJ
  refine ⟨vN.1, vN.2.2.2 F.G hG hGJ, vN.2.2.1, fun R hR h1 => ?_, fun w hc hw => ?_⟩
  · rw [hN.of_princ hW hJ hR]
    have hat := hI.at_pt (isOpenSubspace_self_of_isSeparatedVariety hV hW) hJ hR
    refine ⟨1, Set.Subset.antisymm ?_ ?_⟩
    · rw [span_one]
      exact hat.1
    · rw [← hat.2.1]
      exact fun x hx => span_mono (Set.singleton_subset_iff.2 h1) hx
  · obtain ⟨R0, hR0, hcR0⟩ := hc
    obtain ⟨R1, hR1, e, h1⟩ := hw
    subst e
    obtain ⟨R', hR', hc'⟩ := exists_mem_normalizedBlowup_hasCenter hB hV hN hP hW hJ w hR0 hcR0 hR1 h1
    exact ⟨R', ⟨hR', hc'⟩, fun R'' hR'' => hP.cen_uniq vN.1 hR''.1 hR' hR''.2 hc'⟩

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal
