import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.PullbackOfIdealProducts
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizedBlowupOfPrincipal
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizedBlowupChartAway
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IteratedNormalizedBlowup
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupCompEq
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_pow_mul_mem_extendFrom_idealMul (hB : SpecLocalizationProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hI : IdealSheafProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J J' : IdealSheaf vk K}
    {A : Subalgebra vk.integer K} (hA : IsAffineChart A) (hAX : spec A ⊆ X) {S : Set K} (hSf : S.Finite) (hGen : IsGeneratedOn A J S)
    (T : K → Set K) (hTs : ∀ s' ∈ S, s' ≠ 0 → T s' ⊆ normalizedBlowupChart A S s')
    (hTg : ∀ s' ∈ S, s' ≠ 0 → ∀ R ∈ spec (normalizedBlowupChart A S s'), J' R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (T s'))
    {s : K} (hs : s ∈ S) (h0 : s ≠ 0) {t : K} (ht : t ∈ T s) :
    ∃ n, ∀ d ≥ n, ∀ R ∈ spec A, s ^ d * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (normalizedBlowup X J) (idealMul (idealPow (pullback X J) d) J') R := by
  obtain ⟨n, hn⟩ := exists_forall_ge_forall_mem_of_finite (P := fun s' m => s' ≠ 0 → (s / s') ^ m * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (normalizedBlowupChart A S s') (T s')) hSf
    (fun s' hs' => by
      by_cases h0' : s' = 0
      · exact ⟨0, fun _ _ h => absurd h0' h⟩
      · obtain ⟨n, hn⟩ := exists_div_pow_mul_mem_span hB hN hA hSf hGen.1 hs hs' h0 h0' (hTg s hs h0) (hTg s' hs' h0') ht
        exact ⟨n, fun m hm _ => hn m hm⟩)
  refine ⟨n, fun d hd R hR => ⟨le_of_mem_spec hB hR (pow_mul_mem_of_forall_div_pow_mul_mem_span hB hA hSf hGen.1 hs h0 T hTs
    fun s' hs' h0' => hn d hd s' hs' h0'), fun R' hR' hRR' => ?_⟩⟩
  obtain ⟨s', hs', h0', hR's⟩ := (hN.charts hX hAX hGen).1 ⟨hR', (le_of_mem_spec hB hR).trans hRR'⟩
  rw [idealMul_idealPow_pullback_eq_span_pow_mul hB hI hX hAX hGen hs' h0' (hTg s' hs' h0') hR's d]
  have e : s ^ d * t = s' ^ d * ((s / s') ^ d * t) := by rw [div_pow]; field_simp
  rw [e]
  exact mul_mem_mul (mem_span_singleton_self _)
    (mem_span_of_le (le_of_mem_spec hB hR's) (hn d hd s' hs' h0'))

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IteratedNormalizedBlowup
