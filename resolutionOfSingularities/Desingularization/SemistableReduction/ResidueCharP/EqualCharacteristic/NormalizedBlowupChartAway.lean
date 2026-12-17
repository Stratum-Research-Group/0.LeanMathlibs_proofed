import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupChart
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizedBlowupOfPrincipal
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IteratedNormalizedBlowup
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupCompEq
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem away_normalizedBlowupChart_div_le (hB : SpecLocalizationProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) {A : Subalgebra vk.integer K} (hA : IsAffineChart A) {S : Set K} (hSf : S.Finite)
    {s s' : K} (_hs : s ∈ S) (hs' : s' ∈ S) (h0 : s ≠ 0) (h0' : s' ≠ 0) :
    away (normalizedBlowupChart A S s') (s / s') ≤ away (normalizedBlowupChart A S s) (s' / s) := by
  set E := away (normalizedBlowupChart A S s) (s' / s)
  have hBE : normalizedBlowupChart A S s ≤ E := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hinv : (s' / s)⁻¹ ∈ E := Algebra.subset_adjoin (Or.inr rfl)
  have hE : IsAffineChart E := (hB.away_chart (hN.blc_chart hA hSf).1 (div_mem_normalizedBlowupChart A s hs') (div_ne_zero h0' h0)).1
  have hC : Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / s') '' S) ≤ E := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hBE (le_normalizedBlowupChart A S s hx)
    · have : f / s' = (f / s) * (s' / s)⁻¹ := by field_simp
      show f / s' ∈ E
      rw [this]
      exact E.mul_mem (hBE (div_mem_normalizedBlowupChart A s hf)) hinv
  refine Algebra.adjoin_le ?_
  rintro x (hx | hx)
  · refine hE.2.2 x ((hB.normal_val).2 fun O hO hEO => ?_)
    exact (hB.normal_val).1 (mem_normalization_iff.1 hx) O hO (hC.trans hEO)
  · rw [Set.mem_singleton_iff.1 hx, inv_div]
    exact hBE (div_mem_normalizedBlowupChart A s hs')

theorem away_normalizedBlowupChart_div_eq (hB : SpecLocalizationProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) {A : Subalgebra vk.integer K} (hA : IsAffineChart A) {S : Set K} (hSf : S.Finite)
    {s s' : K} (hs : s ∈ S) (hs' : s' ∈ S) (h0 : s ≠ 0) (h0' : s' ≠ 0) :
    away (normalizedBlowupChart A S s') (s / s') = away (normalizedBlowupChart A S s) (s' / s) :=
  le_antisymm (away_normalizedBlowupChart_div_le hB hN hA hSf hs hs' h0 h0') (away_normalizedBlowupChart_div_le hB hN hA hSf hs' hs h0' h0)

theorem exists_div_pow_mul_mem_span (hB : SpecLocalizationProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) {A : Subalgebra vk.integer K} (hA : IsAffineChart A) {S : Set K} (hSf : S.Finite)
    (_hSA : S ⊆ A) {s s' : K} (hs : s ∈ S) (hs' : s' ∈ S) (h0 : s ≠ 0) (h0' : s' ≠ 0) {J' : IdealSheaf vk K}
    {T T' : Set K} (hT : ∀ R ∈ spec (normalizedBlowupChart A S s), J' R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T)
    (hT' : ∀ R ∈ spec (normalizedBlowupChart A S s'), J' R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T') {t : K} (ht : t ∈ T) :
    ∃ n, ∀ m ≥ n, (s / s') ^ m * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (normalizedBlowupChart A S s') T' := by
  have hf : s / s' ∈ normalizedBlowupChart A S s' := div_mem_normalizedBlowupChart A s' hs
  have hf0 : s / s' ≠ 0 := div_ne_zero h0 h0'
  have hD := (hB.away_chart (hN.blc_chart hA hSf).1 hf hf0).2
  have hE := (hB.away_chart (hN.blc_chart (s := s) hA hSf).1 (div_mem_normalizedBlowupChart A s hs') (div_ne_zero h0' h0)).2
  have heq := away_normalizedBlowupChart_div_eq hB hN hA hSf hs hs' h0 h0'
  have htD : t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (away (normalizedBlowupChart A S s') (s / s')) T' := by
    refine (hB.span_local).2 fun R hR => ?_
    have h1 : R ∈ spec (normalizedBlowupChart A S s') := by rw [hD] at hR; exact hR.1
    have h2 : R ∈ spec (normalizedBlowupChart A S s) := by rw [heq, hE] at hR; exact hR.1
    rw [← hT' R h1, hT R h2]
    exact subset_span ht
  obtain ⟨n, hn⟩ := (hB.span_away hf hf0).1 htD
  refine ⟨n, fun m hm => ?_⟩
  have := mul_mem_of_mem_subalgebra (N := Submodule.span (normalizedBlowupChart A S s') T') (pow_mem hf (m - n)) hn
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm] at this

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IteratedNormalizedBlowup
