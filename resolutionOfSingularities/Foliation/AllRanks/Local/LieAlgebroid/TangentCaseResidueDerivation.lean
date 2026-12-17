import Foliation.CodimOne.CurvesInputs.EvaluationOfLogDerivation
import Foliation.AllRanks.Local.TerminalCase.HashMainPartTau
import Foliation.AllRanks.Local.RuleLists.FrameDerivationStability
import Foliation.AllRanks.Local.RuleLists.DerivationStableFields
import Foliation.AllRanks.Local.RuleLists.ListExistence
import Foliation.Curves.Local.BoundedCase.InputStatementProofs
import Foliation.AllRanks.Local.LieAlgebroid.DenseBlockSetting

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.BoundedCase Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists Foliation.Statement CoordinateDerivation

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem isCoordDerivation_coordDerivation_of_toIsStandardRings (hS : S.IsStandardRings) : ∀ p, S.IsCoordDerivation p (S.coordDerivation p) := fun p => CodimOne.CurvesInputs.coordDerivation_isCoordDerivation hS p

theorem ev_apply_eq_zero_of_ev_eq_zero_of_derivParamResidue_zero (hS : S.IsStandardRings) {X : Derivation k E E} (hX : IsLogDerivation S X)
    (hT : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0) :
    ∀ h ∈ S.kummerNormalization, S.residueEval h = 0 → S.residueEval (X h) = 0 :=
  (FrameDerivation.isTangentDerivation_iff_derivParamResidue_eq_zero hS X hX).2 hT

theorem ev_apply_eq_residueDerivation_ev_of_derivParamResidue_zero (hS : S.IsStandardRings) {X : Derivation k E E} (hX : IsLogDerivation S X)
    (hT : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0) :
    ∀ h ∈ S.kummerNormalization, S.residueEval (X h) = derivationToFun (Statement.residueDerivation S X) (S.residueEval h) :=
  CodimOne.CurvesInputs.ev_apply_eq_derivationToFun_residueDerivation hS hX.1 (isCoordDerivation_coordDerivation_of_toIsStandardRings hS) (ev_apply_eq_zero_of_ev_eq_zero_of_derivParamResidue_zero hS hX hT)

theorem frameVector_mem_boundedFrameVectors_of_residueDerivation_extends (hS : S.IsStandardRings) {X : Derivation k E E} (hX : IsLogDerivation S X)
    (hT : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0) (θ : Derivation k Ω Ω) (hθ : θ ∈ boundedDerivations k Ω)
    (hθD : ∀ a ∈ algClosureInCompletion S.residueField, θ a = derivationToFun (Statement.residueDerivation S X) a) : frameVector S X ∈ boundedFrameVectors S := by
  refine ⟨fun l hl => ?_, θ, hθ, fun q => ?_⟩
  · show (if (l : ℕ) < S.numRoots then Statement.derivParamLogResidue S X l else Statement.derivParamResidue S X l) = 0
    rw [if_neg (by omega)]; exact hT l hl
  · show θ (S.residueCoord q) = S.residueEval (Statement.derivCoordCoeff S X q) * frameSelfFactor S q
    rw [hθD _ (CodimOne.CurvesInputs.residueCoord_mem_Ka hS q), CodimOne.CurvesInputs.derivationToFun_residueDerivation_residueCoord hS hX.1 (isCoordDerivation_coordDerivation_of_toIsStandardRings hS) q]; rfl

theorem mem_Ka_of_mem_intermediateField (K : IntermediateField k Ω) {a : Ω} (ha : a ∈ K) : a ∈ algClosureInCompletion K := by
  show a ∈ (algebraicClosure K Ω).restrictScalars k
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
  exact isAlgebraic_algebraMap (⟨a, ha⟩ : K)

theorem restrictsToNonzeroDerivation_residueDerivation_and_not_isBoundedDerivation_of_tangent (hS : S.IsStandardRings) {X : Derivation k E E} (hX : IsLogDerivation S X)
    (hT : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0) (hxi : frameVector S X ∉ boundedFrameVectors S) :
    RestrictsToNonzeroDerivation S.residueField (Statement.residueDerivation S X) ∧ ¬ Curves.Local.BoundedCase.IsBoundedDerivation (Statement.residueDerivation S X) := by
  have : CharZero k := hS.charZero
  set D := Statement.residueDerivation S X with hDdef
  have hDK : ∀ a : algClosureInCompletion S.residueField, (a : Ω) ∈ S.residueField → ((D a : algClosureInCompletion S.residueField) : Ω) ∈ S.residueField := by
    intro a ha
    obtain ⟨h, hh, hres⟩ := hS.residueMap_surj _ ha
    have hh' : h ∈ S.kummerNormalization := CodimOne.CurvesInputs.O_le_Osharp hS hh
    have hev : S.residueEval h = a := by rw [hS.residueEval_eq_residueMap h hh, hres]
    have e := ev_apply_eq_residueDerivation_ev_of_derivParamResidue_zero hS hX hT h hh'
    rw [hev, derivationToFun_eq_apply _ a.2] at e
    rw [← e]
    exact hS.residueEval_mem_residueField _ (hX.1 _ hh')
  have hne : ∃ a : algClosureInCompletion S.residueField, (a : Ω) ∈ S.residueField ∧ D a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hxi
    refine frameVector_mem_boundedFrameVectors_of_residueDerivation_extends hS hX hT 0 (Submodule.zero_mem _) fun a ha => ?_
    have hz : ∀ c ∈ S.residueField, derivationToFun D c = 0 := fun c hc => by
      rw [derivationToFun_eq_apply _ (mem_Ka_of_mem_intermediateField S.residueField hc)]
      rw [hall ⟨c, mem_Ka_of_mem_intermediateField S.residueField hc⟩ hc]; rfl
    have hint : IsIntegral S.residueField a := by
      have h2 : a ∈ (algebraicClosure S.residueField Ω).restrictScalars k := ha
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at h2
      exact h2.isIntegral
    have := FrameDerivation.leibnizMap_eq_zero_of_isIntegral (algClosureInCompletion S.residueField) S.residueField (fun c hc => mem_Ka_of_mem_intermediateField S.residueField hc) (derivationToFun D)
      (fun a ha b hb => derivationToFun_add_of_mem D ha hb) (fun a ha b hb => CoordinateDerivation.derivationToFun_mul_of_mem D ha hb)
      hz ha hint
    rw [this]; rfl
  have hstd : RestrictsToNonzeroDerivation S.residueField D := ⟨hDK, hne⟩
  refine ⟨hstd, fun hB => hxi ?_⟩
  obtain ⟨hdd, hagree, -⟩ := continuousExtensionOfBounded S.residueField S.frame hS.frame_standard D hstd hB
  refine frameVector_mem_boundedFrameVectors_of_residueDerivation_extends hS hX hT _ hdd fun a ha => ?_
  rw [derivationToFun_eq_apply _ ha]
  exact hagree ⟨a, ha⟩

theorem residueDerivation_withDenseBlock (hS : S.IsStandardRings) {n : ℕ} {z : Fin n → Ω} (hS' : (withDenseBlock S z).IsStandardRings)
    {X : Derivation k E E} (hX : IsLogDerivation S X) (hT : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0) :
    Statement.residueDerivation (withDenseBlock S z) X = Statement.residueDerivation S X := by
  set S' := withDenseBlock S z with hS'def
  have hX' : IsLogDerivation S' X := hX
  have hT' : ∀ l : Fin S'.dim, S'.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S' X l = 0 := hT
  have hL1' : CoefficientFieldLifts S' := RuleLists.coefficientFieldLifts_of_toIsStandardRings hS'
  have hDer' : DualDerivationsExist S' := CodimOne.CurvesInputs.dualDerivationsExist_of_coefficientFieldLifts S' hS' hL1'
  refine TerminalCase.residueDerivation_eq_of_coord hS' hL1' hDer' (Statement.residueDerivation S X) (fun p => ?_)
    (fun p => hS'.kummerNormalization_le (CodimOne.CurvesInputs.derivCoordCoeff_mem_Osharp hS' hX'.1 p))
  have e1 := CodimOne.CurvesInputs.derivationToFun_residueDerivation_residueCoord hS' hX'.1 (isCoordDerivation_coordDerivation_of_toIsStandardRings hS') p
  have hB : S'.residueCoordLift p ∈ S.kummerNormalization := CodimOne.CurvesInputs.O_le_Osharp hS' (CodimOne.CurvesInputs.residueCoordLift_mem_O_and_inv_mem_O hS' p).1
  have e2 : derivationToFun (Statement.residueDerivation S X) (S'.residueCoord p) = derivationToFun (Statement.residueDerivation S' X) (S'.residueCoord p) := by
    rw [← CodimOne.CurvesInputs.ev_residueCoordLift_eq_residueCoord hS' p]
    have a1 := ev_apply_eq_residueDerivation_ev_of_derivParamResidue_zero hS hX hT _ hB
    have a2 := ev_apply_eq_residueDerivation_ev_of_derivParamResidue_zero hS' hX' hT' _ hB
    have ev_eq : S'.residueEval (S'.residueCoordLift p) = S.residueEval (S'.residueCoordLift p) := rfl
    rw [ev_eq, ← a1]
    rw [← ev_eq, ← a2]
    rfl
  exact e2.trans e1

end Foliation.AllRanks.Local.LieAlgebroid
