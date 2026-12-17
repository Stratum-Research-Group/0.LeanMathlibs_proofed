import Foliation.CodimOne.CurvesInputs.LiftedResidueAlgebra
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

def _root_.Foliation.CodimOne.CurvesInputs.IsLiftOfResidueMap (S : StrictHenselianSetting k Ω E) (D : Derivation k E E) (f : Ω → Ω) : Prop :=
  ∀ h ∈ S.liftFieldAlgClosure, D h ∈ S.liftFieldAlgClosure ∧ S.residueEval (D h) = f (S.residueEval h)

theorem _root_.Foliation.CodimOne.CurvesInputs.derivationToFun_mem_intermediateField {L : IntermediateField k Ω} (θ : Derivation k L L) (a : Ω) : derivationToFun θ a ∈ L := by
  unfold derivationToFun
  split_ifs with h
  · exact (θ ⟨a, h⟩).2
  · exact L.zero_mem

theorem _root_.Foliation.CodimOne.CurvesInputs.derivationToFun_apply_of_mem {L : IntermediateField k Ω} (θ : Derivation k L L) {a : Ω} (ha : a ∈ L) :
    derivationToFun θ a = ((θ ⟨a, ha⟩ : L) : Ω) := by
  unfold derivationToFun; rw [dif_pos ha]

section Lift

variable (hS : S.IsStandardRings) (hL7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (h1 : CoefficientFieldLifts S)
include hS hL7 hc h1

theorem _root_.Foliation.CodimOne.CurvesInputs.derivationToFun_mem_Ka_of_isStdRg (θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)) (a : Ω) :
    derivationToFun θ a ∈ algClosureInCompletion S.residueField := by
  have h := CodimOne.CurvesInputs.derivationToFun_mem_intermediateField θ a
  have e := CodimOne.CurvesInputs.top_field_of_tower_eq_Ka_of_isStdRg hS
  exact (SetLike.ext_iff.1 e _).1 h

theorem _root_.Foliation.CodimOne.CurvesInputs.apply_up_eq_up_derivationToFun_of_isLiftOfResidueMap {D : Derivation k E E} {θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)}
    (hD : CodimOne.CurvesInputs.IsLiftOfResidueMap S D (derivationToFun θ)) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : D (S.residueEvalInv a) = S.residueEvalInv (derivationToFun θ a) := by
  have hu := CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ha
  refine CodimOne.CurvesInputs.eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (hD _ hu).1 (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.derivationToFun_mem_Ka_of_isStdRg hS hL7 hc h1 θ a)) ?_
  rw [(hD _ hu).2, CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 ha, CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.derivationToFun_mem_Ka_of_isStdRg hS hL7 hc h1 θ a)]

theorem _root_.Foliation.CodimOne.CurvesInputs.apply_mem_chartRing_of_isLiftOfResidueMap {D : Derivation k E E} {θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)}
    (hD : CodimOne.CurvesInputs.IsLiftOfResidueMap S D (derivationToFun θ)) (hθ : θ ∈ c.logDerivations) {h : E} (hh : h ∈ S.chartRing c) : D h ∈ S.chartRing c := by
  obtain ⟨hF, hR⟩ := hh
  have hL : S.residueEval h ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := (SetLike.ext_iff.1 (CodimOne.CurvesInputs.top_field_of_tower_eq_Ka_of_isStdRg hS) _).2 (CodimOne.CurvesInputs.chartRing_top_subset_Ka_norm_le_one_of_isStdRg hS hL7 hc hR).1
  refine ⟨(hD h hF).1, ?_⟩
  rw [(hD h hF).2, CodimOne.CurvesInputs.derivationToFun_apply_of_mem θ hL]
  exact hθ.1 ⟨S.residueEval h, hL⟩ hR

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_apply_chartMonomialCoord_eq_chartMonomialCoord_mul_of_isLiftOfResidueMap {D : Derivation k E E} {θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)}
    (hD : CodimOne.CurvesInputs.IsLiftOfResidueMap S D (derivationToFun θ)) (hθ : θ ∈ c.logDerivations) (M : Fin S.dim → ℝ) (i : Fin S.frame.valueRank) :
    ∃ g ∈ S.chartScaledHenselization c M, D (S.chartMonomialCoord c i) = S.chartMonomialCoord c i * g := by
  have hx0 : c.monomial i ∈ c.stageRing 0 := Local.Derivations.subset_henselizationIn _ (Or.inr ⟨i, rfl⟩)
  have hxJ := CodimOne.CurvesInputs.mem_chartRing_top_of_mem_of_le_of_isStdRg hS hL7 hc (Nat.zero_le _) hx0
  have hxK := (CodimOne.CurvesInputs.chartRing_top_subset_Ka_norm_le_one_of_isStdRg hS hL7 hc hxJ).1
  have hL : c.monomial i ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := (SetLike.ext_iff.1 (CodimOne.CurvesInputs.top_field_of_tower_eq_Ka_of_isStdRg hS) _).2 hxK
  obtain ⟨g, hg, hgx⟩ := hθ.2 i ⟨c.monomial i, hL⟩ rfl
  have hgK := (CodimOne.CurvesInputs.chartRing_top_subset_Ka_norm_le_one_of_isStdRg hS hL7 hc hg).1
  refine ⟨S.residueEvalInv g, CodimOne.CurvesInputs.up_mem_R_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hL7 hc h1 le_rfl hg M, ?_⟩
  show D (S.residueEvalInv (c.monomial i)) = S.residueEvalInv (c.monomial i) * S.residueEvalInv g
  rw [CodimOne.CurvesInputs.apply_up_eq_up_derivationToFun_of_isLiftOfResidueMap hS hL7 hc h1 hD hxK, CodimOne.CurvesInputs.derivationToFun_apply_of_mem θ hL, hgx, CodimOne.CurvesInputs.up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS hxK hgK]

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_logDerivations_R_of_isLiftOfResidueMap {D : Derivation k E E} {θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)}
    (hD : CodimOne.CurvesInputs.IsLiftOfResidueMap S D (derivationToFun θ)) (hθ : θ ∈ c.logDerivations) (M : Fin S.dim → ℝ) (hDω : ∀ i, D (S.scaledParam M i) = 0)
    (hDR : ∀ h ∈ S.chartScaledHenselization c M, D h ∈ S.chartScaledHenselization c M) : D ∈ S.chartLogDerivations c M := by
  refine ⟨hDR, ?_⟩
  rintro x (⟨i, rfl⟩ | ⟨i, -, rfl⟩)
  · exact CodimOne.CurvesInputs.exists_apply_chartMonomialCoord_eq_chartMonomialCoord_mul_of_isLiftOfResidueMap hS hL7 hc h1 hD hθ M i
  · exact ⟨0, (S.chartScaledHenselization c M).zero_mem, by rw [hDω, mul_zero]⟩

end Lift

section DOm

variable (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S)
include hS h1

theorem _root_.Foliation.CodimOne.CurvesInputs.apply_eq_zero_of_mem_liftFieldAlgClosure_of_actsViaResidueEval_zero {D : Derivation k E E} (hD : S.ActsViaResidueEval D 0) {h : E} (hh : h ∈ S.liftFieldAlgClosure) : D h = 0 := by
  refine CodimOne.CurvesInputs.eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (hD h hh).1 (CodimOne.CurvesInputs.zero_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1) ?_
  rw [(hD h hh).2, CodimOne.CurvesInputs.ev_zero_of_isStdRg hS]
  unfold derivationToFun; split_ifs <;> simp

end DOm

theorem _root_.Foliation.CodimOne.CurvesInputs.scaledParamDerivation_actsViaResidueEval_zero_and_apply_omega_of_dualDerivationsExist (hder : DualDerivationsExist S) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.ActsViaResidueEval (S.scaledParamDerivation M i) 0 ∧ ∀ j, S.scaledParamDerivation M i (S.scaledParam M j) = if i = j then 1 else 0 := by
  have hex := (hder.2.1 M hM).2.1 i
  rw [StrictHenselianSetting.scaledParamDerivation, dif_pos hex]
  exact hex.choose_spec

theorem _root_.Foliation.CodimOne.CurvesInputs.coordDerivationScaled_actsViaResidueEval_coordDerivation_and_apply_omega_eq_zero_of_dualDerivationsExist (hder : DualDerivationsExist S) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p : S.CoordIndex) :
    S.ActsViaResidueEval (S.coordDerivationScaled M p) (S.coordDerivation p) ∧ ∀ j, S.coordDerivationScaled M p (S.scaledParam M j) = 0 := by
  have hex := (hder.2.1 M hM).1 p
  rw [StrictHenselianSetting.coordDerivationScaled, dif_pos hex]
  exact hex.choose_spec

end Foliation.Curves.LocalToGlobal
