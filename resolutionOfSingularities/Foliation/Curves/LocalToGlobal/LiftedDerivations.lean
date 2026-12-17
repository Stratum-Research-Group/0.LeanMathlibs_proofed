import Foliation.Curves.LocalToGlobal.EvaluationAndLiftAlgebra

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

def IsLiftOfResidueMap (S : StrictHenselianSetting k Ω E) (D : Derivation k E E) (f : Ω → Ω) : Prop :=
  ∀ h ∈ S.liftFieldAlgClosure, D h ∈ S.liftFieldAlgClosure ∧ S.residueEval (D h) = f (S.residueEval h)

theorem derivationToFun_mem {L : IntermediateField k Ω} (θ : Derivation k L L) (a : Ω) : derivationToFun θ a ∈ L := by
  unfold derivationToFun
  split_ifs with h
  · exact (θ ⟨a, h⟩).2
  · exact L.zero_mem

theorem derivationToFun_eq_of_mem {L : IntermediateField k Ω} (θ : Derivation k L L) {a : Ω} (ha : a ∈ L) :
    derivationToFun θ a = ((θ ⟨a, ha⟩ : L) : Ω) := by
  unfold derivationToFun; rw [dif_pos ha]

section Lift

variable (hS : S.IsStandard) (hL7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (h1 : CoefficientFieldLifts S)
include hS hL7 hc h1

theorem derivationToFun_mem_Ka' (θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)) (a : Ω) :
    derivationToFun θ a ∈ algClosureInCompletion S.residueField := by
  have h := derivationToFun_mem θ a
  have e := L_J_eq_Ka hS
  exact (SetLike.ext_iff.1 e _).1 h

theorem isLiftOfResidueMap_apply_up {D : Derivation k E E} {θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)}
    (hD : IsLiftOfResidueMap S D (derivationToFun θ)) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : D (S.residueEvalInv a) = S.residueEvalInv (derivationToFun θ a) := by
  have hu := up_mem_liftFieldAlgClosure h1 ha
  refine eq_of_ev_eq_of_mem_liftFieldAlgClosure' h1 (hD _ hu).1 (up_mem_liftFieldAlgClosure h1 (derivationToFun_mem_Ka' hS hL7 hc h1 θ a)) ?_
  rw [(hD _ hu).2, ev_up h1 ha, ev_up h1 (derivationToFun_mem_Ka' hS hL7 hc h1 θ a)]

theorem isLiftOfResidueMap_mapsTo_chartRing {D : Derivation k E E} {θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)}
    (hD : IsLiftOfResidueMap S D (derivationToFun θ)) (hθ : θ ∈ c.logDerivations) {h : E} (hh : h ∈ S.chartRing c) : D h ∈ S.chartRing c := by
  obtain ⟨hF, hR⟩ := hh
  have hL : S.residueEval h ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := (SetLike.ext_iff.1 (L_J_eq_Ka hS) _).2 (mem_Ka_and_norm_le_one_of_mem_R_J hS hL7 hc hR).1
  refine ⟨(hD h hF).1, ?_⟩
  rw [(hD h hF).2, derivationToFun_eq_of_mem θ hL]
  exact hθ.1 ⟨S.residueEval h, hL⟩ hR

theorem isLiftOfResidueMap_apply_chartMonomialCoord {D : Derivation k E E} {θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)}
    (hD : IsLiftOfResidueMap S D (derivationToFun θ)) (hθ : θ ∈ c.logDerivations) (M : Fin S.dim → ℝ) (i : Fin S.frame.valueRank) :
    ∃ g ∈ S.chartScaledHenselization c M, D (S.chartMonomialCoord c i) = S.chartMonomialCoord c i * g := by
  have hx0 : c.monomial i ∈ c.stageRing 0 := Local.Derivations.subset_henselizationIn _ (Or.inr ⟨i, rfl⟩)
  have hxJ := mem_R_J_of_mem_R hS hL7 hc (Nat.zero_le _) hx0
  have hxK := (mem_Ka_and_norm_le_one_of_mem_R_J hS hL7 hc hxJ).1
  have hL : c.monomial i ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := (SetLike.ext_iff.1 (L_J_eq_Ka hS) _).2 hxK
  obtain ⟨g, hg, hgx⟩ := hθ.2 i ⟨c.monomial i, hL⟩ rfl
  have hgK := (mem_Ka_and_norm_le_one_of_mem_R_J hS hL7 hc hg).1
  refine ⟨S.residueEvalInv g, up_mem_R hS hL7 hc h1 le_rfl hg M, ?_⟩
  show D (S.residueEvalInv (c.monomial i)) = S.residueEvalInv (c.monomial i) * S.residueEvalInv g
  rw [isLiftOfResidueMap_apply_up hS hL7 hc h1 hD hxK, derivationToFun_eq_of_mem θ hL, hgx, up_mul h1 hS hxK hgK]

theorem mem_chartLogDerivations_of_isLiftOfResidueMap_of_mapsTo {D : Derivation k E E} {θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)}
    (hD : IsLiftOfResidueMap S D (derivationToFun θ)) (hθ : θ ∈ c.logDerivations) (M : Fin S.dim → ℝ) (hDω : ∀ i, D (S.scaledParam M i) = 0)
    (hDR : ∀ h ∈ S.chartScaledHenselization c M, D h ∈ S.chartScaledHenselization c M) : D ∈ S.chartLogDerivations c M := by
  refine ⟨hDR, ?_⟩
  rintro x (⟨i, rfl⟩ | ⟨i, -, rfl⟩)
  · exact isLiftOfResidueMap_apply_chartMonomialCoord hS hL7 hc h1 hD hθ M i
  · exact ⟨0, (S.chartScaledHenselization c M).zero_mem, by rw [hDω, mul_zero]⟩

end Lift

section DOm

variable (hS : S.IsStandard) (h1 : CoefficientFieldLifts S)
include hS h1

theorem apply_eq_zero_of_actsViaResidueEval_zero {D : Derivation k E E} (hD : S.ActsViaResidueEval D 0) {h : E} (hh : h ∈ S.liftFieldAlgClosure) : D h = 0 := by
  refine eq_of_ev_eq_of_mem_liftFieldAlgClosure' h1 (hD h hh).1 (zero_mem_liftFieldAlgClosure' h1) ?_
  rw [(hD h hh).2, ev_zero hS]
  unfold derivationToFun; split_ifs <;> simp

end DOm

theorem scaledParamDerivation_spec (hder : DualDerivationsExist S) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.ActsViaResidueEval (S.scaledParamDerivation M i) 0 ∧ ∀ j, S.scaledParamDerivation M i (S.scaledParam M j) = if i = j then 1 else 0 := by
  have hex := (hder.2.1 M hM).2.1 i
  rw [StrictHenselianSetting.scaledParamDerivation, dif_pos hex]
  exact hex.choose_spec

theorem coordDerivationScaled_spec (hder : DualDerivationsExist S) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p : S.CoordIndex) :
    S.ActsViaResidueEval (S.coordDerivationScaled M p) (S.coordDerivation p) ∧ ∀ j, S.coordDerivationScaled M p (S.scaledParam M j) = 0 := by
  have hex := (hder.2.1 M hM).1 p
  rw [StrictHenselianSetting.coordDerivationScaled, dif_pos hex]
  exact hex.choose_spec

end Foliation.Curves.LocalToGlobal
