import Foliation.Curves.Local.NormalModule.DerivationRestriction

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

variable (S : DenseBlockData F)

theorem basisDerivation_apply_coord {T : BlockTower Ω} (hL10 : ChartDerivationLatticeBasis K F) (hB : TowerFieldsBasicFacts K F) (hT : T.IsBlockTower F)
    {c0 : TowerChart F T} (hc0 : c0.IsTowerChart) (e e' : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    derivationToFun (c0.basisDerivation e) (c0.coord e') = if e = e' then (if e.isLeft then c0.coord e else 1) else 0 := by
  rw [derivationToFun_of_mem _ (coord_mem_towerTop hB hT hc0 e')]
  exact basisDerivation_isBasisDerivation hL10 hT hc0 e e' _ rfl

theorem derivationFn_eq_sum_coeff_basisDerivation (hS : S.IsStandard) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F)
    (hLJKa : S.towerTopField ≤ algClosureInCompletion K) (a : S.towerTopField) :
    S.derivationFn a = ∑ e : S.FlatCoordIndex, S.coeff e * derivationToFun (S.basisDerivation e) a := by
  have hF : F.IsMonomialFrame := hS.standard.2
  have hT := hS.tower_maxThick.1
  have hRfc := hS.flatChart_isChart
  let D2 : Derivation k S.towerTopField Ω := ∑ e : S.FlatCoordIndex, S.coeff e • derivationRestrictToField (S.basisDerivation e) le_rfl
  have hD2 : ∀ s : S.towerTopField, D2 s = ∑ e : S.FlatCoordIndex, S.coeff e * derivationToFun (S.basisDerivation e) s := fun s => by
    simp only [D2, derivation_finset_sum_apply, Derivation.smul_apply, derivationRestrict_apply, smul_eq_mul]
  have heq : derivationRestrictToField S.derivation hLJKa = D2 := by
    refine derivation_ext_on_coords hL10 hL15 hB hF hS.tower_maxThick hRfc _ _ fun e' => ?_
    rw [hD2, derivationRestrict_apply]
    show S.derivationFn (S.flatChart.coord e') = ∑ e : S.FlatCoordIndex, S.coeff e * derivationToFun (S.flatChart.basisDerivation e) (S.flatChart.coord e')
    simp only [basisDerivation_apply_coord hL10 hB hT hRfc, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rcases e' with i | j | p
    · simp only [Sum.isLeft_inl, if_true]
      show S.derivationFn (S.flatChart.monomial i) = S.derivationFn (S.flatChart.monomial i) / S.flatChart.monomial i * S.flatChart.monomial i
      exact (div_mul_cancel₀ (S.derivationFn (S.flatChart.monomial i)) (show S.flatChart.monomial i ≠ 0 from hF.valuePow_ne_zero _ (hRfc.isBaseChart.exponent_mem i))).symm
    · simp only [Sum.isLeft_inr, mul_one]; rfl
    · simp only [Sum.isLeft_inr, mul_one]; rfl
  have := congrArg (fun D : Derivation k S.towerTopField Ω => D a) heq
  simp only [derivationRestrict_apply] at this
  rw [← hD2]; exact this

theorem towerTopField_le_denseTopField (hB : TowerFieldsBasicFacts K F) (hTz : S.towerSnocDense.IsBlockTower F) : S.towerTopField ≤ S.denseTopField := by
  have := (hB.2.2.2.1 S.towerSnocDense hTz S.tower.numBlocks S.towerSnocDense.numBlocks (by simp)).1
  rwa [S.tower.L_snoc_of_le S.denseBlock F S.tower.numBlocks le_rfl] at this

theorem basisDerivation_liftCoordIndex_restrict (hS : S.IsStandard) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F)
    (hTz : S.towerSnocDense.IsBlockTower F) {c : TowerChart F S.towerSnocDense} (hc : c.IsTowerChart) (e : S.FlatCoordIndex) (a : S.towerTopField) :
    derivationToFun (c.basisDerivation (S.liftCoordIndex e)) a = ((c.restrict.basisDerivation e a : S.towerTopField) : Ω) := by
  have hF : F.IsMonomialFrame := hS.standard.2
  have hT := hS.tower_maxThick.1
  have hrc : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have hle := S.towerTopField_le_denseTopField hB hTz
  have heq : derivationRestrictToField (c.basisDerivation (S.liftCoordIndex e)) hle = derivationRestrictToField (c.restrict.basisDerivation e) le_rfl := by
    refine derivation_ext_on_coords hL10 hL15 hB hF hS.tower_maxThick hrc _ _ fun e' => ?_
    simp only [derivationRestrict_apply]
    show derivationToFun (c.basisDerivation (S.liftCoordIndex e)) (c.restrict.coord e') = derivationToFun (c.restrict.basisDerivation e) (c.restrict.coord e')
    have h1 := basisDerivation_apply_coord hL10 hB hTz hc (S.liftCoordIndex e) (S.liftCoordIndex e')
    rw [S.coord_liftCoordIndex] at h1
    rw [h1, basisDerivation_apply_coord hL10 hB hT hrc]
    simp only [(S.liftCoordIndex_injective).eq_iff, S.liftCoordIndex_isLeft, S.coord_liftCoordIndex]
  have := congrArg (fun D : Derivation k S.towerTopField Ω => D a) heq
  simp only [derivationRestrict_apply] at this
  rw [this, derivationToFun_coe]

end DenseBlockData

end Foliation.Curves.Local.NormalModule
