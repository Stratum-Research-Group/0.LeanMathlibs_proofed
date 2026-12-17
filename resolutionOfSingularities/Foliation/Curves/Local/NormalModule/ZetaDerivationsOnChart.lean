import Foliation.Curves.Local.NormalModule.ZDataChartExists

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

variable (S : DenseBlockData F)

theorem basisDerivationKillingDenseCoords_spec_of_chart (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (hB : TowerFieldsBasicFacts K F) {c : TowerChart F S.towerSnocDense} (hc : c.IsTowerChart) {zd : BlockData Ω S.trdeg} (hz : c.lastBlockData = zd)
    (e : S.FlatCoordIndex) :
    (∀ a : S.towerTopField, derivationToFun (S.basisDerivationKillingDenseCoords zd e) a = ((S.basisDerivation e a : S.towerTopField) : Ω)) ∧
      ∀ l, derivationToFun (S.basisDerivationKillingDenseCoords zd e) (S.denseCoordinate zd l) = 0 := by
  have hT := hS.tower_maxThick.1
  have hTz : S.towerSnocDense.IsBlockTower F := (S.tower.isTower_snoc_iff S.denseBlock F).2 ⟨hT, hL1.1⟩
  have hrc : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have hLJLz : S.towerTopField ≤ S.denseTopField := S.towerTopField_le_denseTopField hB hTz
  have hLzKa : S.denseTopField = algClosureInCompletion K := hL1.2.2
  have hKaLz : algClosureInCompletion K ≤ S.denseTopField := hLzKa.ge
  have hζ : ∀ l, S.denseCoordinate zd l = c.coord (.inr (.inr (S.tower.lastIdx S.denseBlock l))) := fun l => by
    rw [← hz]; show _ = c.normalizedCoord _; rw [TowerChart.u_lastIdx]; rfl
  have hζLz : ∀ l, S.denseCoordinate zd l ∈ S.denseTopField := fun l => by rw [hζ l]; exact coord_mem_towerTop hB hTz hc _
  have hspan := (hL10 S.tower hT c.restrict hrc).2.2.2.2.2.1
  have hmem : S.basisDerivation e ∈ Submodule.span S.towerTopField (Set.range c.restrict.basisDerivation) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨g, hgeq⟩ := (Submodule.mem_span_range_iff_exists_fun S.towerTopField).1 hmem
  let Θ : Derivation k S.denseTopField S.denseTopField :=
    ∑ e', (⟨(g e' : Ω), hLJLz (g e').2⟩ : S.denseTopField) • c.basisDerivation (S.liftCoordIndex e')
  have hΘfn : ∀ x ∈ S.denseTopField, derivationToFun Θ x = ∑ e', (g e' : Ω) * derivationToFun (c.basisDerivation (S.liftCoordIndex e')) x := by
    intro x hx
    rw [derivationToFun_of_mem _ hx]
    simp only [Θ, sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_sum,
      IntermediateField.coe_mul]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [derivationToFun_of_mem _ hx]
  have hΘLJ : ∀ a : S.towerTopField, derivationToFun Θ a = ((S.basisDerivation e a : S.towerTopField) : Ω) := by
    intro a
    rw [hΘfn _ (hLJLz a.2), ← hgeq]
    simp only [sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_sum,
      IntermediateField.coe_mul]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [S.basisDerivation_liftCoordIndex_restrict hS hL10 hL15 hB hTz hc e' a]
  have hΘζ : ∀ l, derivationToFun Θ (S.denseCoordinate zd l) = 0 := by
    intro l
    rw [hΘfn _ (hζLz l)]
    refine Finset.sum_eq_zero fun e' _ => ?_
    rw [hζ l, basisDerivation_apply_coord hL10 hB hTz hc, if_neg (S.liftCoordIndex_ne_dense e' l), mul_zero]
  let θK : Derivation k (algClosureInCompletion K) (algClosureInCompletion K) := derivationRestrict Θ hKaLz (fun a _ => hLzKa.le (derivationToFun_mem _ a))
  have hex : ∃ θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K),
      (∀ a : S.towerTopField, derivationToFun θ a = ((S.basisDerivation e a : S.towerTopField) : Ω)) ∧ ∀ l, derivationToFun θ (S.denseCoordinate zd l) = 0 :=
    ⟨θK, fun a => by
        rw [derivationToFun_derivationRestrict _ _ _ _ (hLzKa.le (hLJLz a.2))]; exact hΘLJ a,
      fun l => by rw [derivationToFun_derivationRestrict _ _ _ _ (hLzKa.le (hζLz l))]; exact hΘζ l⟩
  unfold basisDerivationKillingDenseCoords; rw [dif_pos hex]; exact Classical.choose_spec hex

theorem dz_spec_of_chart (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (hB : TowerFieldsBasicFacts K F) {c : TowerChart F S.towerSnocDense} (hc : c.IsTowerChart) {zd : BlockData Ω S.trdeg} (hz : c.lastBlockData = zd)
    (q : Fin S.trdeg) : (∀ a : S.towerTopField, S.partialDenseFn q a = 0) ∧
      (∀ l, S.partialDenseFn q (S.denseBlock l) = if l = q then 1 else 0) ∧
      ∀ a : S.denseTopField, ((S.partialDenseCoordinate c q a : S.denseTopField) : Ω) = F.valuePow (zd.radius q) * S.partialDenseFn q a := by
  have hF : F.IsMonomialFrame := hS.standard.2
  have hT := hS.tower_maxThick.1
  have hTz : S.towerSnocDense.IsBlockTower F := (S.tower.isTower_snoc_iff S.denseBlock F).2 ⟨hT, hL1.1⟩
  have hrc : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have hzd : S.IsValidDenseData zd := hz ▸ ((TowerChart.isChart_snoc_iff c).1 hc).2.1
  have hzd' : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  have hbase := isBaseField_L_of_isTower hF hT S.tower.numBlocks
  have hLJKa : S.towerTopField ≤ algClosureInCompletion K := hbase.2.2
  have hxLJ : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ S.towerTopField := fun γ hγ => hbase.2.1 (hB.1 γ hγ)
  have hLJLz : S.towerTopField ≤ S.denseTopField := S.towerTopField_le_denseTopField hB hTz
  have hLzKa : S.denseTopField = algClosureInCompletion K := hL1.2.2
  have hKaLz : algClosureInCompletion K ≤ S.denseTopField := hLzKa.ge
  have hzK : ∀ l, S.denseBlock l ∈ algClosureInCompletion K := fun l => field_le_ka (hS.denseBlock_mem_field l)
  have hζ : ∀ l, S.denseCoordinate zd l = c.coord (.inr (.inr (S.tower.lastIdx S.denseBlock l))) := fun l => by
    rw [← hz]; show _ = c.normalizedCoord _; rw [TowerChart.u_lastIdx]; rfl
  have hζLz : ∀ l, S.denseCoordinate zd l ∈ S.denseTopField := fun l => by rw [hζ l]; exact coord_mem_towerTop hB hTz hc _
  have hdzLJ : ∀ a : S.towerTopField, derivationToFun (S.partialDenseCoordinate c q) a = 0 := by
    have heq : derivationRestrictToField (S.partialDenseCoordinate c q) hLJLz = 0 :=
      derivation_ext_on_coords hL10 hL15 hB hF hS.tower_maxThick hrc _ _ fun e' => by
        simp only [derivationRestrict_apply, Derivation.zero_apply]
        show derivationToFun (c.basisDerivation (.inr (.inr (S.tower.lastIdx S.denseBlock q)))) (c.restrict.coord e') = 0
        rw [← S.coord_liftCoordIndex c e', basisDerivation_apply_coord hL10 hB hTz hc,
          if_neg (fun h => S.liftCoordIndex_ne_dense e' q h.symm)]
    intro a
    have := congrArg (fun D : Derivation k S.towerTopField Ω => D a) heq
    simpa using this
  have hdzζ : ∀ l, derivationToFun (S.partialDenseCoordinate c q) (S.denseCoordinate zd l) = if l = q then 1 else 0 := by
    intro l
    rw [hζ l]
    show derivationToFun (c.basisDerivation (.inr (.inr (S.tower.lastIdx S.denseBlock q)))) (c.coord (.inr (.inr (S.tower.lastIdx S.denseBlock l)))) = _
    rw [basisDerivation_apply_coord hL10 hB hTz hc]
    by_cases hlq : l = q
    · subst hlq; simp
    · have : ¬ (Sum.inr (Sum.inr (S.tower.lastIdx S.denseBlock q)) : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ S.towerSnocDense.Index) =
          .inr (.inr (S.tower.lastIdx S.denseBlock l)) := fun h => hlq ((S.tower.lastIdx_injective S.denseBlock)
            (Sum.inr_injective (Sum.inr_injective h))).symm
      rw [if_neg this, if_neg hlq]
  have hρq := (hzd' q).2.1
  let xr : S.denseTopField := ⟨F.valuePow (-zd.radius q), hLJLz (hxLJ _ (neg_mem hρq))⟩
  let D' : Derivation k (algClosureInCompletion K) (algClosureInCompletion K) :=
    derivationRestrict (xr • S.partialDenseCoordinate c q) hKaLz (fun a _ => hLzKa.le (derivationToFun_mem _ a))
  have hD' : ∀ a ∈ algClosureInCompletion K, derivationToFun D' a = F.valuePow (-zd.radius q) * derivationToFun (S.partialDenseCoordinate c q) a := by
    intro a ha
    rw [derivationToFun_derivationRestrict _ _ _ a ha, derivationToFun_of_mem _ (hKaLz ha), derivationToFun_of_mem _ (hKaLz ha)]
    rfl
  have hD'1 : ∀ a : S.towerTopField, derivationToFun D' a = 0 := fun a => by
    rw [hD' _ (hLJKa a.2), hdzLJ, mul_zero]
  have hD'2 : ∀ l, derivationToFun D' (S.denseBlock l) = if l = q then 1 else 0 := by
    intro l
    have hρl := (hzd' l).2.1
    have haLz : zd.center l ∈ S.denseTopField := hLJLz (hzd' l).1
    have hxLz : F.valuePow (zd.radius l) ∈ S.denseTopField := hLJLz (hxLJ _ hρl)
    rw [hD' _ (hzK l), S.denseBlock_eq_centre_add_xpow_mul hF hzd l, derivationToFun_add _ haLz (mul_mem hxLz (hζLz l)),
      derivationToFun_mul _ hxLz (hζLz l), hdzLJ ⟨_, (hzd' l).1⟩, hdzLJ ⟨_, hxLJ _ hρl⟩, hdzζ]
    split_ifs with hlq
    · subst hlq; rw [mul_one, mul_zero, add_zero, zero_add, xpow_neg_mul_xpow hF hρl]
    · simp
  have hex : ∃ θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K),
      (∀ a : S.towerTopField, derivationToFun θ a = 0) ∧ ∀ l, derivationToFun θ (S.denseBlock l) = if l = q then 1 else 0 :=
    ⟨D', hD'1, hD'2⟩
  have hdz : (∀ a : S.towerTopField, derivationToFun (S.partialDense q) a = 0) ∧
      ∀ l, derivationToFun (S.partialDense q) (S.denseBlock l) = if l = q then 1 else 0 := by
    unfold partialDense; rw [dif_pos hex]; exact Classical.choose_spec hex
  have heq := derivation_eq_of_agree_towerTopField_and_z S hS hL1 hLJKa hzK (derivationRestrictToField (S.partialDense q) le_rfl) (derivationRestrictToField D' le_rfl)
    (fun x hx => by
      show derivationToFun (S.partialDense q) x = derivationToFun D' x
      rw [hdz.1 ⟨x, hx⟩, hD'1 ⟨x, hx⟩])
    (fun l x hx => by
      show derivationToFun (S.partialDense q) x = derivationToFun D' x
      rw [hx, hdz.2, hD'2])
  refine ⟨hdz.1, hdz.2, fun a => ?_⟩
  have haK : (a : Ω) ∈ algClosureInCompletion K := hLzKa.le a.2
  have h1 := congrArg (fun D : Derivation k (algClosureInCompletion K) Ω => D ⟨a, haK⟩) heq
  simp only [derivationRestrict_apply] at h1
  show ((S.partialDenseCoordinate c q a : S.denseTopField) : Ω) = F.valuePow (zd.radius q) * derivationToFun (S.partialDense q) (a : Ω)
  rw [h1, hD' _ haK, ← mul_assoc, xpow_mul_xpow_neg hF hρq, one_mul, derivationToFun_coe]

end DenseBlockData

end Foliation.Curves.Local.NormalModule
