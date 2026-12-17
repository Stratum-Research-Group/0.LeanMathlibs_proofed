import Foliation.Curves.Local.NormalModule.BasisFieldsRestriction

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

variable (S : DenseBlockData F)

theorem denseBlock_eq_centre_add_xpow_mul (hF : F.IsMonomialFrame) {zd : BlockData Ω S.trdeg} (hzd : S.IsValidDenseData zd) (l : Fin S.trdeg) :
    S.denseBlock l = zd.center l + F.valuePow (zd.radius l) * S.denseCoordinate zd l := by
  have hzd' : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  show S.denseBlock l = zd.center l + F.valuePow (zd.radius l) * ((S.denseBlock l - zd.center l) / F.valuePow (zd.radius l))
  rw [mul_div_cancel₀ _ (hF.valuePow_ne_zero _ (hzd' l).2.1)]; ring

theorem derivation_ext_of_denseCoordinate (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hB : TowerFieldsBasicFacts K F) (hLJKa : S.towerTopField ≤ algClosureInCompletion K)
    {zd : BlockData Ω S.trdeg} (hzd : S.IsValidDenseData zd) (θ1 θ2 : Derivation k (algClosureInCompletion K) (algClosureInCompletion K))
    (h1 : ∀ a : S.towerTopField, derivationToFun θ1 a = derivationToFun θ2 a)
    (h2 : ∀ l, derivationToFun θ1 (S.denseCoordinate zd l) = derivationToFun θ2 (S.denseCoordinate zd l)) :
    ∀ a : algClosureInCompletion K, derivationToFun θ1 a = derivationToFun θ2 a := by
  have hF : F.IsMonomialFrame := hS.standard.2
  have hzd' : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  have hL0 : frameFieldAlgClosure F ≤ S.towerTopField := (isBaseField_L_of_isTower hF hS.tower_maxThick.1 S.tower.numBlocks).2.1
  have hzK : ∀ l, S.denseBlock l ∈ algClosureInCompletion K := fun l => field_le_ka (hS.denseBlock_mem_field l)
  have heq := derivation_eq_of_agree_towerTopField_and_z S hS hL1 hLJKa hzK (derivationRestrictToField θ1 le_rfl) (derivationRestrictToField θ2 le_rfl)
    (fun x hx => h1 ⟨x, hx⟩)
    (fun l x hx => by
      show derivationToFun θ1 x = derivationToFun θ2 x
      rw [hx]
      have hρ := (hzd' l).2.1
      have hxρ : F.valuePow (zd.radius l) ∈ S.towerTopField := hL0 (hB.1 _ hρ)
      have haK : zd.center l ∈ algClosureInCompletion K := hLJKa (hzd' l).1
      have hxK : F.valuePow (zd.radius l) ∈ algClosureInCompletion K := hLJKa hxρ
      have hζK : S.denseCoordinate zd l ∈ algClosureInCompletion K := div_mem (sub_mem (hzK l) haK) hxK
      rw [S.denseBlock_eq_centre_add_xpow_mul hF hzd l]
      rw [derivationToFun_add _ haK (mul_mem hxK hζK), derivationToFun_add _ haK (mul_mem hxK hζK),
        derivationToFun_mul _ hxK hζK, derivationToFun_mul _ hxK hζK, h1 ⟨_, (hzd' l).1⟩, h1 ⟨_, hxρ⟩, h2 l])
  intro a
  exact congrArg (fun D : Derivation k (algClosureInCompletion K) Ω => D a) heq

theorem admissibleChartFrames_of_interface (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F)
    (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hLAT : ChartLatticeComparison K F) (hmon : BaseMonomialMembership K F)
    (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : S.AdmissibleChartFrames C Ca zd c := by
  intro hCB hCa hadm
  have hF : F.IsMonomialFrame := hS.standard.2
  have hT := hS.tower_maxThick.1
  have hTh := hS.tower_maxThick.2.1
  have hRfc := hS.flatChart_isChart
  have hc := hadm.isChart
  have hz := hadm.lastBlockData_eq
  have hb := hc.isBaseChart
  have hTz : S.towerSnocDense.IsBlockTower F := (S.tower.isTower_snoc_iff S.denseBlock F).2 ⟨hT, hL1.1⟩
  have hrc : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have hzd : S.IsValidDenseData zd := hz ▸ ((TowerChart.isChart_snoc_iff c).1 hc).2.1
  have hzd' : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  have hbase := isBaseField_L_of_isTower hF hT S.tower.numBlocks
  have hLJKa : S.towerTopField ≤ algClosureInCompletion K := hbase.2.2
  have hL0 : frameFieldAlgClosure F ≤ S.towerTopField := hbase.2.1
  have hxLJ : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ S.towerTopField := fun γ hγ => hL0 (hB.1 γ hγ)
  have hLJLz : S.towerTopField ≤ S.denseTopField := S.towerTopField_le_denseTopField hB hTz
  have hLzKa : S.denseTopField = algClosureInCompletion K := hL1.2.2
  have hKaLz : algClosureInCompletion K ≤ S.denseTopField := hLzKa.symm ▸ le_rfl
  have hCg : C ∈ divisibleValueGroup K := hCB.1
  have hRJ : c.restrict.stageRing S.tower.numBlocks = c.stageRing S.tower.numBlocks := TowerChart.restrict_R_of_le c S.tower.numBlocks le_rfl
  have LAT := hLAT S.tower hT hTh S.flatChart c.restrict hRfc hrc hadm.flatChart_u_mem hadm.flatChart_lat_le hadm.flatChart_kap_le
  obtain ⟨s, hs, hsL⟩ := LAT.2.2.2.2.1
  have hσg : S.thickExponentDefect c ∈ divisibleValueGroup K :=
    Submodule.sum_mem _ fun p _ => sub_mem ((chart_mem_divisibleValueGroup_of_mem_lat c hb) (hc.radius_mem_lattice _))
      ((chart_mem_divisibleValueGroup_of_mem_lat S.flatChart hRfc.isBaseChart) (hRfc.radius_mem_lattice p))
  have hKaLz : algClosureInCompletion K ≤ S.denseTopField := hLzKa.ge
  have hzK : ∀ l, S.denseBlock l ∈ algClosureInCompletion K := fun l => field_le_ka (hS.denseBlock_mem_field l)
  have hsθ : ∀ (e : S.FlatCoordIndex) (a : S.towerTopField),
      (((s • S.basisDerivation e) a : S.towerTopField) : Ω) = F.valuePow (S.thickExponentDefect c) * ((S.basisDerivation e a : S.towerTopField) : Ω) := by
    intro e a
    rw [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, hs]; rfl
  have hζ : ∀ l, S.denseCoordinate zd l = c.coord (.inr (.inr (S.tower.lastIdx S.denseBlock l))) := fun l => by
    rw [← hz]; show _ = c.normalizedCoord _; rw [TowerChart.u_lastIdx]; rfl
  have hζLz : ∀ l, S.denseCoordinate zd l ∈ S.denseTopField := fun l => by rw [hζ l]; exact coord_mem_towerTop hB hTz hc _
  have hζK : ∀ l, S.denseCoordinate zd l ∈ algClosureInCompletion K := fun l => hLzKa.le (hζLz l)

  have hθa : ∀ (e : S.FlatCoordIndex) (l : Fin S.trdeg),
      F.valuePow (S.thickExponentDefect c + Ca) * derivationToFun (S.basisDerivation e) (zd.center l) ∈ c.restrict.stageRing S.tower.numBlocks := by
    intro e l
    have haLJ := (hzd' l).1
    rcases hCa with h0 | hCC
    · have ha : zd.center l ∈ c.restrict.stageRing S.tower.numBlocks := by
        have := hadm.xpow_mul_centre_mem l; rwa [h0, xpow_zero_eq_one hF, one_mul] at this
      have := (hsL e).1 ⟨zd.center l, haLJ⟩ ha
      rw [show s • S.flatChart.basisDerivation e = s • S.basisDerivation e from rfl, hsθ] at this
      rw [h0, add_zero, derivationToFun_of_mem _ haLJ]; exact this
    · have hb' : F.valuePow C * zd.center l ∈ c.restrict.stageRing S.tower.numBlocks := by
        have := hadm.xpow_mul_centre_mem l; rwa [hCC] at this
      let xC : S.towerTopField := ⟨F.valuePow C, hxLJ C hCg⟩
      let a' : S.towerTopField := ⟨zd.center l, haLJ⟩
      have h1 := (hsL e).1 (xC * a') hb'
      have hClat : C ∈ c.lattice :=
        chart_mem_lat_of_mem_closure c ((hmon c.toBaseChart hb C hCg).1.1 (chart_R_zero_eq_base c ▸ hadm.xpow_bound_mem))
      have hxne : F.valuePow C ≠ 0 := hF.valuePow_ne_zero C hCg
      have hmu : c.restrict.IsMonomialTimesUnit S.tower.numBlocks (addValReal ((xC : S.towerTopField) : Ω)) xC := by
        show c.restrict.IsMonomialTimesUnit S.tower.numBlocks (addValReal (F.valuePow C)) (F.valuePow C)
        rw [hF.addValReal_valuePow C hCg]
        refine ⟨hxne, hClat, ?_, ?_, ?_⟩
        · rw [xpow_neg_mul_xpow hF hCg]; exact one_mem _
        · rw [mul_inv_cancel₀ hxne]; exact one_mem _
        · rw [abs_of_nonneg hCB.2.1, TowerChart.restrict_R_of_le c 0 (Nat.zero_le _)]; exact hadm.xpow_bound_mem
      obtain ⟨g, hg, hgeq⟩ := hL14.1 S.tower hT c.restrict hrc xC (fun h0 => hxne (congrArg Subtype.val h0))
        hmu (s • S.flatChart.basisDerivation e) (hsL e)
      have hleib := (s • S.flatChart.basisDerivation e).leibniz xC a'
      have hleib' : (((s • S.flatChart.basisDerivation e) (xC * a') : S.towerTopField) : Ω) =
          F.valuePow C * (((s • S.flatChart.basisDerivation e) a' : S.towerTopField) : Ω) +
            zd.center l * (((s • S.flatChart.basisDerivation e) xC : S.towerTopField) : Ω) := by
        rw [hleib]; rfl
      have hsa : (((s • S.flatChart.basisDerivation e) a' : S.towerTopField) : Ω) = F.valuePow (S.thickExponentDefect c) * derivationToFun (S.basisDerivation e) (zd.center l) := by
        rw [show s • S.flatChart.basisDerivation e = s • S.basisDerivation e from rfl, hsθ, derivationToFun_of_mem _ haLJ]
      rw [hsa, hgeq] at hleib'
      have : F.valuePow (S.thickExponentDefect c + Ca) * derivationToFun (S.basisDerivation e) (zd.center l) =
          (((s • S.flatChart.basisDerivation e) (xC * a') : S.towerTopField) : Ω) - (F.valuePow C * zd.center l) * g := by
        rw [hleib', hCC, xpow_add_of_mem_divisibleValueGroup hF hσg hCg]; ring
      rw [this]
      exact sub_mem h1 (mul_mem hb' hg)

  have h2 : ∀ e : S.FlatCoordIndex, (∀ a : S.towerTopField, derivationToFun (S.basisDerivationKillingDenseCoords zd e) a = ((S.basisDerivation e a : S.towerTopField) : Ω)) ∧
      (∀ l, derivationToFun (S.basisDerivationKillingDenseCoords zd e) (S.denseCoordinate zd l) = 0) ∧
      ∃ θ ∈ c.logDerivations, ∀ a : S.denseTopField,
        ((θ a : S.denseTopField) : Ω) = F.valuePow (S.thickExponentDefect c) * derivationToFun (S.basisDerivationKillingDenseCoords zd e) a := by
    intro e
    obtain ⟨g, hgR, hgeq⟩ := (hL10 S.tower hT c.restrict hrc).2.2.1 _ (hsL e)
    let Θ : Derivation k S.denseTopField S.denseTopField :=
      ∑ e', (⟨(g e' : Ω), hLJLz (g e').2⟩ : S.denseTopField) • c.basisDerivation (S.liftCoordIndex e')
    have hΘfn : ∀ x ∈ S.denseTopField, derivationToFun Θ x = ∑ e', (g e' : Ω) * derivationToFun (c.basisDerivation (S.liftCoordIndex e')) x := by
      intro x hx
      rw [derivationToFun_of_mem _ hx]
      simp only [Θ, sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_sum,
        IntermediateField.coe_mul]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [derivationToFun_of_mem _ hx]
    have hΘLam : Θ ∈ c.logDerivations := sum_mem_Lam c _ _ fun e' _ =>
      smul_mem_Lam c (chart_R_mono c (by simp) (hRJ ▸ hgR e')) ((hL10 S.towerSnocDense hTz c hc).2.1 _)
    have hΘLJ : ∀ a : S.towerTopField, derivationToFun Θ a = F.valuePow (S.thickExponentDefect c) * ((S.basisDerivation e a : S.towerTopField) : Ω) := by
      intro a
      rw [hΘfn _ (hLJLz a.2), ← hsθ e a, show s • S.basisDerivation e = s • S.flatChart.basisDerivation e from rfl, hgeq]
      simp only [sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_sum,
        IntermediateField.coe_mul]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [S.basisDerivation_liftCoordIndex_restrict hS hL10 hL15 hB hTz hc e' a]
    have hΘζ : ∀ l, derivationToFun Θ (S.denseCoordinate zd l) = 0 := by
      intro l
      rw [hΘfn _ (hζLz l)]
      refine Finset.sum_eq_zero fun e' _ => ?_
      rw [hζ l, basisDerivation_apply_coord hL10 hB hTz hc, if_neg (S.liftCoordIndex_ne_dense e' l), mul_zero]
    let xs : S.denseTopField := ⟨F.valuePow (-S.thickExponentDefect c), hLJLz (hxLJ _ (neg_mem hσg))⟩
    let θK : Derivation k (algClosureInCompletion K) (algClosureInCompletion K) :=
      derivationRestrict (xs • Θ) hKaLz (fun a _ => hLzKa.le (derivationToFun_mem _ a))
    have hθK : ∀ a ∈ algClosureInCompletion K, derivationToFun θK a = F.valuePow (-S.thickExponentDefect c) * derivationToFun Θ a := by
      intro a ha
      rw [derivationToFun_derivationRestrict _ _ _ a ha, derivationToFun_of_mem _ (hKaLz ha), derivationToFun_of_mem _ (hKaLz ha)]
      rfl
    have hθK1 : ∀ a : S.towerTopField, derivationToFun θK a = ((S.basisDerivation e a : S.towerTopField) : Ω) := fun a => by
      rw [hθK _ (hLJKa a.2), hΘLJ, ← mul_assoc, xpow_neg_mul_xpow hF hσg, one_mul]
    have hθK2 : ∀ l, derivationToFun θK (S.denseCoordinate zd l) = 0 := fun l => by
      rw [hθK _ (hζK l), hΘζ, mul_zero]
    have hex : ∃ θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K),
        (∀ a : S.towerTopField, derivationToFun θ a = ((S.basisDerivation e a : S.towerTopField) : Ω)) ∧ ∀ l, derivationToFun θ (S.denseCoordinate zd l) = 0 :=
      ⟨θK, hθK1, hθK2⟩
    have hTZ : (∀ a : S.towerTopField, derivationToFun (S.basisDerivationKillingDenseCoords zd e) a = ((S.basisDerivation e a : S.towerTopField) : Ω)) ∧
        ∀ l, derivationToFun (S.basisDerivationKillingDenseCoords zd e) (S.denseCoordinate zd l) = 0 := by
      unfold basisDerivationKillingDenseCoords; rw [dif_pos hex]; exact Classical.choose_spec hex
    have hagree := S.derivation_ext_of_denseCoordinate hS hL1 hB hLJKa hzd (S.basisDerivationKillingDenseCoords zd e) θK
      (fun a => by rw [hTZ.1, hθK1]) (fun l => by rw [hTZ.2, hθK2])
    refine ⟨hTZ.1, hTZ.2, Θ, hΘLam, fun a => ?_⟩
    have haK : (a : Ω) ∈ algClosureInCompletion K := hLzKa.le a.2
    have h1 := hagree ⟨a, haK⟩
    show _ = F.valuePow (S.thickExponentDefect c) * derivationToFun (S.basisDerivationKillingDenseCoords zd e) (a : Ω)
    rw [show derivationToFun (S.basisDerivationKillingDenseCoords zd e) (a : Ω) = derivationToFun θK (a : Ω) from h1, hθK _ haK, ← mul_assoc,
      xpow_mul_xpow_neg hF hσg, one_mul, derivationToFun_coe]

  have h3 : ∀ q : Fin S.trdeg, (∀ a : S.towerTopField, S.partialDenseFn q a = 0) ∧
      (∀ l, S.partialDenseFn q (S.denseBlock l) = if l = q then 1 else 0) ∧
      ∀ a : S.denseTopField, ((S.partialDenseCoordinate c q a : S.denseTopField) : Ω) = F.valuePow (zd.radius q) * S.partialDenseFn q a := by
    intro q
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
  exact ⟨⟨LAT.2.1, LAT.2.2.1, fun e => ⟨s, hs, hsL e⟩, hθa⟩, h2, h3⟩

end DenseBlockData

end Foliation.Curves.Local.NormalModule
