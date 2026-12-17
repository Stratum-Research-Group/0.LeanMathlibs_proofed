import Foliation.Curves.Local.NormalModule.ConnectionMatrixApproximation
import Foliation.Curves.Local.NormalModule.EvaluationAndGrowthBounds
import Foliation.AllRanks.Local.DenseDecomposition.DenseBlockEvaluationContext

universe u

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section DataSec

variable {S : DenseBlockData F}

theorem extendedDerivation_mem_boundedDerivations_and_eq_on_towerTopField (S : DenseBlockData F) (hS : IsStandardDenseData S) (hL15 : MaxThickTowerDerivationStructure K F) (hLJ : S.towerTopField ≤ algClosureInCompletion K) :
    S.extendedDerivation ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, S.extendedDerivation a = S.derivationFn a := by
  obtain ⟨θ, hθ, -⟩ := (hL15.2.2.1 S.tower hS.maxThick).1 (derivationRestrictToField S.derivation hLJ)
  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, θ a = S.derivationFn a :=
    ⟨θ, hθ.1, fun a => hθ.2 a⟩
  unfold extendedDerivation
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem derivation_Ka_ext_of_agree_towerTopField_z (S : DenseBlockData F) (hS : IsStandardDenseData S) (hL1 : S.IsInfiniteBreadthBlock) (hLJ : S.towerTopField ≤ algClosureInCompletion K)
    (hzK : ∀ l, S.denseBlock l ∈ algClosureInCompletion K)
    (D1 D2 : Derivation k (algClosureInCompletion K) Ω) (h1 : ∀ x : algClosureInCompletion K, (x : Ω) ∈ S.towerTopField → D1 x = D2 x)
    (h2 : ∀ (l : Fin S.trdeg) (x : algClosureInCompletion K), (x : Ω) = S.denseBlock l → D1 x = D2 x) : D1 = D2 := by
  haveI : CharZero k := hS.std.1.1
  ext x
  let S0 : Set (algClosureInCompletion K) := {y | (y : Ω) ∈ S.towerTopField ∨ (y : Ω) ∈ Set.range S.denseBlock}
  have hS0 : ∀ s ∈ S0, (D1 - D2) s = 0 := by
    rintro s (hs | ⟨l, hl⟩)
    · rw [Derivation.sub_apply, h1 s hs, sub_self]
    · rw [Derivation.sub_apply, h2 l s hl.symm, sub_self]
  have hk : ∀ c : k, (D1 - D2) (algebraMap k (algClosureInCompletion K) c) = 0 := fun c => (D1 - D2).map_algebraMap c
  have hE0 := Algebra.derivation_eq_zero_of_mem_adjoin (D1 - D2) hk S0 hS0
  let E0 : IntermediateField k (algClosureInCompletion K) := IntermediateField.adjoin k S0
  haveI : CharZero E0 := charZero_of_injective_algebraMap (algebraMap k E0).injective

  have hxLz : (x : Ω) ∈ relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) := by
    have hLz : ((algClosureInCompletion K : IntermediateField k Ω) : Set Ω) = (relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) : Set Ω) :=
      congrArg _ (hL1.2.2.symm.trans (S.tower.L_snoc_J S.denseBlock F))
    have : (x : Ω) ∈ ((algClosureInCompletion K : IntermediateField k Ω) : Set Ω) := x.2
    rw [hLz] at this
    exact this
  have hA0 : IsAlgebraic (IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock)) (x : Ω) :=
    mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars _).1 hxLz)
  have hmap : E0.map (algClosureInCompletion K).val = IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock) := by
    rw [IntermediateField.adjoin_map]
    congr 1
    ext y
    constructor
    · rintro ⟨y', hy', rfl⟩
      exact hy'
    · rintro (hy | ⟨l, rfl⟩)
      · exact ⟨⟨y, hLJ hy⟩, Or.inl hy, rfl⟩
      · exact ⟨⟨S.denseBlock l, hzK l⟩, Or.inr ⟨l, rfl⟩, rfl⟩
  rw [← hmap] at hA0
  obtain ⟨p, hp0, hpx⟩ := hA0
  let e := IntermediateField.equivMap E0 (algClosureInCompletion K).val
  have halg : IsAlgebraic E0 x := by
    refine ⟨p.map (e.symm : E0.map (algClosureInCompletion K).val →+* E0), (Polynomial.map_ne_zero_iff e.symm.injective).2 hp0, ?_⟩
    apply Subtype.val_injective
    rw [Polynomial.aeval_def, ZeroMemClass.coe_zero]
    have := Polynomial.hom_eval₂ (p.map (e.symm : E0.map (algClosureInCompletion K).val →+* E0)) (algebraMap E0 (algClosureInCompletion K))
      ((algClosureInCompletion K).val : algClosureInCompletion K →+* Ω) x
    refine this.trans ?_
    rw [Polynomial.eval₂_map]
    rw [Polynomial.aeval_def] at hpx
    have hring : (((algClosureInCompletion K).val : algClosureInCompletion K →+* Ω).comp (algebraMap E0 (algClosureInCompletion K))).comp
        (e.symm : E0.map (algClosureInCompletion K).val →+* E0) = algebraMap (E0.map (algClosureInCompletion K).val) Ω := by
      ext c
      show (((e.symm c : E0) : algClosureInCompletion K) : Ω) = (c : Ω)
      conv_rhs => rw [← e.apply_symm_apply c]
      rfl
    rw [hring]; exact hpx
  have := Algebra.derivation_eq_zero_of_isAlgebraic (D1 - D2) (fun c => hE0 _ c.2) halg
  rw [Derivation.sub_apply] at this
  exact sub_eq_zero.1 this

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section DataSec

variable (S : DenseBlockData F)

theorem Df_eq_sum_f_mul_theta (hS : IsStandardDenseData S) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F)
    (hLJKa : S.towerTopField ≤ algClosureInCompletion K) (a : S.towerTopField) :
    S.derivationFn a = ∑ e : S.FlatCoordIndex, S.coeff e * derivationToFun (S.basisDerivation e) a := by
  have hF : F.IsMonomialFrame := hS.std.2
  have hT := hS.maxThick.1
  have hRfc := hS.Rf_isChart
  let D2 : Derivation k S.towerTopField Ω := ∑ e : S.FlatCoordIndex, S.coeff e • derivationRestrictToField (S.basisDerivation e) le_rfl
  have hD2 : ∀ s : S.towerTopField, D2 s = ∑ e : S.FlatCoordIndex, S.coeff e * derivationToFun (S.basisDerivation e) s := fun s => by
    simp only [D2, Curves.Local.NormalModule.derivation_finset_sum_apply, Derivation.smul_apply, derivationRestrict_apply, smul_eq_mul]
  have heq : derivationRestrictToField S.derivation hLJKa = D2 := by
    refine derivation_ext_on_coords hL10 hL15 hB hF hS.maxThick hRfc _ _ fun e' => ?_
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

theorem basisDerivation_lift_restrict_towerTopField (hS : IsStandardDenseData S) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F)
    (hTz : S.towerSnocDense.IsBlockTower F) {c : TowerChart F S.towerSnocDense} (hc : c.IsTowerChart) (e : S.FlatCoordIndex) (a : S.towerTopField) :
    derivationToFun (c.basisDerivation (S.liftCoordIndex e)) a = ((c.restrict.basisDerivation e a : S.towerTopField) : Ω) := by
  have hF : F.IsMonomialFrame := hS.std.2
  have hT := hS.maxThick.1
  have hrc : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have hle := S.towerTopField_le_denseTopField hB hTz
  have heq : derivationRestrictToField (c.basisDerivation (S.liftCoordIndex e)) hle = derivationRestrictToField (c.restrict.basisDerivation e) le_rfl := by
    refine derivation_ext_on_coords hL10 hL15 hB hF hS.maxThick hrc _ _ fun e' => ?_
    simp only [derivationRestrict_apply]
    show derivationToFun (c.basisDerivation (S.liftCoordIndex e)) (c.restrict.coord e') = derivationToFun (c.restrict.basisDerivation e) (c.restrict.coord e')
    have h1 := basisDerivation_apply_coord hL10 hB hTz hc (S.liftCoordIndex e) (S.liftCoordIndex e')
    rw [S.coord_liftCoordIndex] at h1
    rw [h1, basisDerivation_apply_coord hL10 hB hT hrc]
    simp only [(S.liftCoordIndex_injective).eq_iff, S.liftCoordIndex_isLeft, S.coord_liftCoordIndex]
  have := congrArg (fun D : Derivation k S.towerTopField Ω => D a) heq
  simp only [derivationRestrict_apply] at this
  rw [this, derivationToFun_coe]

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section DataSec

variable (S : DenseBlockData F)

theorem derivationToFun_eq_of_agree_towerTopField_zeta (hS : IsStandardDenseData S) (hL1 : S.IsInfiniteBreadthBlock) (hB : TowerFieldsBasicFacts K F) (hLJKa : S.towerTopField ≤ algClosureInCompletion K)
    {zd : BlockData Ω S.trdeg} (hzd : S.IsValidDenseData zd) (θ1 θ2 : Derivation k (algClosureInCompletion K) (algClosureInCompletion K))
    (h1 : ∀ a : S.towerTopField, derivationToFun θ1 a = derivationToFun θ2 a)
    (h2 : ∀ l, derivationToFun θ1 (S.denseCoordinate zd l) = derivationToFun θ2 (S.denseCoordinate zd l)) :
    ∀ a : algClosureInCompletion K, derivationToFun θ1 a = derivationToFun θ2 a := by
  have hF : F.IsMonomialFrame := hS.std.2
  have hzd' : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  have hL0 : frameFieldAlgClosure F ≤ S.towerTopField := (isBaseField_L_of_isTower hF hS.maxThick.1 S.tower.numBlocks).2.1
  have hzK : ∀ l, S.denseBlock l ∈ algClosureInCompletion K := fun l => field_le_ka (hS.z_mem l)
  have heq := derivation_Ka_ext_of_agree_towerTopField_z S hS hL1 hLJKa hzK (derivationRestrictToField θ1 le_rfl) (derivationRestrictToField θ2 le_rfl)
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

theorem admissibleChartFrames_of_dfree (hS : IsStandardDenseData S) (hL1 : S.IsInfiniteBreadthBlock) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F)
    (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hLAT : ChartLatticeComparison K F) (hmon : BaseMonomialMembership K F)
    (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : S.AdmissibleChartFrames C Ca zd c := by
  intro hCB hCa hadm
  have hF : F.IsMonomialFrame := hS.std.2
  have hT := hS.maxThick.1
  have hTh := hS.maxThick.2.1
  have hRfc := hS.Rf_isChart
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
  have hzK : ∀ l, S.denseBlock l ∈ algClosureInCompletion K := fun l => field_le_ka (hS.z_mem l)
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
    have hΘLam : Θ ∈ c.logDerivations := Curves.Local.NormalModule.sum_mem_Lam c _ _ fun e' _ =>
      smul_mem_Lam c (chart_R_mono c (by simp) (hRJ ▸ hgR e')) ((hL10 S.towerSnocDense hTz c hc).2.1 _)
    have hΘLJ : ∀ a : S.towerTopField, derivationToFun Θ a = F.valuePow (S.thickExponentDefect c) * ((S.basisDerivation e a : S.towerTopField) : Ω) := by
      intro a
      rw [hΘfn _ (hLJLz a.2), ← hsθ e a, show s • S.basisDerivation e = s • S.flatChart.basisDerivation e from rfl, hgeq]
      simp only [sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_sum,
        IntermediateField.coe_mul]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [basisDerivation_lift_restrict_towerTopField S hS hL10 hL15 hB hTz hc e' a]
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
    have hagree := derivationToFun_eq_of_agree_towerTopField_zeta S hS hL1 hB hLJKa hzd (S.basisDerivationKillingDenseCoords zd e) θK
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
        derivation_ext_on_coords hL10 hL15 hB hF hS.maxThick hrc _ _ fun e' => by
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
    have heq := derivation_Ka_ext_of_agree_towerTopField_z S hS hL1 hLJKa hzK (derivationRestrictToField (S.partialDense q) le_rfl) (derivationRestrictToField D' le_rfl)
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

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section DataSec

variable (S : DenseBlockData F)

open Classical in

theorem exists_chart_lastBlockData_eq (hS : IsStandardDenseData S) (hOC : ExistsChartWithRequirements K F) (hB : TowerFieldsBasicFacts K F) (hD1 : ValueGroupAndRankBounds K F)
    {zd : BlockData Ω S.trdeg} (hzd : S.IsValidDenseData zd) : ∃ c : TowerChart F S.towerSnocDense, c.IsTowerChart ∧ c.lastBlockData = zd := by
  have hF : F.IsMonomialFrame := hS.std.2
  have hT := hS.maxThick.1
  have hTh := hS.maxThick.2.1
  have hzd' : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  have hbase := isBaseField_L_of_isTower hF hT S.tower.numBlocks
  have hxLJ : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ S.towerTopField := fun γ hγ => hbase.2.1 (hB.1 γ hγ)
  have hNg : ∀ l, |addValReal (zd.center l)| ∈ divisibleValueGroup K := fun l => abs_mem_divisibleValueGroup (addValReal_mem_divisibleValueGroup hD1 _)
  have hNa : ∀ l, F.valuePow (|addValReal (zd.center l)|) * zd.center l ∈ normLeOneIn S.towerTopField := by
    intro l
    refine ⟨S.towerTopField.mul_mem (hxLJ _ (hNg l)) (hzd' l).1, norm_le_one_of_nu_nonneg ?_⟩
    rw [nu_mul, nu_xpow_of_mem_divisibleValueGroup hF (hNg l)]
    by_cases h0 : zd.center l = 0
    · rw [h0, nu_zero, EReal.coe_add_top]; exact le_top
    rw [nu_eq_neg_log_norm h0, ← EReal.coe_add]
    refine EReal.coe_nonneg.2 ?_
    have := neg_abs_le (addValReal (zd.center l))
    unfold addValReal at this ⊢
    linarith
  let Req : ℕ → (S.tower.Index → Ω × ℝ) → Finset Ω := fun j _ =>
    if j = S.tower.numBlocks then Finset.univ.image (fun l => F.valuePow (|addValReal (zd.center l)|) * zd.center l) else ∅
  let E : ℕ → (S.tower.Index → Ω × ℝ) → Finset ℝ := fun j _ =>
    if j = 0 then Finset.univ.image zd.radius ∪ Finset.univ.image (fun l => |addValReal (zd.center l)|) else ∅
  let Ep : ℕ → (S.tower.Index → Ω × ℝ) → Finset ℝ := fun _ _ => ∅
  let cs : ℕ → (S.tower.Index → Ω × ℝ) → Finset Ω := fun _ _ => ∅
  let Adm : (b : Fin S.tower.numBlocks) → (S.tower.Index → Ω × ℝ) → Set (BlockData Ω (S.tower.blockLen b)) := fun b _ =>
    {db | IsBlockData K (S.tower.stageField F b) (S.tower.generator b) db}
  have hReq : ∀ j d, (↑(Req j d) : Set Ω) ⊆ normLeOneIn (S.tower.stageField F j) := by
    intro j d x hx
    simp only [Req, Finset.mem_coe] at hx
    split_ifs at hx with hj
    · subst hj
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact hNa l
    · simp at hx
  have hE : ∀ j d, ∀ x ∈ E j d, x ∈ divisibleValueGroup K := by
    intro j d x hx
    simp only [E] at hx
    split_ifs at hx with hj
    · rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx; exact (hzd' l).2.1
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx; exact hNg l
    · simp at hx
  have hfine : ∀ (b : Fin S.tower.numBlocks) d (g0 rho0 : ℝ), 0 < g0 →
      ∃ db ∈ Adm b d, IsFineForThresholds (S.tower.stageField F b) (S.tower.generator b) db g0 rho0 := by
    intro b d g0 rho0 hg0
    have hthick : ∀ t, breadth (S.tower.stageField F b) (S.tower.generator b t) ≠ ⊤ := fun t => hTh ⟨b, t⟩
    choose a ha ρ hρ h1 h2 using fun t =>
      exists_approx_with_small_breadth_gap hS.std.1.2.2 (S.tower.stageField F b) (S.tower.generator b t) (hthick t) hg0
    exact ⟨⟨a, ρ⟩, fun t => ⟨ha t, hρ t, h1 t⟩, fun t => ⟨fun _ => h2 t, fun h => absurd h (hthick t)⟩⟩
  obtain ⟨c0, hc0, -, hmet⟩ := hOC S.tower hT Req E Ep cs Adm
    (fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩) hReq hE
    (by intro j d x hx; simp [Ep] at hx) (by intro j d x hx; simp [cs] at hx)
    (fun b _ _ _ => rfl) (fun b d db h => h) hfine
  refine ⟨snocChart (z := S.denseBlock) c0 zd, ?_, snocChart_lastBlockData c0 zd⟩
  rw [TowerChart.isChart_snoc_iff, snocChart_restrict, snocChart_lastBlockData]
  have hm0 := (hmet 0 (Nat.zero_le _)).2.1
  have hmJ := (hmet S.tower.numBlocks le_rfl).1
  refine ⟨hc0, hzd, fun t => hm0 _ ?_, fun t => ?_⟩
  · show zd.radius t ∈ (if (0 : ℕ) = 0 then _ else _)
    rw [if_pos rfl]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  · refine chart_mem_Rx_of_xpow_mul_mem c0 hF hc0.isBaseChart (γ := |addValReal (zd.center t)|) (hm0 _ ?_) (hmJ ?_)
    · show _ ∈ (if (0 : ℕ) = 0 then _ else _)
      rw [if_pos rfl]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun l => |addValReal (zd.center l)|) (Finset.mem_univ t))
    · rw [Finset.mem_coe]; show _ ∈ (if S.tower.numBlocks = S.tower.numBlocks then _ else _)
      rw [if_pos rfl]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section DataSec

variable (S : DenseBlockData F)

theorem basisDerivationKillingDenseCoords_extends_theta_kills_zeta (hS : IsStandardDenseData S) (hL1 : S.IsInfiniteBreadthBlock) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (hB : TowerFieldsBasicFacts K F) {c : TowerChart F S.towerSnocDense} (hc : c.IsTowerChart) {zd : BlockData Ω S.trdeg} (hz : c.lastBlockData = zd)
    (e : S.FlatCoordIndex) :
    (∀ a : S.towerTopField, derivationToFun (S.basisDerivationKillingDenseCoords zd e) a = ((S.basisDerivation e a : S.towerTopField) : Ω)) ∧
      ∀ l, derivationToFun (S.basisDerivationKillingDenseCoords zd e) (S.denseCoordinate zd l) = 0 := by
  have hT := hS.maxThick.1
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
    rw [basisDerivation_lift_restrict_towerTopField S hS hL10 hL15 hB hTz hc e' a]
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

theorem dzf_kills_towerTopField_dual_z (hS : IsStandardDenseData S) (hL1 : S.IsInfiniteBreadthBlock) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (hB : TowerFieldsBasicFacts K F) {c : TowerChart F S.towerSnocDense} (hc : c.IsTowerChart) {zd : BlockData Ω S.trdeg} (hz : c.lastBlockData = zd)
    (q : Fin S.trdeg) : (∀ a : S.towerTopField, S.partialDenseFn q a = 0) ∧
      (∀ l, S.partialDenseFn q (S.denseBlock l) = if l = q then 1 else 0) ∧
      ∀ a : S.denseTopField, ((S.partialDenseCoordinate c q a : S.denseTopField) : Ω) = F.valuePow (zd.radius q) * S.partialDenseFn q a := by
  have hF : F.IsMonomialFrame := hS.std.2
  have hT := hS.maxThick.1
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
  have hzK : ∀ l, S.denseBlock l ∈ algClosureInCompletion K := fun l => field_le_ka (hS.z_mem l)
  have hζ : ∀ l, S.denseCoordinate zd l = c.coord (.inr (.inr (S.tower.lastIdx S.denseBlock l))) := fun l => by
    rw [← hz]; show _ = c.normalizedCoord _; rw [TowerChart.u_lastIdx]; rfl
  have hζLz : ∀ l, S.denseCoordinate zd l ∈ S.denseTopField := fun l => by rw [hζ l]; exact coord_mem_towerTop hB hTz hc _
  have hdzLJ : ∀ a : S.towerTopField, derivationToFun (S.partialDenseCoordinate c q) a = 0 := by
    have heq : derivationRestrictToField (S.partialDenseCoordinate c q) hLJLz = 0 :=
      derivation_ext_on_coords hL10 hL15 hB hF hS.maxThick hrc _ _ fun e' => by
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
  have heq := derivation_Ka_ext_of_agree_towerTopField_z S hS hL1 hLJKa hzK (derivationRestrictToField (S.partialDense q) le_rfl) (derivationRestrictToField D' le_rfl)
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

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section DataSec

variable (S : DenseBlockData F)

theorem logDerivXPow_rat_combination (hS : IsStandardDenseData S) (hxK : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ algClosureInCompletion K) {ι : Type*} [Fintype ι]
    (w : ι → ℚ) (γ : ι → ℝ) (hγ : ∀ i, γ i ∈ divisibleValueGroup K) :
    S.logDerivXPow (∑ i, (w i : ℝ) * γ i) = ∑ i, (w i : Ω) * S.logDerivXPow (γ i) := by
  haveI : CharZero k := hS.std.1.1
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hF : F.IsMonomialFrame := hS.std.2
  have hsum : (∑ i, (w i : ℝ) * γ i) = ((∑ i, w i • (⟨γ i, hγ i⟩ : divisibleValueGroup K) : divisibleValueGroup K) : ℝ) := by
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, Rat.smul_def]
  have := map_sum (S.logDerivXPowHom hF hxK) (fun i => w i • (⟨γ i, hγ i⟩ : divisibleValueGroup K)) Finset.univ
  simp only [map_rat_smul, Rat.smul_def] at this
  rw [hsum]
  exact this

theorem derivationDecomposition_of_dfree (hS : IsStandardDenseData S) (hL1 : S.IsInfiniteBreadthBlock) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (hB : TowerFieldsBasicFacts K F) (hOC : ExistsChartWithRequirements K F) (hD1 : ValueGroupAndRankBounds K F) (C : ℝ) (zd : BlockData Ω S.trdeg) :
    S.DerivationDecomposition C zd := by
  intro hCB hzd
  haveI : CharZero k := hS.std.1.1
  have hF : F.IsMonomialFrame := hS.std.2
  have hT := hS.maxThick.1
  have hRfc := hS.Rf_isChart
  have hzd' : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  have hbase := isBaseField_L_of_isTower hF hT S.tower.numBlocks
  have hLJKa : S.towerTopField ≤ algClosureInCompletion K := hbase.2.2
  have hL0LJ : frameFieldAlgClosure F ≤ S.towerTopField := hbase.2.1
  have hxLJ : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ S.towerTopField := fun γ hγ => hL0LJ (hB.1 γ hγ)
  have hxK : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ algClosureInCompletion K := fun γ hγ => hLJKa (hxLJ γ hγ)
  have hzK : ∀ l, S.denseBlock l ∈ algClosureInCompletion K := fun l => field_le_ka (hS.z_mem l)
  have hζK : ∀ l, S.denseCoordinate zd l ∈ algClosureInCompletion K := fun l =>
    div_mem (sub_mem (hzK l) (hLJKa (hzd' l).1)) (hxK _ (hzd' l).2.1)
  obtain ⟨c, hc, hz⟩ := exists_chart_lastBlockData_eq S hS hOC hB hD1 hzd
  have TZ := basisDerivationKillingDenseCoords_extends_theta_kills_zeta S hS hL1 hL10 hL15 hB hc hz
  have DZ := dzf_kills_towerTopField_dual_z S hS hL1 hL10 hL15 hB hc hz
  have hflat := Df_eq_sum_f_mul_theta S hS hL10 hL15 hB hLJKa

  have hdzζ : ∀ q l, S.partialDenseFn q (S.denseCoordinate zd l) = if l = q then F.valuePow (-zd.radius l) else 0 := by
    intro q l
    have hrho := (hzd' l).2.1
    have e : S.denseCoordinate zd l = F.valuePow (-zd.radius l) * (S.denseBlock l - zd.center l) := by
      show (S.denseBlock l - zd.center l) / F.valuePow (zd.radius l) = _
      rw [Curves.Local.NormalModule.xpow_neg_of_mem_divisibleValueGroup hF hrho, div_eq_mul_inv, mul_comm]
    have h1 : derivationToFun (S.partialDense q) (F.valuePow (-zd.radius l)) = 0 := (DZ q).1 ⟨_, hxLJ _ (neg_mem hrho)⟩
    have h2 : derivationToFun (S.partialDense q) (zd.center l) = 0 := (DZ q).1 ⟨_, (hzd' l).1⟩
    have h3 : derivationToFun (S.partialDense q) (S.denseBlock l) = if l = q then 1 else 0 := (DZ q).2.1 l
    unfold partialDenseFn
    rw [e, derivationToFun_mul _ (hxK _ (neg_mem hrho)) (sub_mem (hzK l) (hLJKa (hzd' l).1)),
      derivationToFun_sub _ (hzK l) (hLJKa (hzd' l).1), h1, h2, h3]
    split_ifs <;> ring

  have h1 : ∀ a : algClosureInCompletion K, S.derivationFn a = ∑ e : S.FlatCoordIndex, S.coeff e * derivationToFun (S.basisDerivationKillingDenseCoords zd e) a +
      ∑ l : Fin S.trdeg, S.derivationFn (S.denseCoordinate zd l) * (F.valuePow (zd.radius l) * S.partialDenseFn l a) := by
    let D2 : Derivation k (algClosureInCompletion K) Ω := ∑ e : S.FlatCoordIndex, S.coeff e • derivationRestrictToField (S.basisDerivationKillingDenseCoords zd e) le_rfl +
      ∑ l : Fin S.trdeg, (S.derivationFn (S.denseCoordinate zd l) * F.valuePow (zd.radius l)) • derivationRestrictToField (S.partialDense l) le_rfl
    have hD2 : ∀ x : algClosureInCompletion K, D2 x = ∑ e : S.FlatCoordIndex, S.coeff e * derivationToFun (S.basisDerivationKillingDenseCoords zd e) x +
        ∑ l : Fin S.trdeg, S.derivationFn (S.denseCoordinate zd l) * (F.valuePow (zd.radius l) * S.partialDenseFn l x) := fun x => by
      simp only [D2, Derivation.add_apply, Curves.Local.NormalModule.derivation_finset_sum_apply, Derivation.smul_apply, derivationRestrict_apply,
        smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold partialDenseFn; ring
    have hLJagree : ∀ x : algClosureInCompletion K, (x : Ω) ∈ S.towerTopField → derivationRestrictToField S.derivation le_rfl x = D2 x := by
      intro x hx
      rw [hD2, derivationRestrict_apply]
      have e1 : ∀ e, derivationToFun (S.basisDerivationKillingDenseCoords zd e) x = derivationToFun (S.basisDerivation e) x := fun e =>
        ((TZ e).1 ⟨x, hx⟩).trans (derivationToFun_of_mem _ hx).symm
      have e2 : ∀ l, S.partialDenseFn l x = 0 := fun l => (DZ l).1 ⟨x, hx⟩
      simp only [e1, e2, mul_zero, Finset.sum_const_zero, add_zero]
      exact hflat ⟨x, hx⟩
    have hζagree : ∀ l, derivationRestrictToField S.derivation le_rfl ⟨S.denseCoordinate zd l, hζK l⟩ = D2 ⟨S.denseCoordinate zd l, hζK l⟩ := by
      intro l
      rw [hD2, derivationRestrict_apply]
      have e1 : ∀ e, derivationToFun (S.basisDerivationKillingDenseCoords zd e) (S.denseCoordinate zd l) = 0 := fun e => (TZ e).2 l
      simp only [e1, mul_zero, Finset.sum_const_zero, zero_add, hdzζ]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [xpow_mul_xpow_neg hF (hzd' l).2.1, mul_one]; rfl
    have heq := derivation_Ka_ext_of_agree_towerTopField_z S hS hL1 hLJKa hzK (derivationRestrictToField S.derivation le_rfl) D2 hLJagree
      (fun l x hx => by
        have hxz : x = ⟨zd.center l, hLJKa (hzd' l).1⟩ +
            ⟨F.valuePow (zd.radius l), hxK _ (hzd' l).2.1⟩ * ⟨S.denseCoordinate zd l, hζK l⟩ := by
          apply Subtype.ext; rw [hx]; exact S.denseBlock_eq_centre_add_xpow_mul hF hzd l
        rw [hxz, map_add, map_add, Derivation.leibniz, Derivation.leibniz,
          hLJagree ⟨zd.center l, hLJKa (hzd' l).1⟩ (hzd' l).1,
          hLJagree ⟨F.valuePow (zd.radius l), hxK _ (hzd' l).2.1⟩ (hxLJ _ (hzd' l).2.1), hζagree l])
    intro a
    have := congrArg (fun D : Derivation k (algClosureInCompletion K) Ω => D a) heq
    simp only [derivationRestrict_apply] at this
    rw [← hD2 a]; exact this

  have h2 : ∀ l, S.derivationFn (S.denseCoordinate zd l) = F.valuePow (-zd.radius l) * S.derivationOfDenseDifference zd l - S.logDerivativeOfMonomial zd l * S.denseCoordinate zd l := by
    intro l
    have hrho := (hzd' l).2.1
    have hx0 := hF.valuePow_ne_zero _ hrho
    have haK := hLJKa (hzd' l).1
    have hxρK := hxK _ hrho
    have hxnK := hxK _ (neg_mem hrho)
    have e : S.denseCoordinate zd l = F.valuePow (-zd.radius l) * (S.denseBlock l - zd.center l) := by
      show (S.denseBlock l - zd.center l) / F.valuePow (zd.radius l) = _
      rw [Curves.Local.NormalModule.xpow_neg_of_mem_divisibleValueGroup hF hrho, div_eq_mul_inv, mul_comm]
    have hga : S.derivationFn (S.denseBlock l) - S.derivationFn (zd.center l) = S.derivationOfDenseDifference zd l := by
      rw [hflat ⟨_, (hzd' l).1⟩]; unfold derivationOfDenseDifference denseCoeff; rfl
    have hinv : S.derivationFn (F.valuePow (-zd.radius l)) = -(F.valuePow (-zd.radius l) * S.logDerivativeOfMonomial zd l) := by
      have h1 : F.valuePow (-zd.radius l) * F.valuePow (zd.radius l) = 1 := xpow_neg_mul_xpow hF hrho
      have h2 := derivationToFun_mul S.derivation hxnK hxρK
      rw [h1] at h2
      have h3 : derivationToFun S.derivation (1 : Ω) = 0 := by
        rw [derivationToFun_of_mem _ (algClosureInCompletion K).one_mem]
        have : (⟨1, (algClosureInCompletion K).one_mem⟩ : algClosureInCompletion K) = 1 := rfl
        rw [this, Derivation.map_one_eq_zero]; simp
      rw [h3] at h2
      unfold logDerivativeOfMonomial derivationFn
      field_simp
      linear_combination -h2
    unfold derivationFn at hga hinv ⊢
    rw [e, derivationToFun_mul _ hxnK (sub_mem (hzK l) haK), derivationToFun_sub _ (hzK l) haK, hga, hinv]
    ring

  have hlog : ∀ l, S.logDerivativeOfMonomial zd l = S.logDerivXPow (zd.radius l) := fun l => rfl
  have hxgq : ∀ i, addValReal (F.valueCoord i) ∈ divisibleValueGroup K := fun i =>
    Submodule.subset_span ⟨F.valueCoord i, ⟨hF.valueCoord_mem i, hF.valueCoord_ne_zero i⟩, rfl⟩
  have hlogx : ∀ i, S.logDerivXPow (addValReal (F.valueCoord i)) = S.frameLogDerivative i := fun i => by
    unfold logDerivXPow frameLogDerivative; rw [hF.valuePow_valueCoord i]
  have h3 : ∀ l (cq : Fin F.valueRank → ℚ), zd.radius l = ∑ i, (cq i : ℝ) * addValReal (F.valueCoord i) →
      S.logDerivativeOfMonomial zd l = ∑ i, (cq i : Ω) * S.frameLogDerivative i := by
    intro l cq hρ
    rw [hlog, hρ, logDerivXPow_rat_combination S hS hxK cq _ hxgq]
    simp only [hlogx]
  have hcq : ∀ l, ∃ cq : Fin F.valueRank → ℚ, zd.radius l = ∑ i, (cq i : ℝ) * addValReal (F.valueCoord i) := by
    intro l
    obtain ⟨cq, hcq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hF.valueCoord_span _ (hzd' l).2.1)
    refine ⟨cq, ?_⟩
    rw [← hcq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.smul_def]
  have h4 : ∀ l, ∃ w : Fin F.valueRank → ℚ, S.logDerivativeOfMonomial zd l = ∑ i, (w i : Ω) * S.coeff (.inl i) := by
    intro l
    have hle : Submodule.span ℚ (Set.range fun i => addValReal (F.valueCoord i)) ≤
        Submodule.span ℚ (Set.range S.flatChart.exponent) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      have hlat : addValReal (F.valueCoord i) ∈ S.flatChart.lattice := hRfc.isBaseChart.addValReal_valueCoord_mem_lattice i
      exact (AddSubgroup.closure_le (Submodule.span ℚ (Set.range S.flatChart.exponent)).toAddSubgroup).2
        (fun x hx => Submodule.subset_span hx) hlat
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hle (hF.valueCoord_span _ (hzd' l).2.1))
    refine ⟨w, ?_⟩
    have hρ : zd.radius l = ∑ i, (w i : ℝ) * S.flatChart.exponent i := by
      rw [← hw]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Rat.smul_def]
    rw [hlog, hρ, logDerivXPow_rat_combination S hS hxK w _ hRfc.isBaseChart.exponent_mem]
    rfl

  have hq : ∀ q : ℚ, (0 : EReal) ≤ addVal ((q : ℚ) : Ω) := by
    intro q
    by_cases hq0 : q = 0
    · rw [hq0, Rat.cast_zero, nu_zero]; exact le_top
    have : ((q : ℚ) : Ω) = algebraMap k Ω ((q : ℚ) : k) := (map_ratCast (algebraMap k Ω) q).symm
    rw [this]
    apply nu_nonneg_of_norm_le_one
    rw [hS.std.1.2.2.norm_algebraMap_eq_one _ (by exact_mod_cast hq0)]
  have hqmul : ∀ (q : ℚ) (x : Ω), addVal x ≤ addVal ((q : Ω) * x) := by
    intro q x
    rw [nu_mul]
    calc addVal x = 0 + addVal x := (zero_add _).symm
      _ ≤ addVal ((q : ℚ) : Ω) + addVal x := add_le_add_left (hq q) _
  refine ⟨h1, h2, h3, h4, fun l => ?_, fun l => ?_, fun hL0 l => ?_⟩
  · obtain ⟨cq, hρ⟩ := hcq l
    rw [h3 l cq hρ]
    refine le_nu_sum _ _ _ fun i _ => le_trans ?_ (hqmul (cq i) _)
    exact inf_le_left.trans (iInf_le _ i)
  · obtain ⟨w, hw⟩ := h4 l
    rw [hw]
    refine le_nu_sum _ _ _ fun i _ => le_trans ?_ (hqmul (w i) _)
    exact hCB.2.2 _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨.inl (.inl i), rfl⟩))
  · obtain ⟨cq, hρ⟩ := hcq l
    rw [h3 l cq hρ]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : S.frameLogDerivative i = 0 := by
      unfold frameLogDerivative
      rw [hL0 _ (by rw [← hF.valuePow_valueCoord i]; exact hB.1 _ (hxgq i)), zero_div]
    rw [this, mul_zero]

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section DataSec

variable {S : DenseBlockData F} {c : TowerChart F S.towerSnocDense}

theorem f_mem_Ka_of_ctx (X : DenseChartContext S c) (e : S.FlatCoordIndex) : S.coeff e ∈ algClosureInCompletion K := by
  rcases e with i | j | p
  · show S.derivationFn (S.flatChart.monomial i) / S.flatChart.monomial i ∈ algClosureInCompletion K
    exact div_mem (S.derivationFn_mem_ka _)
      (X.towerTopField_le_Ka (X.xpow_mem_towerTopField (X.standing.Rf_isChart.isBaseChart.exponent_mem i)))
  · exact S.derivationFn_mem_ka _
  · exact S.derivationFn_mem_ka _

theorem dzf_sub_sum_theta_mul (X : DenseChartContext S c) {zd : BlockData Ω S.trdeg} (hzd : S.IsValidDenseData zd)
    (hq : ∀ q : Fin S.trdeg, ∀ a : S.towerTopField, S.partialDenseFn q a = 0)
    (q i : Fin S.trdeg) {A : Ω} (B : S.FlatCoordIndex → Ω) (hA : A ∈ algClosureInCompletion K) (hB : ∀ e, B e ∈ algClosureInCompletion K) :
    S.partialDenseFn q (A - ∑ e : S.FlatCoordIndex, derivationToFun (S.basisDerivation e) (zd.center i) * B e) =
      S.partialDenseFn q A - ∑ e : S.FlatCoordIndex, derivationToFun (S.basisDerivation e) (zd.center i) * S.partialDenseFn q (B e) := by
  have hθ : ∀ e, derivationToFun (S.basisDerivation e) (zd.center i) ∈ algClosureInCompletion K := fun e => X.towerTopField_le_Ka (derivationToFun_mem _ _)
  unfold partialDenseFn
  rw [derivationToFun_sub _ hA (sum_mem fun e _ => mul_mem (hθ e) (hB e)),
    derivationToFun_sum _ _ _ (fun e _ => mul_mem (hθ e) (hB e))]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [derivationToFun_mul_of_eq_zero _ (hθ e) (hB e) (hq q ⟨_, derivationToFun_mem _ _⟩)]

theorem xpow_mul_sub_sum_theta_mem_R (X : DenseChartContext S c) {C Ca σ : ℝ} {zd : BlockData Ω S.trdeg} (hCg : C ∈ divisibleValueGroup K)
    (hσg : σ ∈ divisibleValueGroup K) (hCa : Ca = 0 ∨ Ca = C)
    (hxC : F.valuePow C ∈ c.stageRing S.towerSnocDense.numBlocks) (hxσ : F.valuePow σ ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hθa : ∀ (e : S.FlatCoordIndex) (l : Fin S.trdeg), F.valuePow (σ + Ca) * derivationToFun (S.basisDerivation e) (zd.center l) ∈ c.stageRing S.towerSnocDense.numBlocks)
    (i : Fin S.trdeg) {A : Ω} (B : S.FlatCoordIndex → Ω) (hA : F.valuePow C * A ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hB : ∀ e, F.valuePow C * B e ∈ c.stageRing S.towerSnocDense.numBlocks) :
    F.valuePow (2 * C + σ) * (A - ∑ e : S.FlatCoordIndex, derivationToFun (S.basisDerivation e) (zd.center i) * B e) ∈ c.stageRing S.towerSnocDense.numBlocks := by
  have hF := X.isMonomialFrame
  have hCag : Ca ∈ divisibleValueGroup K := by rcases hCa with h | h <;> rw [h]; exacts [zero_mem _, hCg]
  have hxCCa : F.valuePow (C - Ca) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    rcases hCa with h | h <;> rw [h]
    · rw [sub_zero]; exact hxC
    · rw [sub_self, xpow_zero_eq_one hF]; exact one_mem _
  have hxCσ : F.valuePow (C + σ) ∈ c.stageRing S.towerSnocDense.numBlocks := by rw [xpow_add_of_mem_divisibleValueGroup hF hCg hσg]; exact mul_mem hxC hxσ
  have t1 : F.valuePow (2 * C + σ) * A ∈ c.stageRing S.towerSnocDense.numBlocks :=
    xpow_mul_mem_of_eq hF (by ring) (xpow_add_mul_mem_of_xpow_mem hF hCg (add_mem hCg hσg) hA hxCσ)
  have t2 : ∀ e, F.valuePow (2 * C + σ) * (derivationToFun (S.basisDerivation e) (zd.center i) * B e) ∈ c.stageRing S.towerSnocDense.numBlocks := fun e =>
    xpow_mul_mem_of_eq hF (by ring) (xpow_add_mul_mem_of_xpow_mem hF (add_mem (add_mem hσg hCag) hCg) (sub_mem hCg hCag)
      (xpow_add_mul_mul_mem hF (add_mem hσg hCag) hCg (hθa e i) (hB e)) hxCCa)
  rw [mul_sub, Finset.mul_sum]
  exact sub_mem t1 (sum_mem fun e _ => t2 e)

theorem approxConnectionMatrixBounds_derivative_and_evaluation_of_dfree (S : DenseBlockData F) (hS : IsStandardDenseData S) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hLAT : ChartLatticeComparison K F) (hmon : BaseMonomialMembership K F)
    (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) (hL3 : S.AdmissibleChartFrames C Ca zd c)
    (hCB : S.IsCoeffBound C) (hCa : Ca = 0 ∨ Ca = C) (hadm : S.IsAdmissibleChart C Ca zd c) :
    (∀ i q, S.partialDenseFn q (S.derivationOfDenseDifference zd i) = S.approxConnectionEntry zd i q) ∧
    (∀ i q, S.InXPowMulChart c (-(2 * C + S.thickExponentDefect c)) (S.approxConnectionEntry zd i q)) ∧
    ∀ Cev : ℝ, Cev ∈ c.lattice → 0 ≤ Cev → (∀ i q, F.valuePow Cev * S.approxConnectionEntry zd i q ∈ c.stageRing S.towerSnocDense.numBlocks) →
      ∀ i q, S.InXPowMulChart c (S.minDenseExponent zd - 2 * C - S.thickExponentDefect c) (S.approxConnectionEntry zd i q - S.denseEval zd Cev (S.approxConnectionEntry zd i q)) := by
  have X : DenseChartContext S c := ⟨hS, hL1, hadm.isChart, hTAY, hEV, hL7, hB⟩
  have hz := hadm.lastBlockData_eq
  have hF := X.isMonomialFrame
  have hb := X.isBase
  have L3 := hL3 hCB hCa hadm
  have hzd : S.IsValidDenseData zd := hz ▸ ((TowerChart.isChart_snoc_iff c).1 X.isChart).2.1
  have hCg : C ∈ divisibleValueGroup K := hCB.1
  have hClat : C ∈ c.lattice :=
    chart_mem_lat_of_mem_closure c ((hmon c.toBaseChart hb C hCg).1.1 (chart_R_zero_eq_base c ▸ hadm.xpow_bound_mem))
  have hrc : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 X.isChart).1
  have hσlat : S.thickExponentDefect c ∈ c.lattice :=
    sum_mem fun p _ => sub_mem (X.isChart.radius_mem_lattice _) (hadm.flatChart_lat_le (hS.Rf_isChart.radius_mem_lattice p))
  have hσg := X.mem_divisibleValueGroup_of_mem_Lat hσlat
  have LAT := hLAT S.tower hS.maxThick.1 hS.maxThick.2.1 S.flatChart c.restrict hS.Rf_isChart hrc hadm.flatChart_u_mem
    hadm.flatChart_lat_le hadm.flatChart_kap_le
  have hxσ : F.valuePow (S.thickExponentDefect c) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    have := LAT.2.2.2.1
    rw [TowerChart.restrict_R_of_le c S.tower.numBlocks le_rfl] at this
    exact X.R_le_R_snoc this
  have hxC : F.valuePow C ∈ c.stageRing S.towerSnocDense.numBlocks := X.R_zero_le_R_snoc hadm.xpow_bound_mem
  have hθa : ∀ (e : S.FlatCoordIndex) (l : Fin S.trdeg),
      F.valuePow (S.thickExponentDefect c + Ca) * derivationToFun (S.basisDerivation e) (zd.center l) ∈ c.stageRing S.towerSnocDense.numBlocks := fun e l => by
    have := L3.1.2.2.2 e l
    rw [TowerChart.restrict_R_of_le c S.tower.numBlocks le_rfl] at this
    exact X.R_le_R_snoc this
  have hq : ∀ q : Fin S.trdeg, ∀ a : S.towerTopField, S.partialDenseFn q a = 0 := fun q => (L3.2.2 q).1
  have hFF := hadm.xpow_mul_coeffDerivative_mem

  have h1 : ∀ i q, S.partialDenseFn q (S.derivationOfDenseDifference zd i) = S.approxConnectionEntry zd i q := by
    intro i q
    have e : S.derivationOfDenseDifference zd i = S.denseCoeff i - ∑ e : S.FlatCoordIndex, derivationToFun (S.basisDerivation e) (zd.center i) * S.coeff e := by
      unfold derivationOfDenseDifference; congr 1; exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    rw [e, dzf_sub_sum_theta_mul X hzd hq q i (A := S.denseCoeff i) S.coeff (S.derivationFn_mem_ka (S.denseBlock i)) (f_mem_Ka_of_ctx X)]
    rfl

  have h3a : ∀ i q, F.valuePow (2 * C + S.thickExponentDefect c) * S.approxConnectionEntry zd i q ∈ c.stageRing S.towerSnocDense.numBlocks := fun i q =>
    xpow_mul_sub_sum_theta_mem_R X hCg hσg hCa hxC hxσ hθa i (fun e => S.partialDenseFn q (S.coeff e))
      (hFF _ (partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inr i) q)) (fun e => hFF _ (partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inl e) q))
  have h2Clat : 2 * C + S.thickExponentDefect c ∈ c.lattice := by
    have : (2 : ℝ) * C + S.thickExponentDefect c = C + C + S.thickExponentDefect c := by ring
    rw [this]; exact add_mem (add_mem hClat hClat) hσlat
  refine ⟨h1, fun i q => by unfold InXPowMulChart; rw [neg_neg]; exact h3a i q, ?_⟩

  intro Cev hCev _ hBa i q
  have hN : S.minDenseExponent zd - 2 * C - S.thickExponentDefect c ∈ c.lattice := by
    have : S.minDenseExponent zd - 2 * C - S.thickExponentDefect c = S.minDenseExponent zd - (2 * C + S.thickExponentDefect c) := by ring
    rw [this]; exact sub_mem hadm.minDenseExponent_mem_lat h2Clat
  have hBrx : IsLaurentMultiple c S.towerSnocDense.numBlocks (S.approxConnectionEntry zd i q) := ⟨_, h2Clat, h3a i q⟩
  have hBLz : S.approxConnectionEntry zd i q ∈ S.denseTopField := X.mem_Lz_of_isLaurentMultiple hBrx
  have hd : ∀ q', F.valuePow (-(S.minDenseExponent zd - 2 * C - S.thickExponentDefect c)) *
      ((S.partialDenseCoordinate c q' ⟨S.approxConnectionEntry zd i q, hBLz⟩ : S.denseTopField) : Ω) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    intro q'
    rw [(L3.2.2 q').2.2 ⟨_, hBLz⟩]
    show F.valuePow _ * (F.valuePow (zd.radius q') * S.partialDenseFn q' (S.approxConnectionEntry zd i q)) ∈ _
    have eB : S.partialDenseFn q' (S.approxConnectionEntry zd i q) = S.partialDenseFn q' (S.partialDenseFn q (S.denseCoeff i)) -
        ∑ e : S.FlatCoordIndex, derivationToFun (S.basisDerivation e) (zd.center i) * S.partialDenseFn q' (S.partialDenseFn q (S.coeff e)) :=
      dzf_sub_sum_theta_mul X hzd hq q' i (fun e => S.partialDenseFn q (S.coeff e)) (S.partialDenseFn_mem_ka _ _) (fun e => S.partialDenseFn_mem_ka _ _)
    rw [eB]
    have hm := xpow_mul_sub_sum_theta_mem_R X hCg hσg hCa hxC hxσ hθa i (fun e => S.partialDenseFn q' (S.partialDenseFn q (S.coeff e)))
      (hFF _ (partialDenseFn_partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inr i) q q')) (fun e => hFF _ (partialDenseFn_partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inl e) q q'))
    have hρd : F.valuePow (zd.radius q' - S.minDenseExponent zd) ∈ c.stageRing S.towerSnocDense.numBlocks := X.R_zero_le_R_snoc (hadm.xpow_exponent_sub_min_mem q')
    have hρg : zd.radius q' ∈ divisibleValueGroup K := (hzd q').2.1
    have hmg : S.minDenseExponent zd ∈ divisibleValueGroup K := X.mem_divisibleValueGroup_of_mem_Lat hadm.minDenseExponent_mem_lat
    have := mul_mem hρd hm
    rw [xpow_mul_xpow_mul_assoc hF (sub_mem hρg hmg) (X.mem_divisibleValueGroup_of_mem_Lat h2Clat)] at this
    rw [xpow_mul_xpow_mul_assoc hF (neg_mem (X.mem_divisibleValueGroup_of_mem_Lat hN)) hρg]
    exact xpow_mul_mem_of_eq hF (by ring) this
  have hT := X.taylor_bound hN ⟨_, hBLz⟩ (IsLaurentMultiple.mem_Rx c hF hb hBrx) hd
  have e := X.evalLevel_eq_denseEval hCev (hBa i q)
  rw [hz] at e
  unfold InXPowMulChart
  rw [← e]
  exact hT

theorem extendedBasisDerivation_mem_boundedDerivations_and_extends (S : DenseBlockData F) (hS : IsStandardDenseData S) (hL15 : MaxThickTowerDerivationStructure K F) (e : S.FlatCoordIndex) :
    S.extendedBasisDerivation e ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, S.extendedBasisDerivation e a = ((S.basisDerivation e a : S.towerTopField) : Ω) := by
  obtain ⟨θ, hθ, -⟩ := (hL15.2.2.1 S.tower hS.maxThick).1 ((Algebra.linearMap S.towerTopField Ω).compDer (S.basisDerivation e))
  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, θ a = ((S.basisDerivation e a : S.towerTopField) : Ω) :=
    ⟨θ, hθ.1, fun a => hθ.2 a⟩
  unfold extendedBasisDerivation
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem nu_Ba_sub_B_lower_bound (S : DenseBlockData F) (hS : IsStandardDenseData S) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (C : ℝ) (zd : BlockData Ω S.trdeg) (hCB : S.IsCoeffBound C) (hzd : S.IsValidDenseData zd) (hc2 : 0 < S.trdeg)
    (i q : Fin S.trdeg) :
    ((S.minDenseExponent zd : ℝ) : EReal) - S.flatChart.totalGap - ((C : ℝ) : EReal) ≤ addVal (S.approxConnectionEntry zd i q - S.connectionEntry i q) := by
  have hzd : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  have hTh : S.tower.IsThick F := hS.maxThick.2.1
  set η0 := ∑ p, ((S.tower.breadthAt F p).toReal - S.flatChart.radius p) with hη0
  have heta : S.flatChart.totalGap = ((η0 : ℝ) : EReal) := chart_eta_eq_sum_of_thick hTh S.flatChart
  have hphi : ∀ e, ((-η0 : ℝ) : EReal) ≤ derivationOrder (S.extendedBasisDerivation e) := by
    intro e
    have h1 := (hL15.2.2.1 S.tower hS.maxThick).2 (S.extendedBasisDerivation e) (extendedBasisDerivation_mem_boundedDerivations_and_extends S hS hL15 e).1
    have h2 := hL14.2.1 S.tower hS.maxThick.1 hTh S.flatChart hS.Rf_isChart e
    rw [h1]
    have : (fun a : S.towerTopField => S.extendedBasisDerivation e a) = (fun a : S.towerTopField => ((S.flatChart.basisDerivation e a : S.towerTopField) : Ω)) :=
      funext fun a => (extendedBasisDerivation_mem_boundedDerivations_and_extends S hS hL15 e).2 a
    rw [this, EReal.coe_neg, ← heta]; exact h2
  have e1 : S.approxConnectionEntry zd i q - S.connectionEntry i q = ∑ e : S.FlatCoordIndex,
      S.extendedBasisDerivation e (S.denseBlock i - zd.center i) * S.partialDenseFn q (S.coeff e) := by
    unfold approxConnectionEntry connectionEntry
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have ha : S.extendedBasisDerivation e (zd.center i) = derivationToFun (S.basisDerivation e) (zd.center i) := by
      rw [(extendedBasisDerivation_mem_boundedDerivations_and_extends S hS hL15 e).2 ⟨_, (hzd i).1⟩]; exact (derivationToFun_of_mem _ _).symm
    rw [map_sub, ha]; ring
  rw [e1]
  have hrm : S.minDenseExponent zd ≤ zd.radius i := by
    unfold minDenseExponent; rw [dif_pos hc2]; exact Finset.inf'_le _ (Finset.mem_univ i)
  have hlhs : ((S.minDenseExponent zd : ℝ) : EReal) - S.flatChart.totalGap - ((C : ℝ) : EReal) =
      ((S.minDenseExponent zd - η0 - C : ℝ) : EReal) := by
    rw [heta, ← EReal.coe_sub, ← EReal.coe_sub]
  rw [hlhs]
  apply le_nu_sum
  intro e _
  rw [nu_mul]
  by_cases h0 : S.denseBlock i - zd.center i = 0
  · rw [h0, map_zero, nu_zero, EReal.top_add_of_ne_bot (nu_ne_bot _)]; exact le_top
  have hdf : ((-C : ℝ) : EReal) ≤ addVal (S.partialDenseFn q (S.coeff e)) := hCB.2.2 _ (partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inl e) q)
  have := ereal_sub_lt_of_lt_of_add_le (addVal (S.denseBlock i - zd.center i)) (derivationOrder (S.extendedBasisDerivation e)) (addVal (S.extendedBasisDerivation e (S.denseBlock i - zd.center i)))
    (addVal (S.partialDenseFn q (S.coeff e))) (zd.radius i) (S.minDenseExponent zd) η0 C (hzd i).2.2 (hphi e)
    (by rw [add_comm]; exact phi_add_nu_le_nu _ h0) hdf hrm
  exact this.2.le

theorem approxConnectionMatrixBounds_of_dfree (S : DenseBlockData F) (hS : IsStandardDenseData S) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hLAT : ChartLatticeComparison K F) (hmon : BaseMonomialMembership K F)
    (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) (hL3 : S.AdmissibleChartFrames C Ca zd c) :
    S.ApproxConnectionMatrixBounds C Ca zd c := by
  intro hCB hCa hadm
  have h := approxConnectionMatrixBounds_derivative_and_evaluation_of_dfree S hS hL1 hTAY hEV hL7 hB hLAT hmon C Ca zd c hL3 hCB hCa hadm
  have hzd : S.IsValidDenseData zd := hadm.lastBlockData_eq ▸ ((TowerChart.isChart_snoc_iff c).1 hadm.isChart).2.1
  exact ⟨h.1, fun i q => nu_Ba_sub_B_lower_bound S hS hL14 hL15 C zd hCB hzd hL1.1.1 i q, h.2.1, h.2.2⟩

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section DataSec

variable (S : DenseBlockData F)

theorem coeffEvApproximation_of_dfree (hS : IsStandardDenseData S) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hmon : BaseMonomialMembership K F) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : S.CoeffEvApproximation C Ca zd c := by
  intro hCB hadm
  have X : DenseChartContext S c := ⟨hS, hL1, hadm.isChart, hTAY, hEV, hL7, hB⟩
  have hz := hadm.lastBlockData_eq
  have hF := X.isMonomialFrame
  have hb := X.isBase
  have hCg : C ∈ divisibleValueGroup K := hCB.1
  have hClat : C ∈ c.lattice :=
    chart_mem_lat_of_mem_closure c ((hmon c.toBaseChart hb C hCg).1.1 (chart_R_zero_eq_base c ▸ hadm.xpow_bound_mem))
  have hN : S.minDenseExponent zd - C ∈ c.lattice := sub_mem hadm.minDenseExponent_mem_lat hClat
  have hNg := X.mem_divisibleValueGroup_of_mem_Lat hN
  have DZ := dzf_kills_towerTopField_dual_z S hS hL1 hL10 hL15 hB hadm.isChart hz
  have hzd : S.IsValidDenseData zd := hz ▸ ((TowerChart.isChart_snoc_iff c).1 X.isChart).2.1
  have hzd' : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  intro e
  have hfR : F.valuePow C * S.coeff e ∈ c.stageRing S.towerSnocDense.numBlocks :=
    hadm.xpow_mul_coeffDerivative_mem _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨.inl e, rfl⟩))
  have hfrx : IsLaurentMultiple c S.towerSnocDense.numBlocks (S.coeff e) := ⟨C, hClat, hfR⟩
  have hfLz : S.coeff e ∈ S.denseTopField := X.mem_Lz_of_isLaurentMultiple hfrx
  have hT := X.taylor_bound hN ⟨S.coeff e, hfLz⟩ (IsLaurentMultiple.mem_Rx c hF hb hfrx) fun q => by
    rw [(DZ q).2.2 ⟨_, hfLz⟩]
    show F.valuePow _ * (F.valuePow (zd.radius q) * S.partialDenseFn q (S.coeff e)) ∈ _
    have h1 : F.valuePow C * S.partialDenseFn q (S.coeff e) ∈ c.stageRing S.towerSnocDense.numBlocks := hadm.xpow_mul_coeffDerivative_mem _ (partialDenseFn_allCoeffs_mem_coeffDerivativeSet S (.inl e) q)
    have h2 : F.valuePow (zd.radius q - S.minDenseExponent zd) ∈ c.stageRing S.towerSnocDense.numBlocks := X.R_zero_le_R_snoc (hadm.xpow_exponent_sub_min_mem q)
    have := mul_mem h2 h1
    rw [xpow_mul_xpow_mul_assoc hF (sub_mem (hzd' q).2.1 (X.mem_divisibleValueGroup_of_mem_Lat hadm.minDenseExponent_mem_lat)) hCg] at this
    rw [xpow_mul_xpow_mul_assoc hF (neg_mem hNg) (hzd' q).2.1]
    exact xpow_mul_mem_of_eq hF (by ring) this
  have hev : c.evalLevel S.tower.numBlocks (S.coeff e) = S.denseEval zd C (S.coeff e) := by
    rw [X.evalLevel_eq_denseEval hClat hfR, hz]
  have hT' : F.valuePow (-(S.minDenseExponent zd - C)) * (S.coeff e - S.denseEval zd C (S.coeff e)) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    rw [← hev]; exact hT
  exact ⟨hT', le_nu_of_norm_xpow_neg_mul_le_one hF hNg (X.norm_le_one_of_mem_R le_rfl hT')⟩

end DataSec

section DataSec

variable (S : DenseBlockData F)

theorem dhatGrowthBounds_of_dfree (hS : IsStandardDenseData S) (hL1 : S.IsInfiniteBreadthBlock) (hTAY : ChartTaylorEstimate K F) (hEV : ChartEvaluationProperties K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hB : TowerFieldsBasicFacts K F) (hmon : BaseMonomialMembership K F) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F)
    (hL15 : MaxThickTowerDerivationStructure K F) (hLAT : ChartLatticeComparison K F) (C : ℝ) (zd : BlockData Ω S.trdeg) : S.DhatGrowthBounds C zd := by
  intro hCB
  have hF : F.IsMonomialFrame := hS.std.2
  have hT := hS.maxThick.1
  have hTh := hS.maxThick.2.1
  have hRfc := hS.Rf_isChart
  have hbase := isBaseField_L_of_isTower hF hT S.tower.numBlocks
  have hLJKa : S.towerTopField ≤ algClosureInCompletion K := hbase.2.2
  have hflat := Df_eq_sum_f_mul_theta S hS hL10 hL15 hB hLJKa
  have heta : S.flatChart.totalGap = ((∑ p, ((S.tower.breadthAt F p).toReal - S.flatChart.radius p) : ℝ) : EReal) := chart_eta_eq_sum_of_thick hTh S.flatChart
  obtain ⟨η0, hη0⟩ : ∃ η0 : ℝ, η0 = ∑ p, ((S.tower.breadthAt F p).toReal - S.flatChart.radius p) := ⟨_, rfl⟩
  rw [← hη0] at heta
  have hθphi : ∀ e, ((-η0 : ℝ) : EReal) ≤ derivationOrderOn S.towerTopField (fun h => ((S.basisDerivation e h : S.towerTopField) : Ω)) := by
    intro e
    have := hL14.2.1 S.tower hT hTh S.flatChart hRfc e
    rw [heta, ← EReal.coe_neg] at this; exact this
  have hfC : ∀ e, ((-C : ℝ) : EReal) ≤ addVal (S.coeff e) := fun e =>
    hCB.2.2 _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨.inl e, rfl⟩))
  refine ⟨?_, ?_, ?_⟩
  ·
    obtain ⟨hDD, hext⟩ := extendedDerivation_mem_boundedDerivations_and_eq_on_towerTopField S hS hL15 hLJKa
    have hsum : S.extendedDerivation = ∑ e : S.FlatCoordIndex, S.coeff e • S.extendedBasisDerivation e := by
      obtain ⟨θ, -, huniq⟩ := (hL15.2.2.1 S.tower hS.maxThick).1 (derivationRestrictToField S.derivation hLJKa)
      have e1 := huniq S.extendedDerivation ⟨hDD, fun a => hext a⟩
      have e2 := huniq (∑ e : S.FlatCoordIndex, S.coeff e • S.extendedBasisDerivation e) ⟨Submodule.sum_mem _ fun e _ =>
        Submodule.smul_mem _ _ (extendedBasisDerivation_mem_boundedDerivations_and_extends S hS hL15 e).1, fun a => by
          rw [derivationRestrict_apply, sum_derivation_apply]
          simp only [Derivation.smul_apply, smul_eq_mul, (extendedBasisDerivation_mem_boundedDerivations_and_extends S hS hL15 _).2]
          rw [show derivationToFun S.derivation (a : Ω) = S.derivationFn a from rfl, hflat a]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [derivationToFun_coe]⟩
      exact e1.trans e2.symm
    rw [hsum, heta, sub_eq_add_neg, ← EReal.coe_neg]
    refine le_phi_sum hL15 _ _ _ fun e _ => ?_
    by_cases hf0 : S.coeff e = 0
    · rw [hf0, zero_smul, Curves.Local.NormalModule.phi_zero_eq_top]; exact le_top
    rw [hL15.2.2.2.2.2.2.1 _ _ hf0]
    have h1 := (hL15.2.2.1 S.tower hS.maxThick).2 (S.extendedBasisDerivation e) (extendedBasisDerivation_mem_boundedDerivations_and_extends S hS hL15 e).1
    have h2 : (fun a : S.towerTopField => S.extendedBasisDerivation e a) = (fun a : S.towerTopField => ((S.basisDerivation e a : S.towerTopField) : Ω)) :=
      funext fun a => (extendedBasisDerivation_mem_boundedDerivations_and_extends S hS hL15 e).2 a
    rw [h1, h2]
    exact add_le_add (hfC e) (hθphi e)
  ·
    rintro ⟨Ca, c, -, hadm⟩
    have L5 := coeffEvApproximation_of_dfree S hS hL1 hTAY hEV hL7 hB hmon hL10 hL15 C Ca zd c hCB hadm
    obtain ⟨hDD, hext⟩ := extendedDerivation_mem_boundedDerivations_and_eq_on_towerTopField S hS hL15 hLJKa
    rw [heta, ← EReal.coe_sub]
    refine le_derivationOrderOn_of_forall _ _ fun h hh => ?_
    have hval : S.extendedDerivation h - S.sharpDerivationFn zd C h =
        ∑ e : S.FlatCoordIndex, (S.coeff e - S.denseEval zd C (S.coeff e)) * ((S.basisDerivation e h : S.towerTopField) : Ω) := by
      rw [hext h, hflat h]
      unfold sharpDerivationFn
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [derivationToFun_coe]; ring
    rw [hval]
    refine le_nu_sum _ _ _ fun e _ => ?_
    rw [nu_mul]
    have h1 := (L5 e).2
    have h2 := derivationOrderOn_add_nu_le_nu_apply (fun h => ((S.basisDerivation e h : S.towerTopField) : Ω)) h hh
    have h3 : ((-η0 : ℝ) : EReal) + addVal (h : Ω) ≤ addVal ((S.basisDerivation e h : S.towerTopField) : Ω) :=
      le_trans (add_le_add (hθphi e) le_rfl) h2
    calc (((S.minDenseExponent zd - C - η0 : ℝ) : EReal)) + addVal (h : Ω)
        = ((S.minDenseExponent zd - C : ℝ) : EReal) + (((-η0 : ℝ) : EReal) + addVal (h : Ω)) := by
          rw [← add_assoc, ← EReal.coe_add]; ring_nf
      _ ≤ addVal (S.coeff e - S.denseEval zd C (S.coeff e)) + addVal ((S.basisDerivation e h : S.towerTopField) : Ω) := add_le_add h1 h3
  ·
    intro Ca c hCa hadm
    have X : DenseChartContext S c := ⟨hS, hL1, hadm.isChart, hTAY, hEV, hL7, hB⟩
    have L3 := admissibleChartFrames_of_dfree S hS hL1 hL10 hL14 hL15 hB hLAT hmon C Ca zd c hCB hCa hadm
    have L5 := coeffEvApproximation_of_dfree S hS hL1 hTAY hEV hL7 hB hmon hL10 hL15 C Ca zd c hCB hadm
    have hCg : C ∈ divisibleValueGroup K := hCB.1
    have hclat : S.minDenseExponent zd - C ∈ divisibleValueGroup K :=
      X.mem_divisibleValueGroup_of_mem_Lat (sub_mem hadm.minDenseExponent_mem_lat
        (chart_mem_lat_of_mem_closure c ((hmon c.toBaseChart X.isBase C hCg).1.1 (chart_R_zero_eq_base c ▸ hadm.xpow_bound_mem))))
    have hσg : S.thickExponentDefect c ∈ divisibleValueGroup K :=
      Submodule.sum_mem _ fun p _ => sub_mem ((chart_mem_divisibleValueGroup_of_mem_lat c X.isBase) (X.isChart.radius_mem_lattice _))
        ((chart_mem_divisibleValueGroup_of_mem_lat S.flatChart hRfc.isBaseChart) (hRfc.radius_mem_lattice p))
    choose Θ hΘLam hΘeq using fun e => (L3.2.1 e).2.2
    have hκR : ∀ e, F.valuePow (-(S.minDenseExponent zd - C)) * (S.coeff e - S.denseEval zd C (S.coeff e)) ∈ c.stageRing S.towerSnocDense.numBlocks :=
      fun e => (L5 e).1
    refine ⟨∑ e, (⟨_, X.mem_Lz_of_mem_R (hκR e)⟩ : S.denseTopField) • Θ e,
      Curves.Local.NormalModule.sum_mem_Lam c _ _ fun e _ => smul_mem_Lam c (hκR e) (hΘLam e), fun a => ?_⟩
    rw [sum_derivation_apply, IntermediateField.coe_sum]
    simp only [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, hΘeq]
    unfold sharpDerivationDenseFn
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hx : F.valuePow (-(S.minDenseExponent zd - C - S.thickExponentDefect c)) =
        F.valuePow (-(S.minDenseExponent zd - C)) * F.valuePow (S.thickExponentDefect c) := by
      rw [← xpow_add_of_mem_divisibleValueGroup X.isMonomialFrame (neg_mem hclat) hσg]; congr 1; ring
    rw [hx]; ring

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section DataSec

variable {S : DenseBlockData F} {c : TowerChart F S.towerSnocDense}

section Dz

variable (X : DenseChartContext S c) {zd : BlockData Ω S.trdeg} (hz : c.lastBlockData = zd)
  (hq3 : ∀ q : Fin S.trdeg, (∀ a : S.towerTopField, S.partialDenseFn q a = 0) ∧
    (∀ l, S.partialDenseFn q (S.denseBlock l) = if l = q then 1 else 0) ∧
    ∀ a : S.denseTopField, ((S.partialDenseCoordinate c q a : S.denseTopField) : Ω) = F.valuePow (zd.radius q) * S.partialDenseFn q a)
include X hz hq3

theorem partialDenseCoordinate_eq_xpow_mul_dzf (q : Fin S.trdeg) {a : Ω} (ha : a ∈ S.denseTopField) :
    derivationToFun (S.partialDenseCoordinate c q) a = F.valuePow (zd.radius q) * S.partialDenseFn q a := by
  rw [derivationToFun_of_mem _ ha]; exact (hq3 q).2.2 ⟨a, ha⟩

theorem partialDenseCoordinate_eq_zero_on_towerTopField (q : Fin S.trdeg) {a : Ω} (ha : a ∈ S.towerTopField) : derivationToFun (S.partialDenseCoordinate c q) a = 0 := by
  rw [partialDenseCoordinate_eq_xpow_mul_dzf X hz hq3 q (X.towerTopField_le_Lz ha)]
  have : S.partialDenseFn q a = 0 := (hq3 q).1 ⟨a, ha⟩
  rw [this, mul_zero]

theorem lastBlockData_isValidDenseData : S.IsValidDenseData zd := hz ▸ ((TowerChart.isChart_snoc_iff c).1 X.isChart).2.1

theorem dzf_zeta (q l : Fin S.trdeg) :
    S.partialDenseFn q (S.denseCoordinate zd l) = if l = q then F.valuePow (-zd.radius l) else 0 := by
  have hzd := lastBlockData_isValidDenseData X hz hq3
  have hrho : zd.radius l ∈ divisibleValueGroup K := (hzd l).2.1
  have hxK : F.valuePow (-zd.radius l) ∈ algClosureInCompletion K := X.towerTopField_le_Ka (X.xpow_mem_towerTopField (neg_mem hrho))
  have hzK : S.denseBlock l ∈ algClosureInCompletion K := field_le_ka (X.standing.z_mem l)
  have haK : zd.center l ∈ algClosureInCompletion K := X.towerTopField_le_Ka (hzd l).1
  have e : S.denseCoordinate zd l = F.valuePow (-zd.radius l) * (S.denseBlock l - zd.center l) := by
    show (S.denseBlock l - zd.center l) / F.valuePow (zd.radius l) = _
    rw [Curves.Local.NormalModule.xpow_neg_of_mem_divisibleValueGroup X.isMonomialFrame hrho, div_eq_mul_inv, mul_comm]
  have h1 : derivationToFun (S.partialDense q) (F.valuePow (-zd.radius l)) = 0 :=
    (hq3 q).1 ⟨_, X.xpow_mem_towerTopField (neg_mem hrho)⟩
  have h2 : derivationToFun (S.partialDense q) (zd.center l) = 0 := (hq3 q).1 ⟨_, (hzd l).1⟩
  have h3 : derivationToFun (S.partialDense q) (S.denseBlock l) = if l = q then 1 else 0 := (hq3 q).2.1 l
  unfold partialDenseFn
  rw [e, derivationToFun_mul _ hxK (sub_mem hzK haK), derivationToFun_sub _ hzK haK, h1, h2, h3]
  split_ifs <;> ring

theorem zeta_mem_Lz (l : Fin S.trdeg) : S.denseCoordinate zd l ∈ S.denseTopField := X.mem_Lz_of_mem_R (X.zeta_mem_R hz l)

theorem partialDenseCoordinate_zeta (q l : Fin S.trdeg) :
    derivationToFun (S.partialDenseCoordinate c q) (S.denseCoordinate zd l) = if l = q then 1 else 0 := by
  rw [partialDenseCoordinate_eq_xpow_mul_dzf X hz hq3 q (zeta_mem_Lz X hz hq3 l), dzf_zeta X hz hq3 q l]
  split_ifs with h
  · subst h
    have hrho : zd.radius l ∈ divisibleValueGroup K := ((lastBlockData_isValidDenseData X hz hq3) l).2.1
    exact xpow_mul_xpow_neg X.isMonomialFrame hrho
  · exact mul_zero _

end Dz

theorem xpow_mul_g_mem_R (X : DenseChartContext S c) {C Ca σ : ℝ} {zd : BlockData Ω S.trdeg} (hCg : C ∈ divisibleValueGroup K) (hσg : σ ∈ divisibleValueGroup K)
    (hCa : Ca = 0 ∨ Ca = C) (hFF : ∀ h ∈ S.coeffDerivativeSet, F.valuePow C * h ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hxC : F.valuePow C ∈ c.stageRing S.towerSnocDense.numBlocks) (hxσ : F.valuePow σ ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hθa : ∀ (e : S.FlatCoordIndex) (l : Fin S.trdeg), F.valuePow (σ + Ca) * derivationToFun (S.basisDerivation e) (zd.center l) ∈ c.stageRing S.towerSnocDense.numBlocks)
    (i : Fin S.trdeg) : F.valuePow (2 * C + σ) * S.derivationOfDenseDifference zd i ∈ c.stageRing S.towerSnocDense.numBlocks := by
  have hF := X.isMonomialFrame
  have hCag : Ca ∈ divisibleValueGroup K := by rcases hCa with h | h <;> rw [h]; exacts [zero_mem _, hCg]
  have hxCCa : F.valuePow (C - Ca) ∈ c.stageRing S.towerSnocDense.numBlocks := by
    rcases hCa with h | h <;> rw [h]
    · rw [sub_zero]; exact hxC
    · rw [sub_self, xpow_zero_eq_one hF]; exact one_mem _
  have hf' : F.valuePow C * S.denseCoeff i ∈ c.stageRing S.towerSnocDense.numBlocks :=
    hFF _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨.inr i, rfl⟩))
  have hfe : ∀ e, F.valuePow C * S.coeff e ∈ c.stageRing S.towerSnocDense.numBlocks := fun e =>
    hFF _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨.inl e, rfl⟩))
  have hxCσ : F.valuePow (C + σ) ∈ c.stageRing S.towerSnocDense.numBlocks := by rw [xpow_add_of_mem_divisibleValueGroup hF hCg hσg]; exact mul_mem hxC hxσ
  have t1 : F.valuePow (2 * C + σ) * S.denseCoeff i ∈ c.stageRing S.towerSnocDense.numBlocks :=
    xpow_mul_mem_of_eq hF (by ring) (xpow_add_mul_mem_of_xpow_mem hF hCg (add_mem hCg hσg) hf' hxCσ)
  have t2 : ∀ e, F.valuePow (2 * C + σ) * (S.coeff e * derivationToFun (S.basisDerivation e) (zd.center i)) ∈ c.stageRing S.towerSnocDense.numBlocks := fun e =>
    xpow_mul_mem_of_eq hF (by ring) (xpow_add_mul_mem_of_xpow_mem hF (add_mem hCg (add_mem hσg hCag)) (sub_mem hCg hCag)
      (xpow_add_mul_mul_mem hF hCg (add_mem hσg hCag) (hfe e) (hθa e i)) hxCCa)
  unfold derivationOfDenseDifference
  rw [mul_sub, Finset.mul_sum]
  exact sub_mem t1 (sum_mem fun e _ => t2 e)

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition
