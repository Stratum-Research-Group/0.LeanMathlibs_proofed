import Foliation.Curves.Local.NormalModule.ZetaDerivationsOnChart

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

variable (S : DenseBlockData F)

noncomputable def logDerivXPow (γ : ℝ) : Ω := S.derivationFn (F.valuePow γ) / F.valuePow γ

theorem logDerivXPow_add (hF : F.IsMonomialFrame) (hxK : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ algClosureInCompletion K) {γ δ : ℝ}
    (hγ : γ ∈ divisibleValueGroup K) (hδ : δ ∈ divisibleValueGroup K) : S.logDerivXPow (γ + δ) = S.logDerivXPow γ + S.logDerivXPow δ := by
  unfold logDerivXPow derivationFn
  have h1 := hF.valuePow_ne_zero γ hγ
  have h2 := hF.valuePow_ne_zero δ hδ
  rw [xpow_add_of_mem_divisibleValueGroup hF hγ hδ, derivationToFun_mul _ (hxK γ hγ) (hxK δ hδ)]
  field_simp
  ring

theorem logDerivXPow_zero (hF : F.IsMonomialFrame) : S.logDerivXPow 0 = 0 := by
  unfold logDerivXPow derivationFn
  rw [xpow_zero_eq_one hF, derivationToFun_of_mem _ (algClosureInCompletion K).one_mem]
  have : (⟨1, (algClosureInCompletion K).one_mem⟩ : algClosureInCompletion K) = 1 := rfl
  rw [this, Derivation.map_one_eq_zero]; simp

noncomputable def logDerivXPowHom (hF : F.IsMonomialFrame) (hxK : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ algClosureInCompletion K) :
    (divisibleValueGroup K) →+ Ω where
  toFun γ := S.logDerivXPow γ
  map_zero' := S.logDerivXPow_zero hF
  map_add' γ δ := S.logDerivXPow_add hF hxK γ.2 δ.2

theorem logDerivXPow_sum_rat_mul (hS : S.IsStandard) (hxK : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ algClosureInCompletion K) {ι : Type*} [Fintype ι]
    (w : ι → ℚ) (γ : ι → ℝ) (hγ : ∀ i, γ i ∈ divisibleValueGroup K) :
    S.logDerivXPow (∑ i, (w i : ℝ) * γ i) = ∑ i, (w i : Ω) * S.logDerivXPow (γ i) := by
  haveI : CharZero k := hS.standard.1.1
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hF : F.IsMonomialFrame := hS.standard.2
  have hsum : (∑ i, (w i : ℝ) * γ i) = ((∑ i, w i • (⟨γ i, hγ i⟩ : divisibleValueGroup K) : divisibleValueGroup K) : ℝ) := by
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, Rat.smul_def]
  have := map_sum (S.logDerivXPowHom hF hxK) (fun i => w i • (⟨γ i, hγ i⟩ : divisibleValueGroup K)) Finset.univ
  simp only [map_rat_smul, Rat.smul_def] at this
  rw [hsum]
  exact this

theorem derivation_decomposition_of_zData (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (hB : TowerFieldsBasicFacts K F) (hOC : ExistsChartWithRequirements K F) (hD1 : ValueGroupAndRankBounds K F) (C : ℝ) (zd : BlockData Ω S.trdeg) :
    S.DerivationDecomposition C zd := by
  intro hCB hzd
  haveI : CharZero k := hS.standard.1.1
  have hF : F.IsMonomialFrame := hS.standard.2
  have hT := hS.tower_maxThick.1
  have hRfc := hS.flatChart_isChart
  have hzd' : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  have hbase := isBaseField_L_of_isTower hF hT S.tower.numBlocks
  have hLJKa : S.towerTopField ≤ algClosureInCompletion K := hbase.2.2
  have hL0LJ : frameFieldAlgClosure F ≤ S.towerTopField := hbase.2.1
  have hxLJ : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ S.towerTopField := fun γ hγ => hL0LJ (hB.1 γ hγ)
  have hxK : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ algClosureInCompletion K := fun γ hγ => hLJKa (hxLJ γ hγ)
  have hzK : ∀ l, S.denseBlock l ∈ algClosureInCompletion K := fun l => field_le_ka (hS.denseBlock_mem_field l)
  have hζK : ∀ l, S.denseCoordinate zd l ∈ algClosureInCompletion K := fun l =>
    div_mem (sub_mem (hzK l) (hLJKa (hzd' l).1)) (hxK _ (hzd' l).2.1)
  obtain ⟨c, hc, hz⟩ := S.exists_chart_of_isValidDenseData hS hOC hB hD1 hzd
  have TZ := S.basisDerivationKillingDenseCoords_spec_of_chart hS hL1 hL10 hL15 hB hc hz
  have DZ := S.dz_spec_of_chart hS hL1 hL10 hL15 hB hc hz
  have hflat := S.derivationFn_eq_sum_coeff_basisDerivation hS hL10 hL15 hB hLJKa

  have hdzζ : ∀ q l, S.partialDenseFn q (S.denseCoordinate zd l) = if l = q then F.valuePow (-zd.radius l) else 0 := by
    intro q l
    have hrho := (hzd' l).2.1
    have e : S.denseCoordinate zd l = F.valuePow (-zd.radius l) * (S.denseBlock l - zd.center l) := by
      show (S.denseBlock l - zd.center l) / F.valuePow (zd.radius l) = _
      rw [xpow_neg_of_mem_divisibleValueGroup hF hrho, div_eq_mul_inv, mul_comm]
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
      simp only [D2, Derivation.add_apply, derivation_finset_sum_apply, Derivation.smul_apply, derivationRestrict_apply,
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
    have heq := derivation_eq_of_agree_towerTopField_and_z S hS hL1 hLJKa hzK (derivationRestrictToField S.derivation le_rfl) D2 hLJagree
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
      rw [xpow_neg_of_mem_divisibleValueGroup hF hrho, div_eq_mul_inv, mul_comm]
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
    rw [hlog, hρ, S.logDerivXPow_sum_rat_mul hS hxK cq _ hxgq]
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
    rw [hlog, hρ, S.logDerivXPow_sum_rat_mul hS hxK w _ hRfc.isBaseChart.exponent_mem]
    rfl

  have hq : ∀ q : ℚ, (0 : EReal) ≤ addVal ((q : ℚ) : Ω) := by
    intro q
    by_cases hq0 : q = 0
    · rw [hq0, Rat.cast_zero, nu_zero]; exact le_top
    have : ((q : ℚ) : Ω) = algebraMap k Ω ((q : ℚ) : k) := (map_ratCast (algebraMap k Ω) q).symm
    rw [this]
    apply nu_nonneg_of_norm_le_one
    rw [hS.standard.1.2.2.norm_algebraMap_eq_one _ (by exact_mod_cast hq0)]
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

end DenseBlockData

end Foliation.Curves.Local.NormalModule
