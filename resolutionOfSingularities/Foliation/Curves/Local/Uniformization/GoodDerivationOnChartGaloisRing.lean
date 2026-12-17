import Foliation.Curves.Local.Uniformization.LocalUniformizationInputs
import Foliation.Curves.Local.Uniformization.DerivationCotangentLinearPart
import Foliation.Curves.Local.Uniformization.DescentStandingDataExists

open scoped NNReal

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization IsLocalRing

section L5

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem coe_prod_chartParamInField_zpow (c : TowerChart F T) (m : Fin F.valueRank → ℤ) :
    ((∏ i, chartParamInField c i ^ m i : chartGaloisField c) : Ω) = ∏ i, c.monomial i ^ m i := by
  rw [IntermediateField.coe_prod]
  exact Finset.prod_congr rfl fun i _ => map_zpow₀ (chartGaloisField c).val _ _

theorem isUnitTimesMonomial_of_unit_mul_xpow (hF : F.IsMonomialFrame) {c : TowerChart F T} (hc : c.IsTowerChart) {z v : Ω} (hzK : z ∈ chartGaloisField c)
    (hvR : v ∈ c.stageRing T.numBlocks) (hvK : v ∈ chartGaloisField c) (hv0 : v ≠ 0) (hviR : v⁻¹ ∈ c.stageRing T.numBlocks) {ρ : ℝ}
    (hρ : ρ ∈ c.lattice) (hz : z = v * F.valuePow ρ) :
    Statement.RankOne.IsUnitTimesMonomial (chartGaloisRing c : Set (chartGaloisField c)) (chartParamInField c) ⟨z, hzK⟩ := by
  obtain ⟨m, rfl⟩ := exists_intCoeffs_of_mem_lattice hρ
  have hlin := (xpow_intCombination_eq_prod hF hc m).1
  refine ⟨⟨v, hvK⟩, hvR, fun h => hv0 (congrArg Subtype.val h), ?_, m, ?_⟩
  · show (((⟨v, hvK⟩ : chartGaloisField c)⁻¹ : chartGaloisField c) : Ω) ∈ c.stageRing T.numBlocks
    rw [IntermediateField.coe_inv]; exact hviR
  · apply Subtype.ext
    rw [IntermediateField.coe_mul, coe_prod_chartParamInField_zpow]
    show z = v * _
    rw [hz, hlin]

end L5

section Restrict

variable {k : Type u} [Field k] {A : Type*} [CommRing A] [Algebra k A]

noncomputable def restrictDerivationToSubalgebra (S : Subalgebra k A) (θ : Derivation k A A) (h : ∀ s ∈ S, θ s ∈ S) :
    Derivation k S S :=
  Derivation.mk'
    { toFun := fun s => ⟨θ s, h s s.2⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun r a => Subtype.ext (by simp) }
    (fun a b => Subtype.ext (by simp [Derivation.leibniz]))

theorem restrictDerivationToSubalgebra_apply (S : Subalgebra k A) (θ : Derivation k A A) (h : ∀ s ∈ S, θ s ∈ S)
    (s : S) : ((restrictDerivationToSubalgebra S θ h s : S) : A) = θ s := rfl

theorem derivation_finsetSum_apply {ι : Type*} (s : Finset ι) (f : ι → Derivation k A A) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

end Restrict

section Main

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem xpow_mem_chartGaloisField (hF : F.IsMonomialFrame) {c : TowerChart F T} (hc : c.IsTowerChart) {ρ : ℝ} (hρ : ρ ∈ c.lattice) :
    F.valuePow ρ ∈ chartGaloisField c := by
  obtain ⟨m, rfl⟩ := exists_intCoeffs_of_mem_lattice hρ
  rw [(xpow_intCombination_eq_prod hF hc m).1, ← coe_prod_chartParamInField_zpow]
  exact (∏ i, chartParamInField c i ^ m i : chartGaloisField c).2

theorem isLocalHom_chartGaloisRingToRing (c : TowerChart F T) : IsLocalHom (chartGaloisRingToRing c) := by
  refine ⟨fun s hs => ?_⟩
  obtain ⟨r, hr⟩ := hs.exists_left_inv
  have hr' : (r : Ω) * ((s : chartGaloisField c) : Ω) = 1 := congrArg Subtype.val hr
  have hs0 : (s : chartGaloisField c) ≠ 0 := fun h => by
    rw [h, IntermediateField.coe_zero, mul_zero] at hr'; exact zero_ne_one hr'
  have hinvR : (((s : chartGaloisField c)⁻¹ : chartGaloisField c) : Ω) ∈ c.stageRing T.numBlocks := by
    rw [IntermediateField.coe_inv, ← eq_inv_of_mul_eq_one_left hr']; exact r.2
  refine isUnit_iff_exists_inv.2 ⟨⟨(s : chartGaloisField c)⁻¹, hinvR⟩, Subtype.ext ?_⟩
  exact mul_inv_cancel₀ hs0

end Main

section Thm

theorem forallGoodDerivationOnChartGaloisRing : ForallGoodDerivationOnChartGaloisRing.{u} := by
  intro k Ω _ _ _ _ K F T K₀ _ _ ι D₀ ν₀ c G D γ Φ₀ h5 hL D' hD'
  classical
  have hstd := h5.isStandardFramedSetup
  have hF := hstd.2
  have : CharZero k := hstd.1.1
  have hc := h5.descentConditions.isChart
  have hT := h5.descentConditions.isTower
  have hSD := restrictsToNonzeroDerivation_of_embedding ι h5.embedding_mem h5.embedding_surj D₀ h5.derivation_ne_zero D h5.derivation_comp_embedding
  obtain ⟨ha0, haK⟩ := maxFrameCoeff_ne_zero_and_mem hF hSD
  obtain ⟨θ, hθ, hθΛ, hθG⟩ := h5.exists_good_scaled_derivation
  obtain ⟨hOL, hH, -, -, -, -, -, -, -, -, -, -, -⟩ := (h5.chartRingsRegularHenselisation T hT c hc).2 T.numBlocks le_rfl
  have hRL : ∀ x ∈ c.stageRing T.numBlocks, x ∈ T.stageField F T.numBlocks := fun x hx => (hOL hx).1
  obtain ⟨-, -, hfrac⟩ := finiteDimensional_isGalois_chartGaloisField hstd h5.valueGroupAndRankBounds h5.descentConditions
  have hKL : ∀ z : chartGaloisField c, (z : Ω) ∈ T.stageField F T.numBlocks := fun z =>
    (IntermediateField.adjoin_le_iff.2 fun x hx => hRL x hx) (hfrac z.2)
  set a := BoundedCase.maxFrameCoeff F D with ha_def
  have haKt : a ∈ chartGaloisField c := mem_chartGaloisField_of_mem c haK
  obtain ⟨-, hγL⟩ := h5.exp_mem_valueGroup_lattice
  have hγQ : γ ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat hc hγL
  obtain ⟨-, hγaL, ha1, ha2, -⟩ := h5.maxFrameCoeff_isMonomialTimesUnit
  set γa := addValReal a
  have hγaQ : γa ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat hc hγaL
  have hxmγ : F.valuePow (-γ) ∈ chartGaloisField c := xpow_mem_chartGaloisField hF hc (neg_mem hγL)
  have hhK : F.valuePow (-γ) / a ∈ chartGaloisField c := div_mem hxmγ haKt
  let hK : chartGaloisField c := ⟨F.valuePow (-γ) / a, hhK⟩

  let θK : Derivation k (chartGaloisField c) (chartGaloisField c) := hK • D'
  have hθK : ∀ z : chartGaloisField c, ((θK z : chartGaloisField c) : Ω) = ((θ ⟨z, hKL z⟩ : T.stageField F T.numBlocks) : Ω) := by
    intro z
    rw [hθ, Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, hD']
    show F.valuePow (-γ) / a * derivationToFun D (z : Ω) = F.valuePow (-γ) * derivationToFun D (z : Ω) / a
    ring
  have hθR : ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ((θ s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks := hθΛ.1
  have hSS : ∀ s ∈ chartGaloisRing c, θK s ∈ chartGaloisRing c := fun s hs => by
    show ((θK s : chartGaloisField c) : Ω) ∈ c.stageRing T.numBlocks
    rw [hθK]; exact hθR _ hs
  let VS := restrictDerivationToSubalgebra (chartGaloisRing c) θK hSS
  let _ := hL.1.toIsLocalRing
  refine ⟨⟨hK, ?_, VS, fun s => rfl, ?_, ?_⟩, ?_⟩
  ·
    have hxγa : F.valuePow γa ∈ chartGaloisField c := xpow_mem_chartGaloisField hF hc hγaL
    have hv0 : F.valuePow γa * a⁻¹ ≠ 0 := mul_ne_zero (hF.valuePow_ne_zero _ hγaQ) (inv_ne_zero ha0)
    refine isUnitTimesMonomial_of_unit_mul_xpow hF hc hhK ha2 (mul_mem hxγa (inv_mem haKt)) hv0 ?_ (sub_mem (neg_mem hγL) hγaL) ?_
    · rw [mul_inv, inv_inv, ← xpow_neg hF hγaQ]; exact ha1
    · rw [mul_comm (F.valuePow γa), mul_assoc, ← hF.valuePow_add _ hγaQ _ (sub_mem (neg_mem hγQ) hγaQ),
        add_sub_cancel, div_eq_inv_mul]
  ·
    intro i
    obtain ⟨g, hgR, hg⟩ := hθΛ.2 i ⟨c.monomial i, hKL (chartParamInField c i)⟩ rfl
    have hx0 : c.monomial i ≠ 0 := chartParam_ne_zero hstd hc i
    have hgK : g ∈ chartGaloisField c := by
      have : g = ((θK (chartParamInField c i) : chartGaloisField c) : Ω) / c.monomial i := by
        rw [hθK]; show g = ((θ ⟨c.monomial i, _⟩ : T.stageField F T.numBlocks) : Ω) / c.monomial i
        rw [hg, mul_div_cancel_left₀ _ hx0]
      rw [this]; exact div_mem (θK (chartParamInField c i)).2 (chartParamInField c i).2
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨⟨g, hgK⟩, hgR⟩, Subtype.ext (Subtype.ext ?_)⟩
    show g * c.monomial i = ((θK (chartParamInField c i) : chartGaloisField c) : Ω)
    rw [hθK, mul_comm]; exact hg.symm
  ·
    have hdl := hH.1
    let _ : IsLocalRing (c.stageRing T.numBlocks) := isLocalRing_of_isDominatedLocalSubring hdl
    let _ : Algebra (chartGaloisRing c) (c.stageRing T.numBlocks) := (chartGaloisRingToRing c).toAlgebra
    have : IsLocalHom (algebraMap (chartGaloisRing c) (c.stageRing T.numBlocks)) := isLocalHom_chartGaloisRingToRing c
    obtain ⟨-, -, hff, hm⟩ := hL
    have : Module.Flat (chartGaloisRing c) (c.stageRing T.numBlocks) := inferInstance
    let VR := restrictFieldDerivationToSubalgebra hRL θ hθR
    have hgoodR : Statement.RankOne.IsLogCanonical k VR := (chartGood_iff_isGood_restrict hdl hRL θ hθR).1 hθG
    obtain ⟨g, hg, hdec⟩ := (h5.chartDerivationLatticeBasis T hT c hc).2.2.1 θ hθΛ
    have hbR : ∀ e, ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks :=
      fun e => ((h5.chartDerivationLatticeBasis T hT c hc).2.1 e).1

    have htK : ∀ j, F.residueCoord j ∈ chartGaloisField c := fun j => mem_chartGaloisField_of_mem c (hF.residueCoord_mem j)
    have huK : ∀ p, c.normalizedCoord p ∈ chartGaloisField c := fun p =>
      by
        obtain ⟨-, ζ, -, -, -, hp⟩ := chartGaloisAct_on_params hstd h5.valueGroupAndRankBounds h5.chartRingsRegularHenselisation h5.descentConditions (AlgEquiv.refl)
        exact (hp p).1
    let y : Fin F.residueTrdeg ⊕ T.Index → chartGaloisRing c
      | .inl j => ⟨⟨F.residueCoord j, htK j⟩, coord_mem_ring hc h5.chartRingsRegularHenselisation hT (.inr (.inl j))⟩
      | .inr p => ⟨⟨c.normalizedCoord p, huK p⟩, coord_mem_ring hc h5.chartRingsRegularHenselisation hT (.inr (.inr p))⟩
    have hy : ∀ e, ((y e : chartGaloisField c) : Ω) = c.coord (.inr e) := by
      rintro (j | p) <;> rfl
    let Db : Fin F.residueTrdeg ⊕ T.Index → Derivation k (c.stageRing T.numBlocks) (c.stageRing T.numBlocks) := fun e =>
      restrictFieldDerivationToSubalgebra hRL (c.basisDerivation (.inr e)) (hbR (.inr e))
    have hD : ∀ i j, Db i (algebraMap (chartGaloisRing c) (c.stageRing T.numBlocks) (y j)) = if i = j then 1 else 0 := by
      intro i j
      apply Subtype.ext
      rw [restrictFieldDerivationToSubalgebra_apply]
      have hb := basisDerivation_isBasisDerivation h5.chartDerivationLatticeBasis hT hc (.inr i) (.inr j)
        ⟨((y j : chartGaloisField c) : Ω), hRL _ (y j).2⟩ (hy j)
      refine hb.trans ?_
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg (fun h => hij (Sum.inr_injective h)), if_neg hij]; rfl
    let cc : Fin F.residueTrdeg ⊕ T.Index → c.stageRing T.numBlocks := fun e => ⟨g (.inr e), hg _⟩
    let V' : Derivation k (c.stageRing T.numBlocks) (c.stageRing T.numBlocks) :=
      ∑ i : Fin F.valueRank, (⟨g (.inl i), hg _⟩ : c.stageRing T.numBlocks) • restrictFieldDerivationToSubalgebra hRL (c.basisDerivation (.inl i)) (hbR (.inl i))
    have hV' : ∀ r, V' r ∈ maximalIdeal (c.stageRing T.numBlocks) := by
      intro r
      simp only [V', derivation_finsetSum_apply, Derivation.smul_apply, smul_eq_mul]
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
      rw [mem_maximalIdeal_iff_norm_lt_one hdl, restrictFieldDerivationToSubalgebra_apply]
      exact norm_paramDerivation_lt_one h5.chartRingsRegularHenselisation h5.chartDerivationLatticeBasis hT hc i _ r.2
    have hdec' : VR = ∑ i, cc i • Db i + V' := by
      ext r
      have happ : ((θ ⟨r, hRL r r.2⟩ : T.stageField F T.numBlocks) : Ω) =
          ∑ e, ((g e : T.stageField F T.numBlocks) : Ω) * ((c.basisDerivation e ⟨r, hRL r r.2⟩ : T.stageField F T.numBlocks) : Ω) := by
        conv_lhs => rw [hdec]
        rw [derivation_finsetSum_apply, IntermediateField.coe_sum]
        simp only [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
      rw [Derivation.add_apply, derivation_finsetSum_apply, Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum]
      simp only [V', derivation_finsetSum_apply, AddSubmonoidClass.coe_finsetSum, Derivation.smul_apply,
        smul_eq_mul, Subalgebra.coe_mul, Db, cc, restrictFieldDerivationToSubalgebra_apply]
      rw [restrictFieldDerivationToSubalgebra_apply, happ, Fintype.sum_sum_type, add_comm]
    have hcomp : ∀ s, VR (algebraMap (chartGaloisRing c) (c.stageRing T.numBlocks) s) =
        algebraMap (chartGaloisRing c) (c.stageRing T.numBlocks) (VS s) := by
      intro s
      apply Subtype.ext
      rw [restrictFieldDerivationToSubalgebra_apply]
      show _ = ((θK s : chartGaloisField c) : Ω)
      rw [hθK]
      rfl
    exact (isGood_iff_of_flat hm VR VS hcomp y Db hD cc V' hV' hdec').2 hgoodR
  ·
    intro f hf
    obtain ⟨hf0, hfL, hf1, hf2, -⟩ := h5.targets_isMonomialTimesUnit f hf
    have hfQ : addValReal (ι f) ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat hc hfL
    have hfK : ι f ∈ chartGaloisField c := mem_chartGaloisField_of_mem c (h5.embedding_mem f)
    refine isUnitTimesMonomial_of_unit_mul_xpow (z := ι f) hF hc hfK hf1 (mul_mem (xpow_mem_chartGaloisField hF hc (neg_mem hfL)) hfK)
      (mul_ne_zero (hF.valuePow_ne_zero _ (neg_mem hfQ)) hf0) ?_ hfL ?_
    · rw [mul_inv, ← xpow_neg hF (neg_mem hfQ), neg_neg]; exact hf2
    · rw [mul_comm, ← mul_assoc, ← hF.valuePow_add _ hfQ _ (neg_mem hfQ), add_neg_cancel,
        xpow_zero hF, one_mul]

end Thm

end Foliation.Curves.Local.Uniformization
