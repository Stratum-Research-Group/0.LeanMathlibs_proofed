import Foliation.AllRanks.Local.RuleLists.ListExistence
import Foliation.Curves.LocalToGlobal.ChartsExist
import Foliation.CodimOne.CurvesInputs.ChartConstantInValueGroup
import Foliation.Curves.Local.Derivations.ChartRingDependence

universe u

namespace Foliation.AllRanks.Local.RuleLists

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.BoundedCase Curves.Local.Uniformization GradedData

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section Generic

variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

open Classical in

noncomputable def conjugatePairsOfCentres (F : MonomialFrame K) (T : BlockTower Ω) (j : ℕ) (d : T.Index → Ω × ℝ) : Finset (T.Index × Ω × Ω) :=
  (Finset.univ.filter fun p : T.Index => p.1.val = j ∧ (d p).1 ∈ T.stageField F j ∧ (d p).2 ∈ divisibleValueGroup K).biUnion
    fun p => (((Curves.Local.Uniformization.conjugates (fieldOfCoordsBelow F T j) (d p).1) ×ˢ (Curves.Local.Uniformization.conjugates (fieldOfCoordsBelow F T j) (d p).1)).filter fun q => q.1 ≠ q.2).image
      fun q => (p, q.1, q.2)

theorem mem_conjugatePairsOfCentres {j : ℕ} {d : T.Index → Ω × ℝ} {pa : T.Index × Ω × Ω} :
    pa ∈ conjugatePairsOfCentres F T j d ↔ pa.1.1.val = j ∧ (d pa.1).1 ∈ T.stageField F j ∧ (d pa.1).2 ∈ divisibleValueGroup K ∧
      pa.2.1 ∈ Curves.Local.Uniformization.conjugates (fieldOfCoordsBelow F T j) (d pa.1).1 ∧ pa.2.2 ∈ Curves.Local.Uniformization.conjugates (fieldOfCoordsBelow F T j) (d pa.1).1 ∧ pa.2.1 ≠ pa.2.2 := by
  obtain ⟨p, a', a''⟩ := pa
  simp only [conjugatePairsOfCentres, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_product, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨q, ⟨hq1, hq2, hq3⟩, b, b', ⟨⟨hb1, hb2⟩, hb3⟩, rfl, rfl, rfl⟩
    exact ⟨hq1, hq2, hq3, hb1, hb2, hb3⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨p, ⟨h1, h2, h3⟩, a', a'', ⟨⟨h4, h5⟩, h6⟩, rfl, rfl, rfl⟩

theorem conjugatePairsOfCentres_congr {j : ℕ} {d d' : T.Index → Ω × ℝ} (h : ∀ p : T.Index, j ≤ p.1.val → d p = d' p) :
    conjugatePairsOfCentres F T j d = conjugatePairsOfCentres F T j d' := by
  ext ⟨p, a', a''⟩
  simp only [mem_conjugatePairsOfCentres]
  by_cases h1 : p.1.val = j
  · rw [h p h1.ge]
  · simp [h1]

open Classical in

noncomputable def conjugateDifferenceRules (F : MonomialFrame K) (T : BlockTower Ω) : ChartRequirements T where
  ringElems j d := (conjugatePairsOfCentres F T j d).biUnion fun pa => monomialUnitWitnesses F (pa.2.1 - pa.2.2)
  latticeExps j d := (conjugatePairsOfCentres F T j d).biUnion fun pa => {addValReal (pa.2.1 - pa.2.2), addValReal (pa.2.1 - pa.2.2) - (d pa.1).2}
  maxIdealExps j d := (conjugatePairsOfCentres F T j d).biUnion fun pa =>
              absNonzeroExp (addValReal (pa.2.1 - pa.2.2)) ∪ absNonzeroExp (addValReal (pa.2.1 - pa.2.2) - (d pa.1).2)
  residueConsts _ _ := ∅

open Classical in

noncomputable def conjugatesOfCentres (F : MonomialFrame K) (T : BlockTower Ω) (j : ℕ) (d : T.Index → Ω × ℝ) : Finset (T.Index × Ω) :=
  (Finset.univ.filter fun p : T.Index => p.1.val = j ∧ (d p).1 ∈ T.stageField F j).biUnion
    fun p => (Curves.Local.Uniformization.conjugates (fieldOfCoordsBelow F T j) (d p).1).image fun a' => (p, a')

theorem mem_conjugatesOfCentres {j : ℕ} {d : T.Index → Ω × ℝ} {pa : T.Index × Ω} :
    pa ∈ conjugatesOfCentres F T j d ↔ pa.1.1.val = j ∧ (d pa.1).1 ∈ T.stageField F j ∧ pa.2 ∈ Curves.Local.Uniformization.conjugates (fieldOfCoordsBelow F T j) (d pa.1).1 := by
  obtain ⟨p, a'⟩ := pa
  simp only [conjugatesOfCentres, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, b, hb, rfl, rfl⟩
    exact ⟨hq1, hq2, hb⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨p, ⟨h1, h2⟩, a', h3, rfl, rfl⟩

theorem conjugatesOfCentres_congr {j : ℕ} {d d' : T.Index → Ω × ℝ} (h : ∀ p : T.Index, j ≤ p.1.val → d p = d' p) :
    conjugatesOfCentres F T j d = conjugatesOfCentres F T j d' := by
  ext ⟨p, a'⟩
  simp only [mem_conjugatesOfCentres]
  by_cases h1 : p.1.val = j
  · rw [h p h1.ge]
  · simp [h1]

noncomputable def rootDenominatorExponent (a : Ω) : ℝ := max 0 (-addValReal a)

open Classical in

noncomputable def conjugateRootRules (F : MonomialFrame K) (T : BlockTower Ω) : ChartRequirements T where
  ringElems j d := (conjugatesOfCentres F T j d).image fun pa => F.valuePow (rootDenominatorExponent pa.2) * pa.2
  latticeExps j d := (conjugatesOfCentres F T j d).image fun pa => rootDenominatorExponent pa.2
  maxIdealExps _ _ := ∅
  residueConsts _ _ := ∅

theorem rootDenominatorExponent_mem_divisibleValueGroup (hC1 : ValueGroupAndRankBounds K F) (a : Ω) : rootDenominatorExponent a ∈ divisibleValueGroup K := by
  unfold rootDenominatorExponent
  by_cases h0 : a = 0
  · rw [h0, addValReal_zero_eq_zero, neg_zero, max_self]; exact zero_mem _
  · rcases le_total 0 (-addValReal a) with h | h
    · rw [max_eq_right h]; exact neg_mem (hC1.1 a h0)
    · rw [max_eq_left h]; exact zero_mem _

theorem xpow_rootDenominatorExponent_mul_mem_normLeOneIn (hF : F.IsMonomialFrame) (hC1 : ValueGroupAndRankBounds K F) {L : IntermediateField k Ω} (hL0 : frameFieldAlgClosure F ≤ L)
    {a : Ω} (ha : a ∈ L) : F.valuePow (rootDenominatorExponent a) * a ∈ normLeOneIn L := by
  have hG := rootDenominatorExponent_mem_divisibleValueGroup hC1 a
  refine ⟨L.mul_mem (hL0 (xpow_mem_frameFieldAlgClosure hF hG)) ha, ?_⟩
  by_cases h0 : a = 0
  · rw [h0, mul_zero, norm_zero]; exact zero_le_one
  · rw [norm_mul, Curves.Local.Uniformization.norm_xpow hF hG, Curves.Local.Uniformization.norm_eq_exp_neg_addValReal h0, ← Real.exp_add, Real.exp_le_one_iff]
    have : -addValReal a ≤ rootDenominatorExponent a := le_max_right _ _
    linarith

theorem conjugateDifferenceRules_valid (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F) (hT : T.IsBlockTower F) : (conjugateDifferenceRules F T).WellFormed F := by
  classical
  have hF := hstd.2
  refine ⟨fun j => ⟨fun d d' hdd => ?_, fun d d' hdd => ?_, fun d d' hdd => ?_, fun d d' hdd => rfl⟩,
    fun j d => ?_, fun j d e he => ?_, fun j d e he => ?_, fun j d => ?_⟩
  · dsimp only [conjugateDifferenceRules]; rw [conjugatePairsOfCentres_congr hdd]
  · dsimp only [conjugateDifferenceRules]
    rw [conjugatePairsOfCentres_congr hdd]
    refine Finset.biUnion_congr rfl fun pa hpa => ?_
    rw [hdd pa.1 (mem_conjugatePairsOfCentres.1 hpa).1.ge]
  · dsimp only [conjugateDifferenceRules]
    rw [conjugatePairsOfCentres_congr hdd]
    refine Finset.biUnion_congr rfl fun pa hpa => ?_
    rw [hdd pa.1 (mem_conjugatePairsOfCentres.1 hpa).1.ge]
  · intro x hx
    obtain ⟨pa, hpa, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mem_conjugatePairsOfCentres.1 hpa
    have h'L := conjugates_subset_L hstd hT h2 h4
    have h''L := conjugates_subset_L hstd hT h2 h5
    have hne : pa.2.1 - pa.2.2 ≠ 0 := sub_ne_zero.2 h6
    exact monomialUnitWitnesses_subset_normLeOneIn hF (BlockTower.L_mono T F (Nat.zero_le j)) hne (sub_mem h'L h''L) (hC1.1 _ hne) hx
  · obtain ⟨pa, hpa, he⟩ := Finset.mem_biUnion.1 he
    obtain ⟨-, -, h3, -, -, h6⟩ := mem_conjugatePairsOfCentres.1 hpa
    have hne : pa.2.1 - pa.2.2 ≠ 0 := sub_ne_zero.2 h6
    rcases Finset.mem_insert.1 he with he | he
    · rw [he]; exact hC1.1 _ hne
    · rw [Finset.mem_singleton.1 he]; exact sub_mem (hC1.1 _ hne) h3
  · obtain ⟨pa, hpa, he⟩ := Finset.mem_biUnion.1 he
    obtain ⟨-, -, h3, -, -, h6⟩ := mem_conjugatePairsOfCentres.1 hpa
    have hne : pa.2.1 - pa.2.2 ≠ 0 := sub_ne_zero.2 h6
    rcases Finset.mem_union.1 he with he | he
    · exact absNonzeroExp_pos_mem_divisibleValueGroup (hC1.1 _ hne) e he
    · exact absNonzeroExp_pos_mem_divisibleValueGroup (sub_mem (hC1.1 _ hne) h3) e he
  · intro x hx; simp [conjugateDifferenceRules] at hx

theorem conjugateRootRules_valid (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F) (hT : T.IsBlockTower F) : (conjugateRootRules F T).WellFormed F := by
  classical
  have hF := hstd.2
  refine ⟨fun j => ⟨fun d d' hdd => ?_, fun d d' hdd => ?_, fun d d' hdd => rfl, fun d d' hdd => rfl⟩,
    fun j d => ?_, fun j d e he => ?_, fun j d e he => ?_, fun j d => ?_⟩
  · dsimp only [conjugateRootRules]; rw [conjugatesOfCentres_congr hdd]
  · dsimp only [conjugateRootRules]; rw [conjugatesOfCentres_congr hdd]
  · intro x hx
    obtain ⟨pa, hpa, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨-, h2, h3⟩ := mem_conjugatesOfCentres.1 hpa
    exact xpow_rootDenominatorExponent_mul_mem_normLeOneIn hF hC1 (BlockTower.L_mono T F (Nat.zero_le j)) (conjugates_subset_L hstd hT h2 h3)
  · obtain ⟨pa, -, rfl⟩ := Finset.mem_image.1 he
    exact rootDenominatorExponent_mem_divisibleValueGroup hC1 _
  · simp [conjugateRootRules] at he
  · intro x hx; simp [conjugateRootRules] at hx

end Generic

variable {S : StrictHenselianSetting k Ω E}

theorem valueGroupAndRankBounds_of_toIsStandardRings (hS : S.IsStandardRings) : ValueGroupAndRankBounds S.residueField S.frame := valueGroupAndRankBounds S.residueField S.frame hS.frame_standard

theorem addValReal_mem_divisibleValueGroup_of_toIsStandardRings (hS : S.IsStandardRings) (h : Ω) : addValReal h ∈ divisibleValueGroup S.residueField := by
  by_cases h0 : h = 0
  · rw [h0, addValReal_zero_eq_zero]; exact zero_mem _
  · exact (valueGroupAndRankBounds_of_toIsStandardRings hS).1 h h0

noncomputable def monPlusFinset (L : TowerChartList S) : Finset E := by
  classical exact L.monomials ∪ L.coordNumDen ∪ Finset.univ.image L.paramIntegralityFactor

theorem mem_monPlusFinset {L : TowerChartList S} {s : E} : s ∈ monPlusFinset L ↔ s ∈ L.monomialsPlus := by
  classical
  simp only [monPlusFinset, TowerChartList.monomialsPlus, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Set.mem_union, Finset.mem_coe, Set.mem_range]

noncomputable def evalMonPlus (L : TowerChartList S) : Finset Ω := by
  classical exact ((monPlusFinset L).image S.residueEval).filter (fun h => h ≠ 0 ∧ h ∈ algClosureInCompletion S.residueField)

noncomputable def staticRules (L : TowerChartList S) : ChartRequirements S.extendedTower :=
  (monomialUnitRequirements S.frame S.extendedTower (evalMonPlus L)).union (generatorRequirements S.extendedTower L.requiredConstants)

theorem staticRules_valid (hS : S.IsStandardRings) {L : TowerChartList S} (hL : L.IsValid) : (staticRules L).WellFormed S.frame := by
  have hT := CodimOne.CurvesInputs.isTower_of_isStdRg hS
  refine ChartRequirements.wellFormed_union (monomialUnitRequirements_wellFormed hS.frame_standard (valueGroupAndRankBounds_of_toIsStandardRings hS) hT fun φ hφ => ?_) (generatorRequirements_wellFormed ?_)
  · classical
    have := (Finset.mem_filter.1 (show φ ∈ ((monPlusFinset L).image S.residueEval).filter (fun h => h ≠ 0 ∧ h ∈ algClosureInCompletion S.residueField)
      from by unfold evalMonPlus at hφ; convert hφ)).2
    rw [CodimOne.CurvesInputs.tower_L_top_eq_Ka hS]; exact this
  · rw [CodimOne.CurvesInputs.tower_L_top_eq_Ka hS]; exact hL.requiredConstants_spec.1

open Classical in
noncomputable def dynamicRequiredElements (L : TowerChartList S) (Cq : Ω → ℝ) (j : ℕ) (e : S.extendedTower.Index → Ω × ℝ) : Finset Ω :=
  (((levelIndices S j) ×ˢ (Finset.univ : Finset S.CoordIndex)).image
      (fun q => S.frame.valuePow (Cq (e q.1).1) * derivationToFun (S.coordDerivation q.2) (e q.1).1)).filter
      (fun h => h ∈ normLeOneIn (S.extendedTower.stageField S.frame j)) ∪
    (levelIndices S j).biUnion (fun p => monomialUnitWitnesses S.frame (L.towerDenominator p (e p).1))

open Classical in
noncomputable def dynamicExponents (L : TowerChartList S) (j : ℕ) (e : S.extendedTower.Index → Ω × ℝ) : Finset ℝ :=
  (levelIndices S j).image (fun p => addValReal (L.towerDenominator p (e p).1))

open Classical in
noncomputable def dynamicAbsExponents (L : TowerChartList S) (Cq : Ω → ℝ) (j : ℕ) (e : S.extendedTower.Index → Ω × ℝ) : Finset ℝ :=
  (levelIndices S j).biUnion (fun p => absNonzeroExp (Cq (e p).1) ∪ absNonzeroExp (addValReal (L.towerDenominator p (e p).1)))

noncomputable def dynamicRules (L : TowerChartList S) (Cq : Ω → ℝ) : ChartRequirements S.extendedTower where
  ringElems j d := dynamicRequiredElements L Cq j (restrictToLevel j d)
  latticeExps j d := dynamicExponents L j (restrictToLevel j d)
  maxIdealExps j d := dynamicAbsExponents L Cq j (restrictToLevel j d)
  residueConsts _ _ := ∅

theorem dn_mem_L_of_isValid (hS : S.IsStandardRings) {L : TowerChartList S} (hL : L.IsValid) (p : S.extendedTower.Index) (a : Ω) :
    L.towerDenominator p a ∈ S.extendedTower.stageField S.frame p.1.val := by
  have h1 := (hL.towerDenominator_spec p a).1
  have hle : Algebra.adjoin k ((S.lowerTowerField p.1.val : Set Ω) ∩ (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪
      {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v})) ≤ (S.lowerTowerField p.1.val).toSubalgebra :=
    Algebra.adjoin_le fun x hx => hx.1
  have h2 : L.towerDenominator p a ∈ S.lowerTowerField p.1.val := hle h1
  rw [L_eq_relAlgClosure_fieldOfCoordsBelow hS.frame_standard (CodimOne.CurvesInputs.isTower_of_isStdRg hS)]
  exact le_relAlgClosure _ h2

theorem dynamicRules_valid (hS : S.IsStandardRings) {L : TowerChartList S} (hL : L.IsValid) {Cq : Ω → ℝ} (hCq : S.IsCentreBoundAdmissible Cq) :
    (dynamicRules L Cq).WellFormed S.frame := by
  classical
  have hF := hS.frame_standard.2
  refine ⟨fun j => ⟨fun d d' h => ?_, fun d d' h => ?_, fun d d' h => ?_, fun _ _ _ => rfl⟩,
    fun j d => ?_, fun j d e he => ?_, fun j d e he => ?_, fun j d => by simp [dynamicRules]⟩
  · show dynamicRequiredElements L Cq j (restrictToLevel j d) = dynamicRequiredElements L Cq j (restrictToLevel j d'); rw [restrictToLevel_congr h]
  · show dynamicExponents L j (restrictToLevel j d) = dynamicExponents L j (restrictToLevel j d'); rw [restrictToLevel_congr h]
  · show dynamicAbsExponents L Cq j (restrictToLevel j d) = dynamicAbsExponents L Cq j (restrictToLevel j d'); rw [restrictToLevel_congr h]
  · intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
    · exact (Finset.mem_filter.1 hx).2
    · obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.1 hx
      have hpj := mem_levelIndices.1 hp
      have hmem := dn_mem_L_of_isValid hS hL p (restrictToLevel j d p).1
      rw [hpj] at hmem
      exact monomialUnitWitnesses_subset_normLeOneIn hF (BlockTower.L_mono S.extendedTower S.frame (Nat.zero_le j)) (hL.towerDenominator_spec p _).2.1 hmem
        (addValReal_mem_divisibleValueGroup_of_toIsStandardRings hS _) hx
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
    exact addValReal_mem_divisibleValueGroup_of_toIsStandardRings hS _
  · obtain ⟨p, -, he⟩ := Finset.mem_biUnion.1 he
    rcases Finset.mem_union.1 he with he | he
    · exact absNonzeroExp_pos_mem_divisibleValueGroup (hCq _).1 e he
    · exact absNonzeroExp_pos_mem_divisibleValueGroup (addValReal_mem_divisibleValueGroup_of_toIsStandardRings hS _) e he

noncomputable def staticDynamicConjugateRules (L : TowerChartList S) (Cq : Ω → ℝ) : ChartRequirements S.extendedTower :=
  ((staticRules L).union (dynamicRules L Cq)).union ((conjugateDifferenceRules S.frame S.extendedTower).union (conjugateRootRules S.frame S.extendedTower))

theorem staticDynamicConjugateRules_valid (hS : S.IsStandardRings) {L : TowerChartList S} (hL : L.IsValid) {Cq : Ω → ℝ} (hCq : S.IsCentreBoundAdmissible Cq) :
    (staticDynamicConjugateRules L Cq).WellFormed S.frame := by
  have hT := CodimOne.CurvesInputs.isTower_of_isStdRg hS
  exact ChartRequirements.wellFormed_union (ChartRequirements.wellFormed_union (staticRules_valid hS hL) (dynamicRules_valid hS hL hCq))
    (ChartRequirements.wellFormed_union (conjugateDifferenceRules_valid hS.frame_standard (valueGroupAndRankBounds_of_toIsStandardRings hS) hT) (conjugateRootRules_valid hS.frame_standard (valueGroupAndRankBounds_of_toIsStandardRings hS) hT))

noncomputable def rhoMinusOfData (S : StrictHenselianSetting k Ω E) (d : S.extendedTower.Index → Ω × ℝ) : ℝ := max 0 (⨆ q : S.extendedTower.Index, -(d q).2)

noncomputable def cOmOfData (S : StrictHenselianSetting k Ω E) (Cq : Ω → ℝ) (d : S.extendedTower.Index → Ω × ℝ) : ℝ :=
  (∑ q : S.extendedTower.Index, Cq (d q).1) + rhoMinusOfData S d

theorem rhoNegPart_eq_rhoMinusOfData (c : TowerChart S.frame S.extendedTower) : rhoNegPart S c = rhoMinusOfData S c.dataPairs := rfl

theorem sumCentreBoundsAddRhoNegPart_eq_cOmOfData (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) : sumCentreBoundsAddRhoNegPart S Cq c = cOmOfData S Cq c.dataPairs := rfl

open Classical in

noncomputable def levelZeroExponents (L : TowerChartList S) (Cq : Ω → ℝ) (Mf : (S.extendedTower.Index → Ω × ℝ) → Fin S.dim → ℝ)
    (d : S.extendedTower.Index → Ω × ℝ) : Finset ℝ :=
  Finset.univ.image (fun i => Mf d i) ∪ Finset.univ.image (fun i => Mf d i - L.minScale) ∪
    Finset.univ.image (fun j => |addValReal (S.frame.valueCoord j)| / L.monomialValuationBound) ∪
    L.positiveValues.image (fun γ => γ - ∑ j, |addValReal (S.frame.valueCoord j)| / L.monomialValuationBound) ∪
    ({L.scaleConstant, S.centreBound Cq d, rhoMinusOfData S d, cOmOfData S Cq d} : Finset ℝ) ∪
    Finset.univ.image (fun q => Cq (d q).1) ∪
    Finset.univ.image (fun q => S.centreBound Cq d - (d q).2 - Cq (d q).1) ∪
    Finset.univ.image (fun q => rhoMinusOfData S d + (d q).2) ∪
    Finset.univ.image (fun i => Mf d i - L.scaleConstant - realValuation S L.positiveMonomial)

open Classical in
noncomputable def levelZeroRules (L : TowerChartList S) (Cq : Ω → ℝ) (Mf : (S.extendedTower.Index → Ω × ℝ) → Fin S.dim → ℝ) :
    ChartRequirements S.extendedTower where
  ringElems _ _ := ∅
  latticeExps j d := if j = 0 then (levelZeroExponents L Cq Mf d).filter (· ∈ divisibleValueGroup S.residueField) else ∅
  maxIdealExps j d := if j = 0 then (levelZeroExponents L Cq Mf d).filter (fun N => N ∈ divisibleValueGroup S.residueField ∧ 0 < N) else ∅
  residueConsts _ _ := ∅

theorem levelZeroRules_valid (L : TowerChartList S) (Cq : Ω → ℝ) (Mf : (S.extendedTower.Index → Ω × ℝ) → Fin S.dim → ℝ) :
    (levelZeroRules L Cq Mf).WellFormed S.frame := by
  classical
  refine ⟨fun j => ⟨fun _ _ _ => rfl, fun d d' h => ?_, fun d d' h => ?_, fun _ _ _ => rfl⟩,
    fun j d => by simp [levelZeroRules], fun j d e he => ?_, fun j d e he => ?_, fun j d => by simp [levelZeroRules]⟩
  · simp only [levelZeroRules]; split_ifs with hj
    · subst hj; rw [show d = d' from funext fun p => h p (Nat.zero_le _)]
    · rfl
  · simp only [levelZeroRules]; split_ifs with hj
    · subst hj; rw [show d = d' from funext fun p => h p (Nat.zero_le _)]
    · rfl
  · simp only [levelZeroRules] at he; split_ifs at he with hj
    · exact (Finset.mem_filter.1 he).2
    · simp at he
  · simp only [levelZeroRules] at he; split_ifs at he with hj
    · exact (Finset.mem_filter.1 he).2
    · simp at he

theorem isSupportedAtLevelZero_levelZeroRules (L : TowerChartList S) (Cq : Ω → ℝ) (Mf : (S.extendedTower.Index → Ω × ℝ) → Fin S.dim → ℝ) :
    IsSupportedAtLevelZero (toChartRules (levelZeroRules L Cq Mf)) := by
  intro j hj d
  have hj0 : j ≠ 0 := Nat.pos_iff_ne_zero.1 hj
  simp [toChartRules, levelZeroRules, hj0]

end Foliation.AllRanks.Local.RuleLists
