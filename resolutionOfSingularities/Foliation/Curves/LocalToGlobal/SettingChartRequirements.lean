import Foliation.Curves.LocalToGlobal.ChartExponentChoices

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase Local.Uniformization

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

def toChartRules {T : BlockTower Ω} (ρ : ChartRequirements T) : Local.ThickTowers.RequirementRules T := ⟨ρ.ringElems, ρ.latticeExps, ρ.maxIdealExps, ρ.residueConsts⟩

theorem toChartRules_isAdmissible {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω} {ρ : ChartRequirements T}
    (h : ρ.WellFormed F) : (toChartRules ρ).IsAdmissible F := h

theorem satisfiedBy_of_toChartRules_meets {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω} {ρ : ChartRequirements T}
    {c : TowerChart F T} (h : (toChartRules ρ).Meets c) : ρ.SatisfiedBy c := h

def restrictToLevel (j : ℕ) (d : S.extendedTower.Index → Ω × ℝ) : S.extendedTower.Index → Ω × ℝ := fun p => if p.1.val = j then d p else (0, 0)

theorem restrictToLevel_congr {j : ℕ} {d d' : S.extendedTower.Index → Ω × ℝ} (h : ∀ p : S.extendedTower.Index, j ≤ p.1.val → d p = d' p) :
    restrictToLevel j d = restrictToLevel j d' := by
  funext p; unfold restrictToLevel; split_ifs with hp
  · exact h p (le_of_eq hp.symm)
  · rfl

theorem restrictToLevel_apply_of_eq {j : ℕ} {d : S.extendedTower.Index → Ω × ℝ} {p : S.extendedTower.Index} (hp : p.1.val = j) : restrictToLevel j d p = d p := if_pos hp

def levelIndices (S : StrictHenselianSetting k Ω E) (j : ℕ) : Finset S.extendedTower.Index := Finset.univ.filter (fun p => p.1.val = j)

theorem mem_levelIndices {j : ℕ} {p : S.extendedTower.Index} : p ∈ levelIndices S j ↔ p.1.val = j := by simp [levelIndices]

noncomputable def staticRequirements (Ch : ExpansionChoices S) : ChartRequirements S.extendedTower :=
  (monomialUnitRequirements S.frame S.extendedTower (monomialUnitList Ch)).union (generatorRequirements S.extendedTower Ch.requiredConstants)

theorem staticRequirements_wellFormed (hS : S.IsStandard) {Ch : ExpansionChoices S} (hCh : Ch.IsValid) : (staticRequirements Ch).WellFormed S.frame := by
  have hT := ChartDerivationExponent.isTower_T' hS
  refine ChartRequirements.wellFormed_union (monomialUnitRequirements_wellFormed hS.frame_standard (valueGroupAndRankBounds_of_isStandard hS) hT fun φ hφ => ?_) (generatorRequirements_wellFormed ?_)
  · classical
    have := (Finset.mem_filter.1 (show φ ∈ (monomialUnitListEv Ch).filter (fun h => h ≠ 0 ∧ h ∈ algClosureInCompletion S.residueField) from by
      unfold monomialUnitList at hφ; convert hφ)).2
    rw [ChartDerivationExponent.towerTop_eq_Ka hS]; exact this
  · rw [ChartDerivationExponent.towerTop_eq_Ka hS]; exact hCh.requiredConstants_spec.1

open Classical in
noncomputable def dynamicRingElems (Ch : ExpansionChoices S) (Cq : Ω → ℝ) (j : ℕ) (e : S.extendedTower.Index → Ω × ℝ) : Finset Ω :=
  (((levelIndices S j) ×ˢ (Finset.univ : Finset S.CoordIndex)).image
      (fun q => S.frame.valuePow (Cq (e q.1).1) * derivationToFun (S.coordDerivation q.2) (e q.1).1)).filter
      (fun h => h ∈ normLeOneIn (S.extendedTower.stageField S.frame j)) ∪
    (levelIndices S j).biUnion (fun p => monomialUnitWitnesses S.frame (Ch.towerDenominator p (e p).1))

open Classical in
noncomputable def dynamicLatticeExps (Ch : ExpansionChoices S) (j : ℕ) (e : S.extendedTower.Index → Ω × ℝ) : Finset ℝ :=
  (levelIndices S j).image (fun p => addValReal (Ch.towerDenominator p (e p).1))

open Classical in
noncomputable def dynamicMaxIdealExps (Ch : ExpansionChoices S) (Cq : Ω → ℝ) (j : ℕ) (e : S.extendedTower.Index → Ω × ℝ) : Finset ℝ :=
  (levelIndices S j).biUnion (fun p => absNonzeroExp (Cq (e p).1) ∪ absNonzeroExp (addValReal (Ch.towerDenominator p (e p).1)))

noncomputable def dynamicRequirements (Ch : ExpansionChoices S) (Cq : Ω → ℝ) : ChartRequirements S.extendedTower where
  ringElems j d := dynamicRingElems Ch Cq j (restrictToLevel j d)
  latticeExps j d := dynamicLatticeExps Ch j (restrictToLevel j d)
  maxIdealExps j d := dynamicMaxIdealExps Ch Cq j (restrictToLevel j d)
  residueConsts _ _ := ∅

theorem Dn_mem_L (hS : S.IsStandard) {Ch : ExpansionChoices S} (hCh : Ch.IsValid) (p : S.extendedTower.Index) (a : Ω) :
    Ch.towerDenominator p a ∈ S.extendedTower.stageField S.frame p.1.val := by
  have h1 := (hCh.towerDenominator_spec p a).1
  have hle : Algebra.adjoin k ((S.lowerTowerField p.1.val : Set Ω) ∩ (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪
      {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v})) ≤ (S.lowerTowerField p.1.val).toSubalgebra :=
    Algebra.adjoin_le fun x hx => hx.1
  have h2 : Ch.towerDenominator p a ∈ S.lowerTowerField p.1.val := hle h1
  rw [L_eq_relAlgClosure_fieldOfCoordsBelow hS.frame_standard (ChartDerivationExponent.isTower_T' hS)]
  exact le_relAlgClosure _ h2

theorem dynamicRequirements_wellFormed (hS : S.IsStandard) {Ch : ExpansionChoices S} (hCh : Ch.IsValid) {Cq : Ω → ℝ} (hCq : S.IsCentreBoundAdmissible Cq) :
    (dynamicRequirements Ch Cq).WellFormed S.frame := by
  classical
  have hF := hS.frame_standard.2
  refine ⟨fun j => ⟨fun d d' h => ?_, fun d d' h => ?_, fun d d' h => ?_, fun _ _ _ => rfl⟩,
    fun j d => ?_, fun j d e he => ?_, fun j d e he => ?_, fun j d => by simp [dynamicRequirements]⟩
  · show dynamicRingElems Ch Cq j (restrictToLevel j d) = dynamicRingElems Ch Cq j (restrictToLevel j d'); rw [restrictToLevel_congr h]
  · show dynamicLatticeExps Ch j (restrictToLevel j d) = dynamicLatticeExps Ch j (restrictToLevel j d'); rw [restrictToLevel_congr h]
  · show dynamicMaxIdealExps Ch Cq j (restrictToLevel j d) = dynamicMaxIdealExps Ch Cq j (restrictToLevel j d'); rw [restrictToLevel_congr h]
  · intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
    · exact (Finset.mem_filter.1 hx).2
    · obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.1 hx
      have hpj := mem_levelIndices.1 hp
      have hmem := Dn_mem_L hS hCh p (restrictToLevel j d p).1
      rw [hpj] at hmem
      exact monomialUnitWitnesses_subset_normLeOneIn hF (BlockTower.L_mono S.extendedTower S.frame (Nat.zero_le j)) (hCh.towerDenominator_spec p _).2.1 hmem
        (addValReal_mem_divisibleValueGroup hS _) hx
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
    exact addValReal_mem_divisibleValueGroup hS _
  · obtain ⟨p, -, he⟩ := Finset.mem_biUnion.1 he
    rcases Finset.mem_union.1 he with he | he
    · exact absNonzeroExp_pos_mem_divisibleValueGroup (hCq _).1 e he
    · exact absNonzeroExp_pos_mem_divisibleValueGroup (addValReal_mem_divisibleValueGroup hS _) e he

open Classical in

noncomputable def latticeExpList (Ch : ExpansionChoices S) (Cq : Ω → ℝ) (γ : ℝ) (d : S.extendedTower.Index → Ω × ℝ) : Finset ℝ :=
  ({Ch.scaleConstant, S.centreBound Cq d, Ch.minScale, mBound S Ch Cq d γ, sZero S γ, gammaAddValAStar S γ, 1} : Finset ℝ).filter (· ∈ divisibleValueGroup S.residueField)

open Classical in

noncomputable def exponentCandidates (Ch : ExpansionChoices S) (Cq : Ω → ℝ) (d : S.extendedTower.Index → Ω × ℝ) (s0 M γT : ℝ) : Finset ℝ :=
  ({Ch.scaleConstant, S.centreBound Cq d, |s0|, M} : Finset ℝ) ∪ Finset.univ.image (fun p => Cq (d p).1) ∪
    Finset.univ.image (fun p => S.centreBound Cq d - (d p).2 - Cq (d p).1) ∪
    Finset.univ.image (fun i => S.scaleExponent s0 M i - Ch.minScale) ∪
    Finset.univ.image (fun l => addValReal (S.derivParamResidue l) - S.minParamResidueValuation.toReal) ∪ {M - S.minParamResidueValuation.toReal - Ch.scaleConstant - S.centreBound Cq d} ∪
    Finset.univ.image (fun i => addValReal (S.derivParamLogResidue i) - s0) ∪
    Finset.univ.image (fun l => addValReal (S.connectionCoeff l) - ((S.blockLength l : ℝ) - S.blockPosition l) * s0) ∪
    ({M - S.errorExponent Ch.scaleConstant (S.centreBound Cq d) s0 - s0, γT - S.minSlope.toReal, M - S.dim * |s0| - Ch.scaleConstant - 1} : Finset ℝ) ∪
    Finset.univ.image (fun j => addValReal (S.residueEval (Ch.idealGenerators j)) - 1) ∪
    Finset.univ.image (fun i => |addValReal (S.frame.valueCoord i)| / Ch.monomialValuationBound) ∪ {1 - ∑ i, |addValReal (S.frame.valueCoord i)| / Ch.monomialValuationBound}

theorem mem_exponentCandidates_of_mem_baseChartExponents {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ} {N : ℝ}
    (hN : N ∈ S.baseChartExponents Ch Cq c s0 M γT) : N ∈ exponentCandidates Ch Cq c.dataPairs s0 M γT := by
  classical
  simp only [StrictHenselianSetting.baseChartExponents, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq] at hN
  simp only [exponentCandidates, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  rcases hN with (((((rfl | rfl | rfl | rfl) | ⟨p, rfl | rfl⟩) | ⟨i, rfl⟩) | hN) | hN) | hN
  · tauto
  · tauto
  · tauto
  · tauto
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))))))
  · obtain ⟨-, ⟨l, -, -, rfl⟩ | rfl⟩ := hN
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
  · obtain ⟨-, ⟨i, -, -, rfl⟩ | ⟨l, -, -, rfl⟩ | rfl | ⟨-, -, rfl⟩⟩ := hN
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
  · rcases hN with rfl | ⟨j, -, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
    · exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr rfl

open Classical in
noncomputable def levelZeroRequirements (Ch : ExpansionChoices S) (Cq : Ω → ℝ) (γ : ℝ) : ChartRequirements S.extendedTower where
  ringElems _ _ := ∅
  latticeExps j d := if j = 0 then latticeExpList Ch Cq γ d else ∅
  maxIdealExps j d := if j = 0 then (exponentCandidates Ch Cq d (sZero S γ) (mBound S Ch Cq d γ) (gammaAddValAStar S γ)).filter
                (fun N => N ∈ divisibleValueGroup S.residueField ∧ 0 < N) else ∅
  residueConsts _ _ := ∅

theorem levelZeroRequirements_wellFormed (Ch : ExpansionChoices S) (Cq : Ω → ℝ) (γ : ℝ) : (levelZeroRequirements Ch Cq γ).WellFormed S.frame := by
  classical
  refine ⟨fun j => ⟨fun _ _ _ => rfl, fun d d' h => ?_, fun d d' h => ?_, fun _ _ _ => rfl⟩,
    fun j d => by simp [levelZeroRequirements], fun j d e he => ?_, fun j d e he => ?_, fun j d => by simp [levelZeroRequirements]⟩
  · simp only [levelZeroRequirements]; split_ifs with hj
    · subst hj; rw [show d = d' from funext fun p => h p (Nat.zero_le _)]
    · rfl
  · simp only [levelZeroRequirements]; split_ifs with hj
    · subst hj; rw [show d = d' from funext fun p => h p (Nat.zero_le _)]
    · rfl
  · simp only [levelZeroRequirements] at he; split_ifs at he with hj
    · exact (Finset.mem_filter.1 he).2
    · simp at he
  · simp only [levelZeroRequirements] at he; split_ifs at he with hj
    · exact (Finset.mem_filter.1 he).2
    · simp at he

noncomputable def settingRequirements (Ch : ExpansionChoices S) (Cq : Ω → ℝ) (γ : ℝ) : ChartRequirements S.extendedTower :=
  ((staticRequirements Ch).union (centreDiffRequirements S.frame S.extendedTower)).union ((dynamicRequirements Ch Cq).union (levelZeroRequirements Ch Cq γ))

theorem settingRequirements_wellFormed (hS : S.IsStandard) {Ch : ExpansionChoices S} (hCh : Ch.IsValid) {Cq : Ω → ℝ} (hCq : S.IsCentreBoundAdmissible Cq) (γ : ℝ) :
    (settingRequirements Ch Cq γ).WellFormed S.frame :=
  ChartRequirements.wellFormed_union (ChartRequirements.wellFormed_union (staticRequirements_wellFormed hS hCh)
    (centreDiffRequirements_wellFormed hS.frame_standard (valueGroupAndRankBounds_of_isStandard hS) (ChartDerivationExponent.isTower_T' hS)))
    (ChartRequirements.wellFormed_union (dynamicRequirements_wellFormed hS hCh hCq) (levelZeroRequirements_wellFormed Ch Cq γ))

theorem gammaOnlyAtLevelZero_settingRequirements (Ch : ExpansionChoices S) (Cq : Ω → ℝ) : GammaOnlyAtLevelZero (fun γ => toChartRules (settingRequirements Ch Cq γ)) := by
  intro γ γ' j hj
  have hj0 : j ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext d <;> simp [toChartRules, settingRequirements, ChartRequirements.union, levelZeroRequirements, hj0]

end Foliation.Curves.LocalToGlobal
