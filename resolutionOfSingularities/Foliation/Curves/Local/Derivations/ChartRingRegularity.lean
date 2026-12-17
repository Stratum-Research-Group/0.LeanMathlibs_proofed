import Foliation.Curves.Local.Derivations.ChartCoordinates

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem isIntegrallyClosed_intermediateField_toSubalgebra (E : IntermediateField k Ω) :
    IsIntegrallyClosed E.toSubalgebra := by
  let φ : E ≃+* E.toSubalgebra :=
    { toFun := fun a => ⟨a.1, a.2⟩
      invFun := fun b => ⟨b.1, b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegrallyClosed.of_equiv φ

namespace TowerChart

variable (c : TowerChart F T)

noncomputable def coordinatesFin (j : ℕ) : Fin (Fintype.card (ChartCoordIndex F T j)) → Ω :=
  c.coordinates j ∘ (Fintype.equivFin (ChartCoordIndex F T j)).symm

theorem range_coordinatesFin (j : ℕ) : Set.range (c.coordinatesFin j) = Set.range c.monomial ∪ c.lowerBlockCoordSet j := by
  rw [coordinatesFin, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, range_coordinates]

theorem kap_union_range_coordinatesFin (j : ℕ) :
    (c.residueField : Set Ω) ∪ Set.range (c.coordinatesFin j) = (c.residueField : Set Ω) ∪ Set.range c.monomial ∪ c.lowerBlockCoordSet j := by
  rw [c.range_coordinatesFin, Set.union_assoc]

theorem algebraicIndependent_coordinatesFin (h : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart) {j : ℕ}
    (hj : j ≤ T.numBlocks) : AlgebraicIndependent c.residueField (c.coordinatesFin j) :=
  (c.algebraicIndependent_coordinates h hL1 hT hc j hj).comp _ (Fintype.equivFin (ChartCoordIndex F T j)).symm.injective

theorem norm_coordinatesFin_lt_one (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) (j : ℕ) (i : Fin (Fintype.card (ChartCoordIndex F T j))) :
    ‖c.coordinatesFin j i‖ < 1 := by
  simp only [coordinatesFin, Function.comp_apply]
  rcases (Fintype.equivFin (ChartCoordIndex F T j)).symm i with i' | ⟨p, -⟩
  · exact c.norm_xp_lt hF hc.isBaseChart i'
  · exact c.norm_u_lt_one hF hc p

theorem generators_subset_normLeOneIn (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) (j : ℕ) :
    (c.residueField : Set Ω) ∪ Set.range c.monomial ∪ c.lowerBlockCoordSet j ⊆ normLeOneIn (T.stageField F j) := by
  intro s hs
  refine ⟨?_, c.norm_generators_le_one hF hc j s hs⟩
  rcases hs with (hs | ⟨i, rfl⟩) | ⟨p, hp, rfl⟩
  · exact c.kap_le_L hc j hs
  · exact T.L_mono F (Nat.zero_le j) (xpow_mem_frameFieldAlgClosure hF (hc.isBaseChart.exponent_mem i))
  · exact T.L_mono F hp (c.u_mem_L hF hc p)

theorem R_isRegularLocalHenselisation (h : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hE2a : HenselizationInIsHenselizationOfNormal K) (hE2d : HenselizationInPolynomialRegularLocal K) (hE2e : HenselizationInUnionAbsorbs K)
    (hT : T.IsBlockTower F) (hc : c.IsTowerChart) (j : ℕ) (hj : j ≤ T.numBlocks) :
    (c.stageRing j : Set Ω) ⊆ normLeOneIn (T.stageField F j) ∧ IsDominatedHenselianSubring (c.stageRing j) ∧
      IsHenselizationOf (Algebra.adjoin k ((c.residueField : Set Ω) ∪ Set.range c.monomial ∪
          {v | ∃ p : T.Index, p.1.val < j ∧ c.normalizedCoord p = v})) (c.stageRing j) ∧
      IsNoetherianRing (c.stageRing j) ∧ IsLocalRing (c.stageRing j) ∧ IsRegularLocalRing (c.stageRing j) ∧
      IsIntegrallyClosed (c.stageRing j) ∧
      (∀ s : c.stageRing j, ‖(s : Ω)‖ < 1 ↔ s ∈ Ideal.span {s' : c.stageRing j | (∃ i, (s' : Ω) = c.monomial i) ∨
          ∃ p : T.Index, p.1.val < j ∧ (s' : Ω) = c.normalizedCoord p}) ∧
      ringKrullDim (c.stageRing j) = ((F.valueRank + Fintype.card {p : T.Index // p.1.val < j} : ℕ) : WithBot ℕ∞) ∧
      (c.residueField : Set Ω) ⊆ c.stageRing j ∧ (∀ h ∈ c.stageRing j, ∃ κ ∈ c.residueField, ‖h - κ‖ < 1) := by
  have hF := h.2
  haveI := h.1.2.2.isAlgClosed
  have hk := norm_algebraMap_le_one_of_isCompletedAlgClosureSetup h.1.2.2
  have hR := c.R_eq_henselizationIn h hE2e hc j hj

  set X : Set Ω := (c.residueField : Set Ω) ∪ Set.range c.monomial ∪ c.lowerBlockCoordSet j with hXdef
  have hXU : X = (c.residueField : Set Ω) ∪ Set.range c.monomial ∪
      {v | ∃ p : T.Index, p.1.val < j ∧ c.normalizedCoord p = v} := rfl
  have hSle : ∀ s ∈ Algebra.adjoin k X, ‖s‖ ≤ 1 := by
    intro s hs
    have : Algebra.adjoin k X ≤ integerSubalgebra (⊤ : IntermediateField k Ω) hk :=
      Algebra.adjoin_le fun x hx => ⟨trivial, c.norm_generators_le_one hF hc j x hx⟩
    exact (this hs).2
  have hzI := c.algebraicIndependent_coordinatesFin h hL1 hT hc hj
  have hSic : IsIntegrallyClosed (Algebra.adjoin k X) := by
    haveI := isIntegrallyClosed_intermediateField_toSubalgebra c.residueField
    have := isIntegrallyClosed_adjoin_union_algebraicIndependent (B := c.residueField.toSubalgebra)
      (algebraicIndependent_of_coe_subset (B := c.residueField.toSubalgebra) (L := c.residueField) (fun x hx => hx) hzI)
    have hset : ((c.residueField.toSubalgebra : Set Ω) ∪ Set.range (c.coordinatesFin j)) = X := c.kap_union_range_coordinatesFin j
    rw [hset] at this
    exact this
  have hHens := hE2a h.1 (Algebra.adjoin k X) hSle hSic
  rw [henselizationIn_adjoin] at hHens
  have hD := hE2d h.1 c.residueField _ (c.coordinatesFin j) (fun a ha ha0 => c.norm_eq_one_of_mem_kap hF hc ha ha0) hzI
    (c.norm_coordinatesFin_lt_one hF hc j)
  rw [c.kap_union_range_coordinatesFin j] at hD
  obtain ⟨hNoeth, hLoc, hReg, hMax, hDim, hIC, hRes⟩ := hD
  have hsub : (c.stageRing j : Set Ω) ⊆ normLeOneIn (T.stageField F j) := by
    intro x hx
    rw [hR] at hx
    exact henselizationIn_le (c.generators_subset_normLeOneIn hF hc j)
      (isDominatedHenselianSubring_integerSubalgebra (isBaseField_L_of_isTower hF hT j).1 hk) hx
  have hkap : (c.residueField : Set Ω) ⊆ c.stageRing j := c.kap_subset_R j
  rw [hR] at hkap hsub ⊢
  rw [← hXU]
  refine ⟨hsub, hHens.2.1, hHens, hNoeth, hLoc, hReg, hIC, ?_, ?_, hkap, hRes⟩
  · intro s
    rw [hMax s]
    have hset : {s' : henselizationIn k X | ∃ i, (s' : Ω) = c.coordinatesFin j i} =
        {s' : henselizationIn k X | (∃ i, (s' : Ω) = c.monomial i) ∨
          ∃ p : T.Index, p.1.val < j ∧ (s' : Ω) = c.normalizedCoord p} := by
      ext s'
      simp only [Set.mem_setOf_eq]
      have := congrArg (fun S : Set Ω => (s' : Ω) ∈ S) (c.range_coordinatesFin j)
      simp only [Set.mem_range, Set.mem_union, lowerBlockCoordSet, Set.mem_setOf_eq] at this
      rw [eq_iff_iff] at this
      constructor
      · rintro ⟨i, hi⟩
        rcases this.1 ⟨i, hi.symm⟩ with ⟨i', hi'⟩ | ⟨p, hp, hp'⟩
        · exact Or.inl ⟨i', hi'.symm⟩
        · exact Or.inr ⟨p, hp, hp'.symm⟩
      · rintro (⟨i, hi⟩ | ⟨p, hp, hp'⟩)
        · obtain ⟨i', hi'⟩ := this.2 (Or.inl ⟨i, hi.symm⟩); exact ⟨i', hi'.symm⟩
        · obtain ⟨i', hi'⟩ := this.2 (Or.inr ⟨p, hp, hp'.symm⟩); exact ⟨i', hi'.symm⟩
    rw [hset]
  · rw [hDim, Fintype.card_sum, Fintype.card_fin]

end TowerChart

end Foliation.Curves.Local.Derivations
