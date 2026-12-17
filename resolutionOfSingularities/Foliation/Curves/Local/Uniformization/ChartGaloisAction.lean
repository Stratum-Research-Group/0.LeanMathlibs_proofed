import Foliation.Curves.Local.Uniformization.DescentRequirements
import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall

open scoped NNReal

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization

section Defs

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

noncomputable def centreConjugates (c : TowerChart F T) : Set Ω := ⋃ p : T.Index, (↑(conjugates (fieldOfCoordsBelow F T p.1) (c.center p)) : Set Ω)

noncomputable def chartGaloisField (c : TowerChart F T) : IntermediateField K Ω :=
  IntermediateField.adjoin K (Set.range c.monomial ∪ {ζ | ζ ^ coordLatticeIndex c = 1} ∪ centreConjugates c)

def chartGaloisRingSet (c : TowerChart F T) : Set Ω := {z | z ∈ c.stageRing T.numBlocks ∧ z ∈ chartGaloisField c}

noncomputable def chartGaloisAct {c : TowerChart F T} (σ : chartGaloisField c ≃ₐ[K] chartGaloisField c) (z : Ω) : Ω := by
  classical exact if h : z ∈ chartGaloisField c then ((σ ⟨z, h⟩ : chartGaloisField c) : Ω) else z

structure DescentConditions (c : TowerChart F T) (G : Finset Ω) : Prop where
  isTower : T.IsBlockTower F
  towerCoord_mem : ∀ p : T.Index, T.elemAt p ∈ K
  isChart : c.IsTowerChart
  centre_sub_conjugate_isMonomialTimesUnit : ∀ p : T.Index, ∀ a' ∈ conjugates (fieldOfCoordsBelow F T p.1) (c.center p), a' ≠ c.center p →
                                            c.IsMonomialTimesUnit p.1 (addValReal (c.center p - a')) (c.center p - a') ∧
                                            F.valuePow |addValReal (F.valuePow (-c.radius p) * (c.center p - a'))| ∈ c.stageRing 0 ∧
                                            c.IsMonomialTimesUnit p.1 (addValReal (F.valuePow (-c.radius p) * (c.center p - a'))) (F.valuePow (-c.radius p) * (c.center p - a'))
  generators_mem_adjoin : (↑G : Set Ω) ⊆ c.stageRing T.numBlocks ∧ K ≤ IntermediateField.adjoin k (↑G : Set Ω)
  hasCoordIndexRootsOfUnity : HasCoordIndexRootsOfUnity c

end Defs

section Helpers

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem mem_chartGaloisField_of_mem (c : TowerChart F T) {z : Ω} (hz : z ∈ K) : z ∈ chartGaloisField c :=
  (chartGaloisField c).algebraMap_mem ⟨z, hz⟩

theorem mem_chartGaloisField_of_generator (c : TowerChart F T) {z : Ω}
    (hz : z ∈ Set.range c.monomial ∪ {ζ | ζ ^ coordLatticeIndex c = 1} ∪ centreConjugates c) : z ∈ chartGaloisField c :=
  IntermediateField.subset_adjoin _ _ hz

theorem chartGaloisAct_coe {c : TowerChart F T} (σ : chartGaloisField c ≃ₐ[K] chartGaloisField c) (w : chartGaloisField c) :
    chartGaloisAct σ (w : Ω) = ((σ w : chartGaloisField c) : Ω) := by
  unfold chartGaloisAct; rw [dif_pos w.2]

theorem chartGaloisAct_of_mem_base {c : TowerChart F T} (σ : chartGaloisField c ≃ₐ[K] chartGaloisField c) {z : Ω} (hz : z ∈ K) :
    chartGaloisAct σ z = z := by
  have e : (⟨z, mem_chartGaloisField_of_mem c hz⟩ : chartGaloisField c) = algebraMap K (chartGaloisField c) ⟨z, hz⟩ := Subtype.ext rfl
  rw [show z = ((⟨z, mem_chartGaloisField_of_mem c hz⟩ : chartGaloisField c) : Ω) from rfl, chartGaloisAct_coe, e, σ.commutes]

theorem aeval_map_inclusion {E E' : IntermediateField k Ω} (h : E ≤ E') (p : Polynomial E) (y : Ω) :
    Polynomial.aeval y (p.map (IntermediateField.inclusion h).toRingHom) = Polynomial.aeval y p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

theorem mem_conjugates_iff {E : IntermediateField k Ω} {a y : Ω} (ha : IsIntegral E a) :
    y ∈ conjugates E a ↔ Polynomial.aeval y (minpoly E a) = 0 := by
  classical
  unfold conjugates
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero ha)),
    Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]

theorem xpow_mem_of_mem_coordValueSubgroup (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ coordValueSubgroup F) :
    F.valuePow γ ∈ K ∧ γ ∈ divisibleValueGroup K := by
  induction hγ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨by rw [hF.valuePow_valueCoord]; exact hF.valueCoord_mem i, addValReal_x_mem_divisibleValueGroup hF i⟩
  | zero => exact ⟨by rw [xpow_zero hF]; exact K.one_mem, zero_mem _⟩
  | add x y _ _ hx hy =>
    exact ⟨by rw [hF.valuePow_add x hx.2 y hy.2]; exact K.mul_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  | neg x _ hx => exact ⟨by rw [xpow_neg hF hx.2]; exact K.inv_mem hx.1, neg_mem hx.2⟩

theorem chartParam_pow_coordLatticeIndex_mem (hstd : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) (i : Fin F.valueRank) :
    c.monomial i ^ coordLatticeIndex c ∈ K := by
  have hF := hstd.2
  have h1 := coordLatticeIndex_smul_mem_coordValueSubgroup hstd hc (AddSubgroup.subset_closure ⟨i, rfl⟩ : c.exponent i ∈ c.lattice)
  have h2 := (xpow_mem_of_mem_coordValueSubgroup hF h1).1
  rwa [xpow_zsmul hF (hc.isBaseChart.exponent_mem i), zpow_natCast] at h2

theorem chartParam_ne_zero (hstd : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) (i : Fin F.valueRank) : c.monomial i ≠ 0 :=
  hstd.2.valuePow_ne_zero _ (hc.isBaseChart.exponent_mem i)

theorem exists_intCoeffs_of_mem_lattice {c : TowerChart F T} {ρ : ℝ} (hρ : ρ ∈ c.lattice) :
    ∃ m : Fin F.valueRank → ℤ, ρ = ∑ i, (m i : ℝ) * c.exponent i := by
  classical
  induction hρ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨Pi.single i 1, ?_⟩
    simp [Pi.single_apply]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    exact ⟨m + n, by simp [add_mul, Finset.sum_add_distrib]⟩
  | neg x _ hx =>
    obtain ⟨m, rfl⟩ := hx
    exact ⟨-m, by simp [Finset.sum_neg_distrib]⟩

theorem xpow_intCombination_eq_prod (hF : F.IsMonomialFrame) {c : TowerChart F T} (hc : c.IsTowerChart) (m : Fin F.valueRank → ℤ) :
    F.valuePow (∑ i, (m i : ℝ) * c.exponent i) = ∏ i, c.monomial i ^ m i ∧
      (∑ i, (m i : ℝ) * c.exponent i) ∈ divisibleValueGroup K := by
  classical
  suffices h : ∀ s : Finset (Fin F.valueRank), F.valuePow (∑ i ∈ s, (m i : ℝ) * c.exponent i) = ∏ i ∈ s, c.monomial i ^ m i ∧
      (∑ i ∈ s, (m i : ℝ) * c.exponent i) ∈ divisibleValueGroup K from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [xpow_zero hF, zero_mem]
  | insert a s ha ih =>
    have hg : (m a : ℝ) * c.exponent a ∈ divisibleValueGroup K := by
      rw [← zsmul_eq_mul]; exact zsmul_mem (hc.isBaseChart.exponent_mem a) _
    rw [Finset.sum_insert ha, Finset.prod_insert ha, hF.valuePow_add _ hg _ ih.2, ih.1, ← zsmul_eq_mul,
      xpow_zsmul hF (hc.isBaseChart.exponent_mem a)]
    exact ⟨rfl, add_mem (by rw [zsmul_eq_mul]; exact hg) ih.2⟩

theorem mem_ring_of_mem_kap (c : TowerChart F T) {z : Ω} (hz : z ∈ c.residueField) : z ∈ c.stageRing T.numBlocks :=
  ring_monotone c (Nat.zero_le _) (self_subset_henselizationIn _ (Or.inl hz))

theorem chartGaloisAct_centre_mem_conjugates (hstd : IsStandardFramedSetup K F) {c : TowerChart F T} {G : Finset Ω} (h : DescentConditions c G)
    (σ : chartGaloisField c ≃ₐ[K] chartGaloisField c) (p : T.Index) (haK : c.center p ∈ chartGaloisField c) :
    chartGaloisAct σ (c.center p) ∈ conjugates (fieldOfCoordsBelow F T p.1) (c.center p) := by
  have hEK := fieldOfCoordsBelow_le hstd h.towerCoord_mem p.1
  have hint : IsIntegral (fieldOfCoordsBelow F T p.1) (c.center p) := by
    have := (h.isChart.isBlockData p.1 p.2).1
    rw [L_eq_relAlgClosure_fieldOfCoordsBelow hstd h.isTower, mem_relAlgClosure_iff] at this
    exact this
  rw [mem_conjugates_iff hint, ← aeval_map_inclusion hEK]
  set Q := (minpoly (fieldOfCoordsBelow F T p.1) (c.center p)).map (IntermediateField.inclusion hEK).toRingHom
  have hval : ∀ w : chartGaloisField c, Polynomial.aeval (w : Ω) Q = ((Polynomial.aeval w Q : chartGaloisField c) : Ω) :=
    fun w => Polynomial.aeval_algHom_apply (chartGaloisField c).val w Q
  have h1 : Polynomial.aeval (⟨c.center p, haK⟩ : chartGaloisField c) Q = 0 := by
    apply Subtype.val_injective
    rw [← hval]
    simp only [Q, aeval_map_inclusion, minpoly.aeval]
    rfl
  have h2 : Polynomial.aeval (σ ⟨c.center p, haK⟩) Q = 0 := by
    rw [Polynomial.aeval_algHom_apply σ, h1, map_zero]
  rw [show c.center p = ((⟨c.center p, haK⟩ : chartGaloisField c) : Ω) from rfl, chartGaloisAct_coe, hval, h2]
  rfl

end Helpers

section Main

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem finiteDimensional_isGalois_chartGaloisField (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F) {c : TowerChart F T} {G : Finset Ω}
    (h : DescentConditions c G) :
    FiniteDimensional K (chartGaloisField c) ∧ IsGalois K (chartGaloisField c) ∧
      (chartGaloisField c).restrictScalars k ≤ IntermediateField.adjoin k (c.stageRing T.numBlocks : Set Ω) := by
  classical
  letI : Algebra K Ω := K.toAlgebra
  letI : Module.IsTorsionFree K Ω := DivisionSemiring.to_moduleIsTorsionFree
  have hF := hstd.2
  have hCZ := hstd.1.1
  have : IsAlgClosed Ω := hstd.1.2.2.isAlgClosed
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hc := h.isChart
  have hN : 0 < coordLatticeIndex c := coordLatticeIndex_pos hstd hc
  have hEK : ∀ q : T.Index, fieldOfCoordsBelow F T q.1 ≤ K := fun q => fieldOfCoordsBelow_le hstd h.towerCoord_mem q.1
  have haInt : ∀ q : T.Index, IsIntegral (fieldOfCoordsBelow F T q.1) (c.center q) := fun q => by
    have := (hc.isBlockData q.1 q.2).1
    rw [L_eq_relAlgClosure_fieldOfCoordsBelow hstd h.isTower, mem_relAlgClosure_iff] at this
    exact this
  let pol : Unit ⊕ Fin F.valueRank ⊕ T.Index → Polynomial K :=
    Sum.elim (fun _ => Polynomial.X ^ coordLatticeIndex c - Polynomial.C 1)
      (Sum.elim (fun i => Polynomial.X ^ coordLatticeIndex c - Polynomial.C ⟨c.monomial i ^ coordLatticeIndex c, chartParam_pow_coordLatticeIndex_mem hstd hc i⟩)
        (fun q => (minpoly (fieldOfCoordsBelow F T q.1) (c.center q)).map (IntermediateField.inclusion (hEK q)).toRingHom))
  have hpol0 : ∀ i, pol i ≠ 0 := by
    rintro (_ | i | q)
    · exact Polynomial.X_pow_sub_C_ne_zero hN _
    · exact Polynomial.X_pow_sub_C_ne_zero hN _
    · exact Polynomial.map_ne_zero (minpoly.ne_zero (haInt q))
  let P : Polynomial K := ∏ i, pol i
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hpol0 i
  have hPset : P.rootSet Ω = ⋃ i ∈ (Finset.univ : Finset (Unit ⊕ Fin F.valueRank ⊕ T.Index)), (pol i).rootSet Ω :=
    Polynomial.rootSet_prod pol Finset.univ hP0
  have hEq : chartGaloisField c = IntermediateField.adjoin K (P.rootSet Ω) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.2
      intro z hz
      apply IntermediateField.subset_adjoin
      rw [hPset, Set.mem_iUnion₂]
      rcases hz with (⟨i, rfl⟩ | hz) | hz
      · refine ⟨Sum.inr (Sum.inl i), Finset.mem_univ _, ?_⟩
        rw [Polynomial.mem_rootSet]
        refine ⟨hpol0 _, ?_⟩
        simp only [pol, Sum.elim_inr, Sum.elim_inl, map_sub, map_pow, Polynomial.aeval_X,
          Polynomial.aeval_C, IntermediateField.algebraMap_apply, sub_self]
      · refine ⟨Sum.inl (), Finset.mem_univ _, ?_⟩
        rw [Polynomial.mem_rootSet]
        refine ⟨hpol0 _, ?_⟩
        have hz' : z ^ coordLatticeIndex c = 1 := hz
        simp only [pol, Sum.elim_inl, map_sub, map_pow, Polynomial.aeval_X,
          map_one, hz', sub_self]
      · obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hz
        refine ⟨Sum.inr (Sum.inr q), Finset.mem_univ _, ?_⟩
        rw [Polynomial.mem_rootSet]
        refine ⟨hpol0 _, ?_⟩
        simp only [pol, Sum.elim_inr]
        rw [aeval_map_inclusion]
        exact (mem_conjugates_iff (haInt q)).1 hq
    · apply IntermediateField.adjoin_le_iff.2
      intro z hz
      rw [hPset, Set.mem_iUnion₂] at hz
      obtain ⟨i, -, hz⟩ := hz
      rw [Polynomial.mem_rootSet] at hz
      obtain ⟨-, hz⟩ := hz
      rcases i with _ | i | q
      · simp only [pol, Sum.elim_inl, map_sub, map_pow, Polynomial.aeval_X,
          map_one, sub_eq_zero] at hz
        exact mem_chartGaloisField_of_generator c (Or.inl (Or.inr hz))
      · simp only [pol, Sum.elim_inr, Sum.elim_inl, map_sub, map_pow, Polynomial.aeval_X,
          Polynomial.aeval_C, IntermediateField.algebraMap_apply, sub_eq_zero] at hz
        have hx0 := chartParam_ne_zero hstd hc i
        have hζ : (z / c.monomial i) ^ coordLatticeIndex c = 1 := by
          rw [div_pow, hz, div_self (pow_ne_zero _ hx0)]
        have e : z = (z / c.monomial i) * c.monomial i := by field_simp
        rw [e]
        exact (chartGaloisField c).mul_mem (mem_chartGaloisField_of_generator c (Or.inl (Or.inr hζ)))
          (mem_chartGaloisField_of_generator c (Or.inl (Or.inl ⟨i, rfl⟩)))
      · simp only [pol, Sum.elim_inr] at hz
        rw [aeval_map_inclusion] at hz
        exact mem_chartGaloisField_of_generator c (Or.inr (Set.mem_iUnion.2 ⟨q, (mem_conjugates_iff (haInt q)).2 hz⟩))

  have hKE : K ≤ IntermediateField.adjoin k (c.stageRing T.numBlocks : Set Ω) :=
    h.generators_mem_adjoin.2.trans (IntermediateField.adjoin_le_iff.2 fun g hg =>
      IntermediateField.subset_adjoin _ _ (h.generators_mem_adjoin.1 hg))
  set E := IntermediateField.adjoin k (c.stageRing T.numBlocks : Set Ω) with hE
  have hRE : ∀ z ∈ c.stageRing T.numBlocks, z ∈ E := fun z hz => IntermediateField.subset_adjoin _ _ hz
  have hfrac : chartGaloisField c ≤ IntermediateField.extendScalars hKE := by
    apply IntermediateField.adjoin_le_iff.2
    intro v hv
    show v ∈ E
    rcases hv with (⟨i, rfl⟩ | hv) | hv
    · exact hRE _ (chartParam_mem_ring c i _)
    · exact hRE _ (mem_ring_of_mem_kap c (h.hasCoordIndexRootsOfUnity v hv))
    · obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hv
      have haE : c.center q ∈ E := by
        obtain ⟨n, hn⟩ := hc.center_mem q
        have hxp0 : c.monomialProd ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => chartParam_ne_zero hstd hc i
        have hxpE : c.monomialProd ∈ E := hRE _ (prod_mem fun i _ => chartParam_mem_ring c i _)
        have e : c.center q = (c.monomialProd ^ n * c.center q) / c.monomialProd ^ n := by
          field_simp
        rw [e]
        exact div_mem (hRE _ (ring_monotone c (le_of_lt q.1.isLt) hn)) (pow_mem hxpE n)
      by_cases hva : v = c.center q
      · rw [hva]; exact haE
      · obtain ⟨hne, hγL, hm1, -, habs⟩ := (h.centre_sub_conjugate_isMonomialTimesUnit q v hq hva).1
        have hγ := mem_divisibleValueGroup_of_mem_lat hc hγL
        have hxE : F.valuePow (-addValReal (c.center q - v)) ∈ E := by
          rcases le_or_gt 0 (addValReal (c.center q - v)) with h0 | h0
          · rw [xpow_neg hF hγ, ← abs_of_nonneg h0]
            exact inv_mem (hRE _ (ring_monotone c (Nat.zero_le _) habs))
          · rw [← abs_of_neg h0]
            exact hRE _ (ring_monotone c (Nat.zero_le _) habs)
        have hx0 : F.valuePow (-addValReal (c.center q - v)) ≠ 0 := hF.valuePow_ne_zero _ (neg_mem hγ)
        have hdE : c.center q - v ∈ E := by
          have e : c.center q - v = (F.valuePow (-addValReal (c.center q - v)) * (c.center q - v)) * (F.valuePow (-addValReal (c.center q - v)))⁻¹ := by
            field_simp
          rw [e]
          exact mul_mem (hRE _ (ring_monotone c (le_of_lt q.1.isLt) hm1)) (inv_mem hxE)
        have : v = c.center q - (c.center q - v) := by ring
        rw [this]
        exact sub_mem haE hdE
  have hsplit : Polynomial.IsSplittingField K (IntermediateField.adjoin K (P.rootSet Ω)) P :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  refine ⟨?_, ?_, ?_⟩
  · rw [hEq]; exact Polynomial.IsSplittingField.finiteDimensional _ P
  · rw [hEq]
    have : FiniteDimensional K (IntermediateField.adjoin K (P.rootSet Ω)) :=
      Polynomial.IsSplittingField.finiteDimensional _ P
    have : Normal K (IntermediateField.adjoin K (P.rootSet Ω)) := Normal.of_isSplittingField P
    have : Algebra.IsIntegral K (IntermediateField.adjoin K (P.rootSet Ω)) :=
      Algebra.IsIntegral.of_finite _ _
    exact isGalois_iff.2 ⟨inferInstance, inferInstance⟩
  · intro z hz
    exact hfrac ((IntermediateField.mem_restrictScalars k).1 hz)

theorem chartGaloisAct_on_params (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F) (hC7 : ChartRingsRegularHenselisation K F) {c : TowerChart F T} {G : Finset Ω}
    (h : DescentConditions c G) (σ : chartGaloisField c ≃ₐ[K] chartGaloisField c) :
    (∀ j, F.residueCoord j ∈ chartGaloisField c ∧ chartGaloisAct σ (F.residueCoord j) = F.residueCoord j) ∧
    ∃ ζ : Fin F.valueRank → Ω, (∀ i, ζ i ^ coordLatticeIndex c = 1) ∧
      (∀ i, c.monomial i ∈ chartGaloisField c ∧ chartGaloisAct σ (c.monomial i) = ζ i * c.monomial i) ∧
      (∀ m : Fin F.valueRank → ℤ, F.valuePow (∑ i, (m i : ℝ) * c.exponent i) ∈ chartGaloisField c ∧
        chartGaloisAct σ (F.valuePow (∑ i, (m i : ℝ) * c.exponent i)) =
          (∏ i, ζ i ^ m i) * F.valuePow (∑ i, (m i : ℝ) * c.exponent i)) ∧
      ∀ p : T.Index, c.normalizedCoord p ∈ chartGaloisField c ∧ c.center p ∈ chartGaloisField c ∧
        chartGaloisAct σ (c.center p) ∈ conjugates (fieldOfCoordsBelow F T p.1) (c.center p) ∧
        ∃ m : Fin F.valueRank → ℤ, c.radius p = ∑ i, (m i : ℝ) * c.exponent i ∧
          chartGaloisAct σ (F.valuePow (c.radius p)) = (∏ i, ζ i ^ m i) * F.valuePow (c.radius p) ∧
          chartGaloisAct σ (c.normalizedCoord p) = (∏ i, ζ i ^ m i)⁻¹ *
            (c.normalizedCoord p + F.valuePow (-c.radius p) * (c.center p - chartGaloisAct σ (c.center p))) ∧
          (F.valuePow (-c.radius p) * (c.center p - chartGaloisAct σ (c.center p)) = 0 ∨
            c.IsMonomialTimesUnit p.1 (addValReal (F.valuePow (-c.radius p) * (c.center p - chartGaloisAct σ (c.center p))))
              (F.valuePow (-c.radius p) * (c.center p - chartGaloisAct σ (c.center p)))) ∧
          (0 ≤ addVal (F.valuePow (-c.radius p) * (c.center p - chartGaloisAct σ (c.center p))) → chartGaloisAct σ (c.normalizedCoord p) ∈ chartGaloisRingSet c) ∧
          (addVal (F.valuePow (-c.radius p) * (c.center p - chartGaloisAct σ (c.center p))) < 0 →
            (chartGaloisAct σ (c.normalizedCoord p))⁻¹ = (∏ i, ζ i ^ m i) * (F.valuePow (-c.radius p) * (c.center p - chartGaloisAct σ (c.center p)))⁻¹ /
              (1 + (F.valuePow (-c.radius p) * (c.center p - chartGaloisAct σ (c.center p)))⁻¹ * c.normalizedCoord p) ∧
            (chartGaloisAct σ (c.normalizedCoord p))⁻¹ ∈ chartGaloisRingSet c) := by
  classical
  have hF := hstd.2
  have : IsUltrametricDist Ω := hstd.1.2.1
  have hc := h.isChart
  obtain ⟨-, hH, -⟩ := (hC7 T h.isTower c hc).2 T.numBlocks le_rfl
  let X : Fin F.valueRank → chartGaloisField c := fun i => ⟨c.monomial i, mem_chartGaloisField_of_generator c (Or.inl (Or.inl ⟨i, rfl⟩))⟩
  have hX0 : ∀ i, X i ≠ 0 := fun i hX => chartParam_ne_zero hstd hc i (congrArg Subtype.val hX)
  let Z : Fin F.valueRank → chartGaloisField c := fun i => σ (X i) * (X i)⁻¹
  have hσX : ∀ i, σ (X i) = Z i * X i := fun i => by
    simp only [Z, mul_assoc, inv_mul_cancel₀ (hX0 i), mul_one]
  have hXN : ∀ i, X i ^ coordLatticeIndex c = algebraMap K (chartGaloisField c) ⟨c.monomial i ^ coordLatticeIndex c, chartParam_pow_coordLatticeIndex_mem hstd hc i⟩ :=
    fun i => Subtype.ext (by simp [X])
  have hZN : ∀ i, Z i ^ coordLatticeIndex c = 1 := fun i => by
    have h1 : σ (X i) ^ coordLatticeIndex c = X i ^ coordLatticeIndex c := by rw [← map_pow, hXN, σ.commutes]
    simp only [Z, mul_pow, inv_pow, h1]
    exact mul_inv_cancel₀ (pow_ne_zero _ (hX0 i))
  have hmono : ∀ m : Fin F.valueRank → ℤ, ((∏ i, X i ^ m i : chartGaloisField c) : Ω) = F.valuePow (∑ i, (m i : ℝ) * c.exponent i) :=
    fun m => by rw [(xpow_intCombination_eq_prod hF hc m).1]; push_cast; rfl
  have hσmono : ∀ m : Fin F.valueRank → ℤ, σ (∏ i, X i ^ m i) = (∏ i, Z i ^ m i) * ∏ i, X i ^ m i :=
    fun m => by simp only [map_prod, map_zpow₀, hσX, mul_zpow, Finset.prod_mul_distrib]
  have hZm : ∀ m : Fin F.valueRank → ℤ, ((∏ i, Z i ^ m i : chartGaloisField c) : Ω) = ∏ i, ((Z i : chartGaloisField c) : Ω) ^ m i :=
    fun m => by push_cast; rfl
  have hZmN : ∀ m : Fin F.valueRank → ℤ, (∏ i, Z i ^ m i) ^ coordLatticeIndex c = 1 := fun m => by
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hZN i, one_zpow]
  refine ⟨fun j => ⟨mem_chartGaloisField_of_mem c (hF.residueCoord_mem j), chartGaloisAct_of_mem_base σ (hF.residueCoord_mem j)⟩,
    fun i => ((Z i : chartGaloisField c) : Ω), fun i => ?_, fun i => ?_, fun m => ?_, fun p => ?_⟩
  · have := congrArg Subtype.val (hZN i)
    push_cast at this
    exact this
  · refine ⟨(X i).2, ?_⟩
    rw [show c.monomial i = ((X i : chartGaloisField c) : Ω) from rfl, chartGaloisAct_coe, hσX]
    push_cast; rfl
  · refine ⟨by rw [← hmono m]; exact (∏ i, X i ^ m i).2, ?_⟩
    rw [← hmono m, chartGaloisAct_coe, hσmono, ← hZm m]
    push_cast; rfl

  have hρL : c.radius p ∈ c.lattice := hc.radius_mem_lattice p
  have hρ : c.radius p ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat hc hρL
  obtain ⟨m, hm⟩ := exists_intCoeffs_of_mem_lattice hρL
  set Mw : chartGaloisField c := ∏ i, X i ^ m i with hMwdef
  have hMw : (Mw : Ω) = F.valuePow (c.radius p) := by rw [hm, hmono m]
  set Zr : chartGaloisField c := ∏ i, Z i ^ m i with hZrdef
  set ζρ : Ω := ∏ i, ((Z i : chartGaloisField c) : Ω) ^ m i with hζρ
  have hZr : (Zr : Ω) = ζρ := hZm m
  have hZrN : Zr ^ coordLatticeIndex c = 1 := hZmN m
  have hZr0 : ζρ ≠ 0 := by
    rw [← hZr]; intro h0
    have := congrArg Subtype.val hZrN
    push_cast at this
    rw [h0, zero_pow (coordLatticeIndex_pos hstd hc).ne'] at this
    exact zero_ne_one this
  have hM0 : F.valuePow (c.radius p) ≠ 0 := hF.valuePow_ne_zero _ hρ
  have haK : c.center p ∈ chartGaloisField c := mem_chartGaloisField_of_generator c
    (Or.inr (Set.mem_iUnion.2 ⟨p, mem_conjugates_self hstd h.isTower (hc.isBlockData p.1 p.2).1⟩))
  have hyK : T.elemAt p ∈ chartGaloisField c := mem_chartGaloisField_of_mem c (h.towerCoord_mem p)
  let Aw : chartGaloisField c := ⟨c.center p, haK⟩
  let Yw : chartGaloisField c := ⟨T.elemAt p, hyK⟩
  let Uw : chartGaloisField c := (Yw - Aw) / Mw
  have hUw : (Uw : Ω) = c.normalizedCoord p := by
    show ((Yw - Aw) / Mw : chartGaloisField c) = (T.elemAt p - c.center p) / F.valuePow (c.radius p)
    push_cast
    rw [hMw]
  have huK : c.normalizedCoord p ∈ chartGaloisField c := hUw ▸ Uw.2
  have hσY : ((σ Yw : chartGaloisField c) : Ω) = T.elemAt p := by rw [← chartGaloisAct_coe]; exact chartGaloisAct_of_mem_base σ (h.towerCoord_mem p)
  have hsa : chartGaloisAct σ (c.center p) = ((σ Aw : chartGaloisField c) : Ω) := chartGaloisAct_coe σ Aw
  have hsu : chartGaloisAct σ (c.normalizedCoord p) = ((σ Uw : chartGaloisField c) : Ω) := by rw [← hUw, chartGaloisAct_coe]
  have hsu' : chartGaloisAct σ (c.normalizedCoord p) = (T.elemAt p - chartGaloisAct σ (c.center p)) / (ζρ * F.valuePow (c.radius p)) := by
    rw [hsu, hsa]
    have e : σ Uw = (σ Yw - σ Aw) / (Zr * Mw) := by
      simp only [Uw, map_div₀, map_sub, hMwdef, hσmono, hZrdef]
    rw [e]
    push_cast
    rw [hσY, hZr, hMw]
  have hsuK : chartGaloisAct σ (c.normalizedCoord p) ∈ chartGaloisField c := by rw [hsu]; exact (σ Uw).2
  have hsaconj := chartGaloisAct_centre_mem_conjugates hstd h σ p haK
  set sa := chartGaloisAct σ (c.center p) with hsadef
  set cc := F.valuePow (-c.radius p) * (c.center p - sa) with hccdef
  have hid : chartGaloisAct σ (c.normalizedCoord p) = ζρ⁻¹ * (c.normalizedCoord p + cc) := by
    rw [hsu', hccdef, show c.normalizedCoord p = (T.elemAt p - c.center p) / F.valuePow (c.radius p) from rfl, xpow_neg hF hρ]
    field_simp
    ring
  have hcc_cases : cc = 0 ∨ c.IsMonomialTimesUnit p.1 (addValReal cc) cc := by
    by_cases hsa_eq : sa = c.center p
    · left; rw [hccdef, hsa_eq, sub_self, mul_zero]
    · right; exact (h.centre_sub_conjugate_isMonomialTimesUnit p sa hsaconj hsa_eq).2.2
  have huR : c.normalizedCoord p ∈ c.stageRing T.numBlocks := uParam_mem_ring c p p.1.2
  have hun : ‖c.normalizedCoord p‖ < 1 := by
    have hd := (hc.isBlockData p.1 p.2).2.2
    by_cases hya : T.elemAt p - c.center p = 0
    · rw [show c.normalizedCoord p = (T.elemAt p - c.center p) / F.valuePow (c.radius p) from rfl, hya, zero_div, norm_zero]
      exact one_pos
    · have e : addVal (T.elemAt p - c.center p) = ((addValReal (T.elemAt p - c.center p) : ℝ) : EReal) := by
        unfold addVal; rw [if_neg hya]; rfl
      have hlt : c.radius p < addValReal (T.elemAt p - c.center p) := by
        have : ((c.radius p : ℝ) : EReal) < ((addValReal (T.elemAt p - c.center p) : ℝ) : EReal) := by
          rw [← e]; exact hd
        exact_mod_cast this
      rw [show c.normalizedCoord p = (T.elemAt p - c.center p) / F.valuePow (c.radius p) from rfl, norm_div, norm_eq_exp_neg_addValReal hya,
        norm_xpow hF hρ, div_lt_one (Real.exp_pos _), Real.exp_lt_exp]
      linarith
  have hZrR : ζρ ∈ c.stageRing T.numBlocks := by
    rw [← hZr]; exact mem_ring_of_mem_kap c (h.hasCoordIndexRootsOfUnity _ (by have := congrArg Subtype.val hZrN; push_cast at this; exact this))
  have hZrinvR : ζρ⁻¹ ∈ c.stageRing T.numBlocks := by
    rw [← hZr]
    refine mem_ring_of_mem_kap c (h.hasCoordIndexRootsOfUnity _ ?_)
    have := congrArg Subtype.val hZrN
    push_cast at this
    rw [inv_pow, this, inv_one]
  refine ⟨huK, haK, hsaconj, m, hm, ?_, hid, hcc_cases, ?_, ?_⟩
  · rw [← hMw, chartGaloisAct_coe, hMwdef, hσmono, ← hZrdef]
    push_cast
    rw [hZr]
  · intro hnn
    refine ⟨?_, hsuK⟩
    rw [hid]
    refine mul_mem hZrinvR (add_mem huR ?_)
    rcases hcc_cases with h0 | hMU
    · rw [h0]; exact zero_mem _
    · obtain ⟨hne, hL, hm1, -, habs⟩ := hMU
      have hv : 0 ≤ addValReal cc := by
        have e : addVal cc = ((addValReal cc : ℝ) : EReal) := by unfold addVal; rw [if_neg hne]; rfl
        rw [e] at hnn; exact_mod_cast hnn
      have hγ := mem_divisibleValueGroup_of_mem_lat hc hL
      have e : cc = F.valuePow (addValReal cc) * (F.valuePow (-addValReal cc) * cc) := by
        rw [← mul_assoc, xpow_add hF hγ (neg_mem hγ), add_neg_cancel, xpow_zero hF, one_mul]
      rw [e]
      refine mul_mem ?_ (ring_monotone c (le_of_lt p.1.isLt) hm1)
      rw [← abs_of_nonneg hv]
      exact ring_monotone c (Nat.zero_le _) habs
  · intro hneg
    have hne : cc ≠ 0 := by
      intro h0; rw [h0] at hneg; unfold addVal at hneg; simp at hneg
    obtain ⟨-, hL, -, hm2, habs⟩ := hcc_cases.resolve_left hne
    have hv : addValReal cc < 0 := by
      have e : addVal cc = ((addValReal cc : ℝ) : EReal) := by unfold addVal; rw [if_neg hne]; rfl
      rw [e] at hneg; exact_mod_cast hneg
    have hγ := mem_divisibleValueGroup_of_mem_lat hc hL
    have hinvR : cc⁻¹ ∈ c.stageRing T.numBlocks := by
      have e : cc⁻¹ = F.valuePow (-addValReal cc) * (F.valuePow (addValReal cc) * cc⁻¹) := by
        rw [← mul_assoc, xpow_add hF (neg_mem hγ) hγ, neg_add_cancel, xpow_zero hF, one_mul]
      rw [e]
      refine mul_mem ?_ (ring_monotone c (le_of_lt p.1.isLt) hm2)
      rw [← abs_of_neg hv]
      exact ring_monotone c (Nat.zero_le _) habs
    have hinvn : ‖cc⁻¹‖ < 1 := by
      rw [norm_inv, norm_eq_exp_neg_addValReal hne, ← Real.exp_neg, neg_neg]
      have := Real.exp_lt_exp.2 hv
      rwa [Real.exp_zero] at this
    have hccn : 1 < ‖cc‖ := by
      rw [norm_eq_exp_neg_addValReal hne]
      have := Real.exp_lt_exp.2 (show (0 : ℝ) < -addValReal cc by linarith)
      rwa [Real.exp_zero] at this
    have hwn : ‖1 + cc⁻¹ * c.normalizedCoord p‖ = 1 := by
      have h1 : ‖cc⁻¹ * c.normalizedCoord p‖ < 1 := by
        rw [norm_mul]
        nlinarith [norm_nonneg cc⁻¹, norm_nonneg (c.normalizedCoord p)]
      have := norm_one_sub_eq_one_of_norm_lt_one (a := -(cc⁻¹ * c.normalizedCoord p)) (by rwa [norm_neg])
      rwa [sub_neg_eq_add] at this
    have hwR : 1 + cc⁻¹ * c.normalizedCoord p ∈ c.stageRing T.numBlocks := add_mem (one_mem _) (mul_mem hinvR huR)
    have hwinv : (1 + cc⁻¹ * c.normalizedCoord p)⁻¹ ∈ c.stageRing T.numBlocks := hH.1.2 _ hwR hwn
    have hw0 : 1 + cc⁻¹ * c.normalizedCoord p ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hwn; exact zero_ne_one hwn
    have huc0 : c.normalizedCoord p + cc ≠ 0 := by
      intro h0
      have : c.normalizedCoord p = -cc := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg] at hun
      linarith
    have hcu0 : cc + c.normalizedCoord p ≠ 0 := by rwa [add_comm]
    have heq : (chartGaloisAct σ (c.normalizedCoord p))⁻¹ = ζρ * cc⁻¹ / (1 + cc⁻¹ * c.normalizedCoord p) := by
      rw [hid]
      field_simp
      ring
    refine ⟨heq, ?_, inv_mem hsuK⟩
    rw [heq, div_eq_mul_inv]
    exact mul_mem (mul_mem hZrR hinvR) hwinv

end Main

end Foliation.Curves.Local.Uniformization
