import Foliation.Curves.Local.Derivations.ExtendedPartialDerivs

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

lemma le_nu_finset_sum [IsUltrametricDist Ω] {ι : Type*} (S : Finset ι) (f : ι → Ω) (c : EReal)
    (hc : ∀ i ∈ S, c ≤ addVal (f i)) : c ≤ addVal (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, nu_zero']; exact le_top
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (hc a (Finset.mem_insert_self a S))
      (ih fun i hi => hc i (Finset.mem_insert_of_mem hi))) (min_le_nu_add' _ _)

section
variable {T : BlockTower Ω}

lemma nu_tower_sub_center_le_breadth (c : TowerChart F T) (hc : c.IsTowerChart) (p : T.Index) :
    addVal (T.elemAt p - c.center p) ≤ T.breadthAt F p :=
  le_iSup (fun a : T.stageField F p.1 => addVal (T.elemAt p - (a : Ω))) ⟨c.center p, (hc.isBlockData p.1 p.2).1⟩

lemma radius_lt_nu_tower_sub_center (c : TowerChart F T) (hc : c.IsTowerChart) (p : T.Index) :
    ((c.radius p : ℝ) : EReal) < addVal (T.elemAt p - c.center p) := (hc.isBlockData p.1 p.2).2.2

lemma breadth_sub_radius_nonneg (c : TowerChart F T) (hc : c.IsTowerChart) (p : T.Index) :
    0 ≤ T.breadthAt F p - ((c.radius p : ℝ) : EReal) := by
  rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)), zero_add]
  exact (radius_lt_nu_tower_sub_center c hc p).le.trans (nu_tower_sub_center_le_breadth c hc p)

lemma eta_nonneg_of_isChart (c : TowerChart F T) (hc : c.IsTowerChart) : 0 ≤ c.totalGap :=
  Finset.sum_nonneg fun p _ => breadth_sub_radius_nonneg c hc p

lemma nu_normalizedCoord_eq_sub_radius (hF : F.IsMonomialFrame) (c : TowerChart F T) (hc : c.IsTowerChart) (p : T.Index) :
    addVal (c.normalizedCoord p) = addVal (T.elemAt p - c.center p) - ((c.radius p : ℝ) : EReal) := by
  have hρ : c.radius p ∈ divisibleValueGroup K := (hc.isBlockData p.1 p.2).2.1
  have hne := hF.valuePow_ne_zero _ hρ
  rw [TowerChart.normalizedCoord, div_eq_mul_inv, nu_mul', nu_inv' hne, nu_of_ne hne, hF.addValReal_valuePow _ hρ]
  exact (sub_eq_add_neg _ _).symm

lemma normalizedCoord_ne_zero (hF : F.IsMonomialFrame) (hTh : T.IsThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (p : T.Index) :
    c.normalizedCoord p ≠ 0 := by
  have hya : T.elemAt p - c.center p ≠ 0 := by
    intro h0
    have h2 := nu_tower_sub_center_le_breadth c hc p
    rw [h0, nu_zero', top_le_iff] at h2
    exact hTh p h2
  exact div_ne_zero hya (hF.valuePow_ne_zero _ (hc.isBlockData p.1 p.2).2.1)

lemma nu_normalizedCoord_nonneg (hF : F.IsMonomialFrame) (c : TowerChart F T) (hc : c.IsTowerChart) (p : T.Index) :
    0 ≤ addVal (c.normalizedCoord p) := by
  rw [nu_normalizedCoord_eq_sub_radius hF c hc p, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _)), zero_add]
  exact (radius_lt_nu_tower_sub_center c hc p).le

variable (h : IsStandardFramedSetup K F) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F)
include h hL10 hL15

noncomputable def extendedPartialDerivFamily (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ) (hj : j ≤ T.numBlocks)
    (p : {p : T.Index // j ≤ p.1.val}) : boundedDerivationsKilling (T.stageField F j) :=
  ⟨extendedPartialDeriv c p.1, extendedPartialDeriv_mem_boundedDerivationsKilling h hL10 hL15 hT c hc j hj p.1 p.2⟩

omit h hL10 hL15 in
lemma boundedDifferential_apply_coe (L : IntermediateField k Ω) (a : Ω) (θ : boundedDerivationsKilling L) :
    boundedDifferential L a θ = (θ : Derivation k Ω Ω) a := rfl

lemma boundedDifferential_normalizedCoord_extendedPartialDerivFamily (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ) (hj : j ≤ T.numBlocks)
    (p p' : {p : T.Index // j ≤ p.1.val}) :
    boundedDifferential (T.stageField F j) (c.normalizedCoord p.1) (extendedPartialDerivFamily h hL10 hL15 hT c hc j hj p') = if p = p' then 1 else 0 := by
  rw [boundedDifferential_apply_coe, extendedPartialDerivFamily, extendedPartialDeriv_apply_normalizedCoord h hL10 hL15 hT c hc]
  by_cases hpp : p = p'
  · subst hpp; simp
  · rw [if_neg hpp, if_neg]; intro h'; exact hpp (Subtype.ext h'.symm)

lemma linearIndependent_extendedPartialDerivFamily (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ) (hj : j ≤ T.numBlocks) :
    LinearIndependent Ω (extendedPartialDerivFamily h hL10 hL15 hT c hc j hj) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (boundedDifferential (T.stageField F j) (c.normalizedCoord i.1)) hg
  simp only [map_sum, map_smul, boundedDifferential_normalizedCoord_extendedPartialDerivFamily, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, map_zero] at this
  exact this

lemma span_extendedPartialDerivFamily_eq_top (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ) (hj : j ≤ T.numBlocks) :
    Submodule.span Ω (Set.range (extendedPartialDerivFamily h hL10 hL15 hT c hc j hj)) = ⊤ := by
  classical
  have hv := (hL15.2.2.2.2.1 T T hT.1 hT.2.1 hT j hj)
  have := hv.1
  have e1 := linearIndependent_iff_card_eq_finrank_span.mp (linearIndependent_extendedPartialDerivFamily h hL10 hL15 hT c hc j hj)
  refine Submodule.eq_top_of_finrank_eq ?_
  show Set.finrank Ω _ = _
  rw [← e1]
  have h1 := Fintype.card_subtype_compl (fun p : T.Index => p.1.val < j)
  have h2 : Fintype.card {p : T.Index // ¬ p.1.val < j} = Fintype.card {p : T.Index // j ≤ p.1.val} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => not_lt)
  have h3 := Fintype.card_subtype_le (fun p : T.Index => p.1.val < j)
  have h4 := hv.2
  simp only [BlockTower.numElems] at h4
  omega

noncomputable def extendedPartialDerivBasis (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ)
    (hj : j ≤ T.numBlocks) : Module.Basis {p : T.Index // j ≤ p.1.val} Ω (boundedDerivationsKilling (T.stageField F j)) :=
  Module.Basis.mk (linearIndependent_extendedPartialDerivFamily h hL10 hL15 hT c hc j hj)
    (span_extendedPartialDerivFamily_eq_top h hL10 hL15 hT c hc j hj).ge

lemma extendedPartialDerivBasis_apply (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ) (hj : j ≤ T.numBlocks) (p) :
    extendedPartialDerivBasis h hL10 hL15 hT c hc j hj p = extendedPartialDerivFamily h hL10 hL15 hT c hc j hj p :=
  Module.Basis.mk_apply _ _ _

lemma extendedPartialDerivBasis_repr (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ) (hj : j ≤ T.numBlocks)
    (θ : boundedDerivationsKilling (T.stageField F j)) (p : {p : T.Index // j ≤ p.1.val}) :
    (extendedPartialDerivBasis h hL10 hL15 hT c hc j hj).repr θ p = boundedDifferential (T.stageField F j) (c.normalizedCoord p.1) θ := by
  classical
  conv_rhs => rw [← (extendedPartialDerivBasis h hL10 hL15 hT c hc j hj).sum_repr θ]
  simp only [map_sum, map_smul, extendedPartialDerivBasis_apply, boundedDifferential_normalizedCoord_extendedPartialDerivFamily, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma phi_le_nu_apply_normalizedCoord (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ)
    (θ : boundedDerivationsKilling (T.stageField F j)) (p : T.Index) :
    derivationOrder (θ : Derivation k Ω Ω) ≤ addVal ((θ : Derivation k Ω Ω) (c.normalizedCoord p)) := by
  have h1 := phi_le_nu_apply_sub_nu (θ : Derivation k Ω Ω) (normalizedCoord_ne_zero h.2 hT.2.1 c hc p)
  exact h1.trans ((EReal.sub_le_sub le_rfl (nu_normalizedCoord_nonneg h.2 c hc p)).trans (by rw [sub_zero]))

variable (hL14 : ChartDerivationsMonomialAndBounded K F)
include hL14

lemma iInf_nu_partialDeriv_le_differentialVal_le_add_eta (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ) (hj : j ≤ T.numBlocks)
    (ω : BoundedDifferentials (T.stageField F j)) :
    (⨅ p, addVal (ω (extendedPartialDerivFamily h hL10 hL15 hT c hc j hj p))) ≤ differentialVal (T.stageField F j) ω ∧
      differentialVal (T.stageField F j) ω ≤ (⨅ p, addVal (ω (extendedPartialDerivFamily h hL10 hL15 hT c hc j hj p))) + c.totalGap := by
  classical
  have := h.1.2.1
  set B := extendedPartialDerivBasis h hL10 hL15 hT c hc j hj
  set θF := extendedPartialDerivFamily h hL10 hL15 hT c hc j hj
  set vR' := ⨅ p, addVal (ω (θF p))
  constructor
  · refine (le_differentialVal_iff _ ω _).mpr fun θ hθ => ?_
    have hb := bdd_of_maxThickTowerDerivationStructure hL15 (mem_boundedDerivations_of_boundedDerivationsKilling θ)
    have hθ0 := boundedDerivationsKilling_coe_ne_zero _ hθ
    rw [← phi_coe_toReal hb hθ0, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _)), phi_coe_toReal hb hθ0, add_comm]
    have hθe : θ = ∑ p, B.repr θ p • θF p := by
      conv_lhs => rw [← B.sum_repr θ]
      simp only [B, extendedPartialDerivBasis_apply]; rfl
    have hωθ : ω θ = ∑ p, B.repr θ p * ω (θF p) := by
      conv_lhs => rw [hθe]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [hωθ]
    refine le_nu_finset_sum _ _ _ fun p _ => ?_
    rw [nu_mul']
    refine add_le_add ?_ (iInf_le _ p)
    rw [extendedPartialDerivBasis_repr, boundedDifferential_apply_coe]
    exact phi_le_nu_apply_normalizedCoord h hL10 hL15 hT c hc j θ p.1
  · by_cases hP : IsEmpty {p : T.Index // j ≤ p.1.val}
    · have : vR' = ⊤ := iInf_of_empty _
      rw [this, EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot (eta_nonneg_of_isChart c hc))]
      exact le_top
    rw [not_isEmpty_iff] at hP
    obtain ⟨p0, hp0⟩ := Finite.exists_min fun p => addVal (ω (θF p))
    have hvR : vR' = addVal (ω (θF p0)) := le_antisymm (iInf_le _ p0) (le_iInf hp0)
    have hθ0 : θF p0 ≠ 0 := by
      intro h0
      have := boundedDifferential_normalizedCoord_extendedPartialDerivFamily h hL10 hL15 hT c hc j hj p0 p0
      rw [if_pos rfl] at this
      simp only [θF] at h0
      rw [h0, map_zero] at this
      exact zero_ne_one this
    have h1 := differentialVal_le _ ω (θF p0) hθ0
    have hphi : -c.totalGap ≤ derivationOrder (θF p0 : Derivation k Ω Ω) := by
      show -c.totalGap ≤ derivationOrder (extendedPartialDeriv c p0.1)
      rw [(hL15.2.2.1 T hT).2 _ (extendedPartialDeriv_mem_boundedDerivations_and_extends h hL10 hL15 hT c p0.1).1]
      have h2 := hL14.2.1 T hT.1 hT.2.1 c hc (.inr (.inr p0.1))
      convert h2 using 2
      funext a
      exact (extendedPartialDeriv_mem_boundedDerivations_and_extends h hL10 hL15 hT c p0.1).2 a
    rw [hvR]
    refine h1.trans ((EReal.sub_le_sub le_rfl hphi).trans (le_of_eq ?_))
    rw [sub_eq_add_neg, neg_neg]

end

variable (K F) in

theorem thickTowerDerivationDualBasis (h : IsStandardFramedSetup K F) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) :
    ThickTowerDerivationDualBasis K F := by
  intro T hT c hc j hj
  refine ⟨extendedPartialDerivFamily h hL10 hL15 hT c hc j hj, fun p a => (extendedPartialDeriv_mem_boundedDerivations_and_extends h hL10 hL15 hT c p.1).2 a,
    linearIndependent_extendedPartialDerivFamily h hL10 hL15 hT c hc j hj, span_extendedPartialDerivFamily_eq_top h hL10 hL15 hT c hc j hj,
    boundedDifferential_normalizedCoord_extendedPartialDerivFamily h hL10 hL15 hT c hc j hj, fun ω => iInf_nu_partialDeriv_le_differentialVal_le_add_eta h hL10 hL15 hL14 hT c hc j hj ω⟩

end Foliation.Curves.Local.Derivations
