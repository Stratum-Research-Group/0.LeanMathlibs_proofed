import Foliation.Curves.Local.Derivations.FormValuationFinite
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.FrameTowerBasics

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

def derivationConstantField (D : Derivation k Ω Ω) : IntermediateField k Ω where
  carrier := {a | D a = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero D
  algebraMap_mem' := fun c => D.map_algebraMap c
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    by_cases h0 : a = 0
    · rw [h0, inv_zero, map_zero]
    have h1 : D (a * a⁻¹) = 0 := by rw [mul_inv_cancel₀ h0, D.map_one_eq_zero]
    rw [Derivation.leibniz, ha, smul_zero, add_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left h0

lemma mem_derivationConstantField {D : Derivation k Ω Ω} {a : Ω} : a ∈ derivationConstantField D ↔ D a = 0 := Iff.rfl

lemma derivation_apply_eq_zero_of_isIntegral [CharZero k] (D : Derivation k Ω Ω) (E : IntermediateField k Ω)
    (hE : ∀ a ∈ E, D a = 0) {a : Ω} (ha : IsIntegral E a) : D a = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let DE : Derivation E Ω Ω :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun e x => by
        show D ((e : Ω) * x) = (e : Ω) * D x
        rw [Derivation.leibniz, hE _ e.2, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have hsep : (minpoly E a).Separable := (minpoly.irreducible ha).separable
  have h0 := DE.map_aeval (minpoly E a) a
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h0
  have hd := hsep.aeval_derivative_ne_zero (minpoly.aeval E a)
  exact (mul_eq_zero.mp h0.symm).resolve_left hd

lemma relAlgClosure_derivationConstantField_le [CharZero k] (D : Derivation k Ω Ω) :
    relAlgClosure (derivationConstantField D) ≤ derivationConstantField D := fun a ha =>
  derivation_apply_eq_zero_of_isIntegral D _ (fun _ hb => hb) ((mem_relAlgClosure_iff _ a).mp ha)

section chart
variable {T : BlockTower Ω}

noncomputable def coordinatesBelowBlock (c : TowerChart F T) (j : ℕ) : Set Ω :=
  Set.range c.monomial ∪ Set.range F.residueCoord ∪ {v | ∃ p : T.Index, p.1.val < j ∧ c.normalizedCoord p = v}

lemma xpow_mem_adjoin_xp_of_mem_lat (hF : F.IsMonomialFrame) (b : BaseChart F) (hb : b.IsBaseChart) {γ : ℝ} (hγ : γ ∈ b.lattice) :
    F.valuePow γ ∈ IntermediateField.adjoin k (Set.range b.monomial) := by
  refine (AddSubgroup.closure_induction
    (p := fun x _ => x ∈ divisibleValueGroup K ∧ F.valuePow x ∈ IntermediateField.adjoin k (Set.range b.monomial))
    (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_) hγ).2
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨hb.exponent_mem i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  · exact ⟨(divisibleValueGroup K).zero_mem, by rw [xpow_zero hF]; exact one_mem _⟩
  · exact ⟨add_mem hx.1 hy.1, by rw [hF.valuePow_add _ hx.1 _ hy.1]; exact mul_mem hx.2 hy.2⟩
  · exact ⟨neg_mem hx.1, by rw [xpow_neg hF hx.1]; exact inv_mem hx.2⟩

lemma tower_eq_center_add_xpow_mul_normalizedCoord (hF : F.IsMonomialFrame) (c : TowerChart F T) (hc : c.IsTowerChart) (p : T.Index) :
    T.elemAt p = c.center p + F.valuePow (c.radius p) * c.normalizedCoord p := by
  have hne : F.valuePow (c.radius p) ≠ 0 := hF.valuePow_ne_zero _ (hc.isBlockData p.1 p.2).2.1
  unfold TowerChart.normalizedCoord
  field_simp
  ring

lemma frameFieldAlgClosure_le_relAlgClosure_adjoin_coordinatesBelowBlock (hF : F.IsMonomialFrame) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ) :
    frameFieldAlgClosure F ≤ relAlgClosure (IntermediateField.adjoin k (coordinatesBelowBlock c j)) := by
  refine relAlgClosure_mono (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · rw [← hF.valuePow_valueCoord i]
    refine IntermediateField.adjoin.mono _ _ _ ?_ (xpow_mem_adjoin_xp_of_mem_lat hF c.toBaseChart hc.isBaseChart (hc.isBaseChart.addValReal_valueCoord_mem_lattice i))
    intro v hv
    exact Or.inl (Or.inl hv)
  · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨i, rfl⟩))

lemma towerField_le_relAlgClosure_adjoin_coordinatesBelowBlock (hF : F.IsMonomialFrame) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ)
    (hj : j ≤ T.numBlocks) : T.stageField F j ≤ relAlgClosure (IntermediateField.adjoin k (coordinatesBelowBlock c j)) := by
  have hL0 := frameFieldAlgClosure_le_relAlgClosure_adjoin_coordinatesBelowBlock hF c hc j
  suffices H : ∀ i, i ≤ j → T.stageField F i ≤ relAlgClosure (IntermediateField.adjoin k (coordinatesBelowBlock c j)) from
    H j le_rfl
  intro i
  induction i with
  | zero => intro _; exact hL0
  | succ i ih =>
    intro hi
    have hiJ : i < T.numBlocks := by omega
    rw [BlockTower.L_succ_of_lt T F hiJ]
    refine relAlgClosure_le_relAlgClosure_of_le_relAlgClosure (IntermediateField.adjoin_le_iff.mpr ?_)
    rintro a (ha | ⟨t, rfl⟩)
    · exact ih (by omega) ha
    · have hy := tower_eq_center_add_xpow_mul_normalizedCoord hF c hc ⟨⟨i, hiJ⟩, t⟩
      simp only [BlockTower.elemAt] at hy
      rw [hy]
      refine add_mem (ih (by omega) (hc.isBlockData ⟨i, hiJ⟩ t).1) (mul_mem (hL0 (xpow_mem_frameFieldAlgClosure hF
        (hc.isBlockData ⟨i, hiJ⟩ t).2.1)) (le_relAlgClosure _ (IntermediateField.subset_adjoin _ _
          (Or.inr ⟨⟨⟨i, hiJ⟩, t⟩, by simp; omega, rfl⟩))))

noncomputable def partialDerivToAmbient (c : TowerChart F T) (p : T.Index) : Derivation k (T.stageField F T.numBlocks) Ω :=
  (Algebra.linearMap (T.stageField F T.numBlocks) Ω).compDer (c.basisDerivation (.inr (.inr p)))

lemma partialDerivToAmbient_apply (c : TowerChart F T) (p : T.Index) (a : T.stageField F T.numBlocks) :
    partialDerivToAmbient c p a = ((c.basisDerivation (.inr (.inr p)) a : T.stageField F T.numBlocks) : Ω) := rfl

open Classical in

noncomputable def extendedPartialDeriv (c : TowerChart F T) (p : T.Index) : Derivation k Ω Ω :=
  if h : ∃ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧ ∀ a : T.stageField F T.numBlocks, θ a = partialDerivToAmbient c p a then h.choose
  else 0

variable (h : IsStandardFramedSetup K F) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F)
include h hL10 hL15

lemma basisDerivation_isBasisDerivation (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart) (e) :
    c.IsBasisDerivation e (c.basisDerivation e) := by
  have hex := ((hL10 T hT c hc).1 e).exists
  rw [TowerChart.basisDerivation, dif_pos hex]
  exact hex.choose_spec

lemma extendedPartialDeriv_mem_boundedDerivations_and_extends (hT : T.IsMaximalThick F) (c : TowerChart F T) (p : T.Index) :
    extendedPartialDeriv c p ∈ boundedDerivations k Ω ∧ ∀ a : T.stageField F T.numBlocks, extendedPartialDeriv c p a = partialDerivToAmbient c p a := by
  have hex := ((hL15.2.2.1 T hT).1 (partialDerivToAmbient c p)).exists
  rw [extendedPartialDeriv, dif_pos hex]
  exact hex.choose_spec

lemma extendedPartialDeriv_apply_coord (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (p : T.Index)
    (e' : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (hm : c.coord e' ∈ T.stageField F T.numBlocks) :
    extendedPartialDeriv c p (c.coord e') = if (.inr (.inr p) : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) = e' then 1 else 0 := by
  have h1 := (extendedPartialDeriv_mem_boundedDerivations_and_extends h hL10 hL15 hT c p).2 ⟨_, hm⟩
  rw [partialDerivToAmbient_apply, basisDerivation_isBasisDerivation h hL10 hL15 hT.1 c hc _ e' ⟨_, hm⟩ rfl] at h1
  simpa using h1

lemma normalizedCoord_mem_towerTopField (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart) (p : T.Index) :
    c.normalizedCoord p ∈ T.stageField F T.numBlocks :=
  ((towerFieldsBasicFacts K F h).2.2.2.2 T hT c hc p).2.2

lemma extendedPartialDeriv_apply_normalizedCoord (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (p p' : T.Index) :
    extendedPartialDeriv c p (c.normalizedCoord p') = if p = p' then 1 else 0 := by
  have := extendedPartialDeriv_apply_coord h hL10 hL15 hT c hc p (.inr (.inr p')) (normalizedCoord_mem_towerTopField h hL10 hL15 hT.1 c hc p')
  simpa [TowerChart.coord] using this

lemma extendedPartialDeriv_apply_eq_zero_of_mem_towerField (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ) (hj : j ≤ T.numBlocks)
    (p : T.Index) (hp : j ≤ p.1.val) : ∀ a ∈ T.stageField F j, extendedPartialDeriv c p a = 0 := by
  have := h.1.1
  have hF := h.2
  have hL0J : frameFieldAlgClosure F ≤ T.stageField F T.numBlocks := BlockTower.L_mono T F (Nat.zero_le _)
  have hgen : IntermediateField.adjoin k (coordinatesBelowBlock c j) ≤ derivationConstantField (extendedPartialDeriv c p) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨p', hp', rfl⟩)
    · have hm : c.coord (.inl i) ∈ T.stageField F T.numBlocks :=
        hL0J (xpow_mem_frameFieldAlgClosure hF (hc.isBaseChart.exponent_mem i))
      have := extendedPartialDeriv_apply_coord h hL10 hL15 hT c hc p (.inl i) hm
      show extendedPartialDeriv c p _ = 0
      simpa [TowerChart.coord] using this
    · have hm : c.coord (.inr (.inl i)) ∈ T.stageField F T.numBlocks := hL0J (le_relAlgClosure _ (t_mem_frameField i))
      have := extendedPartialDeriv_apply_coord h hL10 hL15 hT c hc p (.inr (.inl i)) hm
      show extendedPartialDeriv c p _ = 0
      simpa [TowerChart.coord] using this
    · show extendedPartialDeriv c p _ = 0
      rw [extendedPartialDeriv_apply_normalizedCoord h hL10 hL15 hT c hc p p', if_neg]
      rintro rfl
      omega
  intro a ha
  exact relAlgClosure_derivationConstantField_le _ (relAlgClosure_mono hgen (towerField_le_relAlgClosure_adjoin_coordinatesBelowBlock hF c hc j hj ha))

lemma extendedPartialDeriv_mem_boundedDerivationsKilling (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ) (hj : j ≤ T.numBlocks)
    (p : T.Index) (hp : j ≤ p.1.val) : extendedPartialDeriv c p ∈ boundedDerivationsKilling (T.stageField F j) :=
  Submodule.mem_inf.mpr ⟨(extendedPartialDeriv_mem_boundedDerivations_and_extends h hL10 hL15 hT c p).1,
    extendedPartialDeriv_apply_eq_zero_of_mem_towerField h hL10 hL15 hT c hc j hj p hp⟩

end chart

end Foliation.Curves.Local.Derivations
