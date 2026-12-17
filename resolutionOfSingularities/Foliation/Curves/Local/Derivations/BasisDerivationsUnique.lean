import Foliation.Curves.Local.Derivations.DerivationIntegralElements

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

structure DerivationLatticeBasisHypotheses (c : TowerChart F T) : Prop where
  isStandardFramedSetup : IsStandardFramedSetup K F
  monomialExpansionFacts : MonomialExpansionFacts K F
  chartRingsRegularHenselisation : ChartRingsRegularHenselisation K F
  hensInUnionAbsorbs : HenselizationInUnionAbsorbs K
  derivationPreservesHensIn : DerivationPreservesHenselizationIn K
  derivationExtendsUniquelyAlgebraic : Algebra.DerivationExtendsUniquelyAlgebraic.{u, u, u, u}
  isTower : T.IsBlockTower F
  isChart : c.IsTowerChart

variable {c : TowerChart F T} (H : c.DerivationLatticeBasisHypotheses)
include H

theorem DerivationLatticeBasisHypotheses.coord_mem (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.coord e ∈ T.stageField F T.numBlocks :=
  coord_mem_towerTopField H.isStandardFramedSetup H.chartRingsRegularHenselisation H.isTower H.isChart e

theorem DerivationLatticeBasisHypotheses.mem_towerTopField_of_mem_R (v : Ω) (hv : v ∈ c.stageRing T.numBlocks) : v ∈ T.stageField F T.numBlocks :=
  (R_subset_normLeOneIn H.chartRingsRegularHenselisation H.isTower H.isChart le_rfl hv).1

theorem DerivationLatticeBasisHypotheses.derivation_ext_coord (θ₁ θ₂ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (h : ∀ e, θ₁ ⟨c.coord e, H.coord_mem e⟩ = θ₂ ⟨c.coord e, H.coord_mem e⟩) : θ₁ = θ₂ := by
  haveI := H.isStandardFramedSetup.1.1
  exact derivation_ext_of_isAlgebraic_adjoin (T.stageField F T.numBlocks) H.coord_mem
    (isBaseField_L H.isStandardFramedSetup.2 H.isTower T.numBlocks).1.le (towerTopField_le_relAlgClosure_adjoin_coord H.isStandardFramedSetup H.isTower H.isChart) θ₁ θ₂ h

theorem DerivationLatticeBasisHypotheses.isBasisDerivation_iff (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index)
    (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) :
    c.IsBasisDerivation e θ ↔ ∀ e', ((θ ⟨c.coord e', H.coord_mem e'⟩ : T.stageField F T.numBlocks) : Ω) =
      if e = e' then (if e.isLeft then c.coord e else 1) else 0 := by
  constructor
  · intro h e'; exact h e' _ rfl
  · intro h e' s hs
    have : s = ⟨c.coord e', H.coord_mem e'⟩ := Subtype.ext hs
    rw [this]; exact h e'

theorem DerivationLatticeBasisHypotheses.existsUnique_isBasisDerivation (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : ∃! θ, c.IsBasisDerivation e θ := by
  classical
  let v : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → T.stageField F T.numBlocks := fun e' =>
    if e = e' then (if e.isLeft then ⟨c.coord e, H.coord_mem e⟩ else 1) else 0
  obtain ⟨θ, hθ⟩ := exists_derivation_of_coord_values H.isStandardFramedSetup H.monomialExpansionFacts H.chartRingsRegularHenselisation H.derivationExtendsUniquelyAlgebraic H.isTower H.isChart v
  have hb : c.IsBasisDerivation e θ := by
    rw [H.isBasisDerivation_iff]
    intro e'
    have := hθ e'
    rw [this]
    simp only [v]
    split_ifs <;> rfl
  refine ⟨θ, hb, fun θ' hθ' => H.derivation_ext_coord _ _ fun e' => Subtype.ext ?_⟩
  rw [(H.isBasisDerivation_iff e θ').1 hθ' e', (H.isBasisDerivation_iff e θ).1 hb e']

theorem DerivationLatticeBasisHypotheses.isBasisDerivation_basisDerivation (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.IsBasisDerivation e (c.basisDerivation e) := by
  have hex : ∃ θ, c.IsBasisDerivation e θ := (H.existsUnique_isBasisDerivation e).exists
  unfold basisDerivation
  rw [dif_pos hex]
  exact hex.choose_spec

theorem DerivationLatticeBasisHypotheses.basisDerivation_apply_coord (e e' : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    ((c.basisDerivation e ⟨c.coord e', H.coord_mem e'⟩ : T.stageField F T.numBlocks) : Ω) =
      if e = e' then (if e.isLeft then c.coord e else 1) else 0 :=
  (H.isBasisDerivation_iff e _).1 (H.isBasisDerivation_basisDerivation e) e'

theorem DerivationLatticeBasisHypotheses.kap_le_towerTopField : c.residueField ≤ T.stageField F T.numBlocks := fun a ha =>
  H.mem_towerTopField_of_mem_R a (c.kap_subset_R T.numBlocks ha)

theorem DerivationLatticeBasisHypotheses.basisDerivation_mem_kap (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) {a : Ω} (ha : a ∈ c.residueField) :
    ((c.basisDerivation e ⟨a, H.kap_le_towerTopField ha⟩ : T.stageField F T.numBlocks) : Ω) ∈ c.residueField := by
  haveI := H.isStandardFramedSetup.1.1
  set F0 := IntermediateField.adjoin k (Set.range F.residueCoord)
  have hF0 : F0 ≤ c.residueField := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨j, rfl⟩; exact t_mem_kap H.isChart j)
  have hF0stab : ∀ x (hx : x ∈ F0), ((c.basisDerivation e ⟨x, H.kap_le_towerTopField (hF0 hx)⟩ : T.stageField F T.numBlocks) : Ω) ∈ F0 := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have := H.basisDerivation_apply_coord e (Sum.inr (Sum.inl j))
      change ((c.basisDerivation e ⟨c.coord (Sum.inr (Sum.inl j)), _⟩ : T.stageField F T.numBlocks) : Ω) ∈ F0
      rw [this]
      split_ifs with h1 h2
      · subst h1; simp at h2
      · exact F0.one_mem
      · exact F0.zero_mem
    | algebraMap r =>
      have : (⟨algebraMap k Ω r, H.kap_le_towerTopField (hF0 (F0.algebraMap_mem r))⟩ : T.stageField F T.numBlocks) =
        algebraMap k (T.stageField F T.numBlocks) r := rfl
      rw [this, Derivation.map_algebraMap]; exact F0.zero_mem
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, H.kap_le_towerTopField (hF0 (F0.add_mem hx hy))⟩ : T.stageField F T.numBlocks) =
        ⟨x, H.kap_le_towerTopField (hF0 hx)⟩ + ⟨y, H.kap_le_towerTopField (hF0 hy)⟩ := rfl
      rw [this, map_add]; exact F0.add_mem ihx ihy
    | inv x hx ihx =>
      by_cases h0 : x = 0
      · subst h0
        have : (⟨(0 : Ω)⁻¹, H.kap_le_towerTopField (hF0 (F0.inv_mem hx))⟩ : T.stageField F T.numBlocks) = 0 := by
          apply Subtype.ext; simp
        rw [this, map_zero]; exact F0.zero_mem
      have hx0 : (⟨x, H.kap_le_towerTopField (hF0 hx)⟩ : T.stageField F T.numBlocks) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
      have : (⟨x⁻¹, H.kap_le_towerTopField (hF0 (F0.inv_mem hx))⟩ : T.stageField F T.numBlocks) = (⟨x, H.kap_le_towerTopField (hF0 hx)⟩)⁻¹ := rfl
      rw [this, Derivation.leibniz_inv, smul_eq_mul]
      push_cast
      exact F0.mul_mem (F0.neg_mem (pow_mem (F0.inv_mem hx) 2)) ihx
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, H.kap_le_towerTopField (hF0 (F0.mul_mem hx hy))⟩ : T.stageField F T.numBlocks) =
        ⟨x, H.kap_le_towerTopField (hF0 hx)⟩ * ⟨y, H.kap_le_towerTopField (hF0 hy)⟩ := rfl
      rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      push_cast
      exact F0.add_mem (F0.mul_mem hx ihy) (F0.mul_mem hy ihx)
  have hint : IsIntegral F0 a := (mem_relAlgClosure_iff F0 a).1 (H.isChart.isBaseChart.residueField_le ha)
  exact derivation_apply_mem_of_isIntegral (c.basisDerivation e) hF0 H.kap_le_towerTopField (fun x hx => hF0 (hF0stab x hx)) ha hint

end TowerChart

end Foliation.Curves.Local.Derivations
