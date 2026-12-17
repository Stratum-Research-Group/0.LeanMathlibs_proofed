import Foliation.Curves.Local.Derivations.ChartEvaluationLemma
import Foliation.Curves.Local.Derivations.DerivationsOnTranscendenceBasis

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

variable {c : TowerChart F T}

theorem t_mem_kap (hc : c.IsTowerChart) (j : Fin F.residueTrdeg) : F.residueCoord j ∈ c.residueField := by
  rw [hc.isBaseChart.residueField_fg.choose_spec]
  exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)

def coordIndexSumRegroup (F : MonomialFrame K) (T : BlockTower Ω) : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index ≃ (Fin F.valueRank ⊕ T.Index) ⊕ Fin F.residueTrdeg where
  toFun
    | .inl i => .inl (.inl i)
    | .inr (.inl j) => .inr j
    | .inr (.inr p) => .inl (.inr p)
  invFun
    | .inl (.inl i) => .inl i
    | .inl (.inr p) => .inr (.inr p)
    | .inr j => .inr (.inl j)
  left_inv x := by rcases x with i | j | p <;> rfl
  right_inv x := by rcases x with (i | p) | j <;> rfl

theorem algebraicIndependent_coord (hs : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart) :
    AlgebraicIndependent k c.coord := by
  have ht : AlgebraicIndependent k F.residueCoord := by
    have := hL1.2.2.2.1.comp Sum.inr Sum.inr_injective
    simpa using this
  have hz := coords_algebraicIndependent hs hL1 hT hc
  have hrange : Set.range F.residueCoord ⊆ Set.range (algebraMap c.residueField Ω) := by
    rintro _ ⟨j, rfl⟩; exact ⟨⟨_, t_mem_kap hc j⟩, rfl⟩
  have H := ht.sumElim_of_tower hrange hz
  have he : c.coord = Sum.elim c.coords F.residueCoord ∘ coordIndexSumRegroup F T := by
    funext x; rcases x with i | j | p <;> rfl
  rw [he]
  exact (algebraicIndependent_equiv (coordIndexSumRegroup F T)).2 H

theorem coordField_eq_adjoin_coord : c.coordField T.numBlocks = IntermediateField.adjoin k (Set.range c.coord) := by
  unfold coordField
  congr 1
  ext v
  constructor
  · rintro ((⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨p, -, rfl⟩)
    · exact ⟨Sum.inr (Sum.inl j), rfl⟩
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr (Sum.inr p), rfl⟩
  · rintro ⟨i | j | p, rfl⟩
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inl (Or.inl ⟨j, rfl⟩)
    · exact Or.inr ⟨p, p.1.isLt, rfl⟩

theorem towerTopField_le_relAlgClosure_adjoin_coord (hs : IsStandardFramedSetup K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart) :
    T.stageField F T.numBlocks ≤ relAlgClosure (IntermediateField.adjoin k (Set.range c.coord)) := by
  rw [← coordField_eq_adjoin_coord]; exact L_le_relAlgClosure_coordField hs hT hc T.numBlocks le_rfl

theorem coord_mem_towerTopField (hs : IsStandardFramedSetup K F) (hL7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.coord e ∈ T.stageField F T.numBlocks := by
  have hR : ∀ {v}, v ∈ c.stageRing T.numBlocks → v ∈ T.stageField F T.numBlocks := fun h => (R_subset_normLeOneIn hL7 hT hc le_rfl h).1
  rcases e with i | j | p
  · exact hR (c.xp_mem_R i _)
  · exact hR (c.kap_subset_R _ (t_mem_kap hc j))
  · exact hR (c.u_mem_R p p.1.isLt)

theorem adjoin_coord_le_towerTopField (hs : IsStandardFramedSetup K F) (hL7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart) :
    IntermediateField.adjoin k (Set.range c.coord) ≤ T.stageField F T.numBlocks :=
  IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨e, rfl⟩; exact coord_mem_towerTopField hs hL7 hT hc e)

theorem exists_derivation_of_coord_values (hs : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hL7 : ChartRingsRegularHenselisation K F)
    (hDE : Algebra.DerivationExtendsUniquelyAlgebraic.{u, u, u, u}) (hT : T.IsBlockTower F) (hc : c.IsTowerChart)
    (v : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → T.stageField F T.numBlocks) :
    ∃ θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks), ∀ e, θ ⟨c.coord e, coord_mem_towerTopField hs hL7 hT hc e⟩ = v e := by
  haveI := hs.1.1
  set E := IntermediateField.adjoin k (Set.range c.coord)
  have hEL : E ≤ T.stageField F T.numBlocks := adjoin_coord_le_towerTopField hs hL7 hT hc
  letI : Algebra E (T.stageField F T.numBlocks) := algebraOfIntermediateFieldLE hEL
  obtain ⟨D0, hD0⟩ := exists_derivation_adjoin_algebraicIndependent (algebraicIndependent_coord hs hL1 hT hc) (T.stageField F T.numBlocks) hEL v
  haveI : IsScalarTower k E (T.stageField F T.numBlocks) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hLalg := towerTopField_le_relAlgClosure_adjoin_coord hs hT hc
  haveI : Algebra.IsAlgebraic E (T.stageField F T.numBlocks) := by
    constructor
    intro a
    have hint : IsIntegral E (a : Ω) := (mem_relAlgClosure_iff E a).1 (hLalg a.2)
    let f : T.stageField F T.numBlocks →ₐ[E] Ω :=
      { toRingHom := (T.stageField F T.numBlocks).val.toRingHom
        commutes' := fun _ => rfl }
    exact ((isIntegral_algHom_iff f Subtype.val_injective).1 hint).isAlgebraic
  obtain ⟨D', hD', -⟩ := hDE k E (T.stageField F T.numBlocks) (T.stageField F T.numBlocks) D0
  refine ⟨D', fun e => ?_⟩
  have := congrArg (fun D : Derivation k E (T.stageField F T.numBlocks) =>
    D ⟨c.coord e, IntermediateField.subset_adjoin k _ ⟨e, rfl⟩⟩) hD'
  simp only [Derivation.compAlgebraMap_apply] at this
  rw [← hD0 e, ← this]
  rfl

end TowerChart

end Foliation.Curves.Local.Derivations
