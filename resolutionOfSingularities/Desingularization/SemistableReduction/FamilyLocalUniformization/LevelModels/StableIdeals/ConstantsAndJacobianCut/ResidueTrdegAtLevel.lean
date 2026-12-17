import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.LevelCut
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.MinimalGeneratorsExistence
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TranscendentalUniformizer
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SmallValuationTranscendental
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormOfResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrameBoundaryImage
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem trdeg_carrier_eq_one (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Algebra.trdeg kk g.Eb = 1 := by
  have i1 : AlgebraicIndependent kk (fun _ : PUnit.{u+1} => g.π) :=
    algebraicIndependent_unique_type_iff.2 (Desingularization.SemistableReduction.LevelSubrings.transcendental_of_valuation_lt_one g g.π_ne g.π_lt)
  have b1 : IsTranscendenceBasis kk (fun _ : PUnit.{u+1} => g.π) :=
    i1.isTranscendenceBasis_iff_isAlgebraic.2 ⟨by rw [Set.range_const]; exact Desingularization.SemistableReduction.LevelSubrings.isAlgebraic_adjoin_uniformizer g⟩
  rw [← b1.cardinalMk_eq_trdeg]
  simp

theorem trdeg_formField_eq_trdeg_carrier_add_one (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : Algebra.trdeg kk L.formField = Algebra.trdeg g.Eb K + 1 := by
  letI := Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.algebraOfBaseField g K
  haveI : IsScalarTower kk g.Eb K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ι : L.formField →ₐ[kk] K := { L.incl with commutes' := L.compat }
  apply le_antisymm
  · have h1 : Algebra.trdeg kk L.formField ≤ Algebra.trdeg kk K :=
      trdeg_le_of_injective ι L.incl.injective
    rw [← trdeg_add_eq kk g.Eb (A := K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdeg_carrier_eq_one g, add_comm] at h1
    exact h1
  · have htop : Algebra.adjoin g.Eb (Set.range L.incl) = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨n, c, f, rfl⟩ := L.gen x
      exact Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨f i, rfl⟩)
    haveI : Algebra.IsAlgebraic (Algebra.adjoin g.Eb (Set.range L.incl)) K := by
      rw [htop]
      exact ⟨fun x => isAlgebraic_algebraMap (⟨x, Algebra.mem_top⟩ : (⊤ : Subalgebra g.Eb K))⟩
    obtain ⟨u, -, hu, hb⟩ := exists_isTranscendenceBasis_between (R := g.Eb) (∅ : Set K)
      (Set.range L.incl) (Set.empty_subset _)
      (by simpa [AlgebraicIndepOn] using (algebraMap g.Eb K).injective)
    choose W hW using fun i : u => hu i.2
    have hind : AlgebraicIndependent g.Eb (L.incl ∘ W) := by
      have : L.incl ∘ W = ((↑) : u → K) := funext hW
      rw [this]; exact hb.1
    have h1 : AlgebraicIndependent kk (fun _ : PUnit.{u+1} => L.ϖ) :=
      algebraicIndependent_unique_type_iff.2 (Desingularization.SemistableReduction.LevelSubrings.transcendental_of_valuation_lt_one g L.ne L.lt)
    have h2 := h1.sumElim_comp hind
    have h3 : AlgebraicIndependent kk (Sum.elim W (fun _ : PUnit.{u+1} => L.formUniformizer)) := by
      apply AlgebraicIndependent.of_comp ι
      convert h2 using 1
      ext (i | i)
      · rfl
      · exact L.embedding_formUniformizer_eq_uniformizer
    have h4 := h3.cardinalMk_le_trdeg
    rw [← hb.cardinalMk_eq_trdeg]
    simpa using h4
end

theorem residueFieldTrdegAtLargeLevels_of_cutConsequencesOfHorizontal {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb]
    (hCB : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutConsequencesOfHorizontal g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFieldTrdegAtLargeLevels g := by
  intro A ξ c hξ h1 hcut
  obtain ⟨L₀⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFractionField g A
  have hU := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_uniformizer_of_one_mem_boundaryIdeal A hξ h1
  obtain ⟨⟨s, -, -, hch, hW⟩, -⟩ := A.F.var
  have hξ' : ξ ∈ ⋃ A₀ ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₀ := hW ▸ hξ
  simp only [Set.mem_iUnion] at hξ'
  obtain ⟨A₀, hA₀, hξA₀⟩ := hξ'
  have hess : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsEssentiallyFiniteType ξ := ⟨A₀, (hch A₀ hA₀).1, (hch A₀ hA₀).2.1, hξA₀⟩
  obtain ⟨p, hp, rfl⟩ := hξA₀
  haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_localizationAt hp
  obtain ⟨ResField, _, _, ρ, hρ, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isResidueMap_localizationAt_isFunctionField hp (hch A₀ hA₀).1 hU
  have htr := (hCB A.F.π _ _ ρ 0 c hess (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_spec_self _) hρ hcut h1).1
  obtain ⟨L₁, -, hL₁⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_form_of_residueField.{u} kk g A.K ResField L₀ A₀ p (hch A₀ hA₀).1 hp ρ hρ.1
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨LT, hmat⟩ := hL₁ L hL
  obtain ⟨ρs, hρs, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isResidueMap_residueMapsCompatible L LT ρ hρ hmat
  refine ⟨LT.formField, inferInstance, inferInstance, ρs, hρs, ?_⟩
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdeg_formField_eq_trdeg_carrier_add_one L, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdeg_formField_eq_trdeg_carrier_add_one LT, htr, zero_add, add_assoc]

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
