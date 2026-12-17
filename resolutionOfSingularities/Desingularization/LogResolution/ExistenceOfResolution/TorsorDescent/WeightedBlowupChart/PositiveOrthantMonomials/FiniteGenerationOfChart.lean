import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.ChartMonoidSplitting
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.ExtendedMonoidCharacters
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PositiveOrthantMonomialsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.FiniteGenerationOfChart
open scoped BigOperators
section
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousChartData p T E r f)
variable {r' f' : ℕ} (ψ : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc ≃+ (Fin r' → ℤ) × (Fin f' → ℤ)) (Q'' : AddSubmonoid (Fin r' → ℤ))
  (g : Fin r → _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomial_symm_fst_mem_adjoin {F : Set K''} (G : Set (Fin r' → ℤ)) (hG : AddSubmonoid.closure G = Q'')
    (hF : ∀ q ∈ G, H.χ (ψ.symm (q, 0)) ∈ F) {q : Fin r' → ℤ} (hq : q ∈ Q'') :
    H.χ (ψ.symm (q, 0)) ∈ Algebra.adjoin k F := by
  rw [← hG] at hq
  induction hq using AddSubmonoid.closure_induction with
  | mem q hq => exact Algebra.subset_adjoin (hF q hq)
  | zero => rw [Prod.mk_zero_zero, map_zero, H.χ_zero]; exact Subalgebra.one_mem _
  | add a b _ _ ha hb =>
    have e : ((a + b, (0 : Fin f' → ℤ)) : (Fin r' → ℤ) × (Fin f' → ℤ)) = (a, 0) + (b, 0) := by simp
    rw [e, map_add, H.χ_add]; exact Subalgebra.mul_mem _ ha hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.blowupChart_fg (hE0 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E).FG) (hQfg : Q''.FG) (hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.ChartMonoidSplits H ψ Q'' g) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g).FG := by
  classical
  obtain ⟨G, hG, -⟩ := hQfg.exists_minimal_closure_eq
  obtain ⟨sE, hsE⟩ := hE0
  set F : Set K'' := (fun q => H.χ (ψ.symm (q, 0))) '' (G : Set (Fin r' → ℤ)) ∪ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomialParameter H ψ) with hF
  have hQt : ∀ x ∈ _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g, H.χ x ∈ Algebra.adjoin k F := by
    intro x hx
    obtain ⟨h1, h2⟩ := (hmem x).1 hx
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomial_eq_mul_monomial_fst_snd H ψ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomial_symm_zero_eq_prod_monomialParameter H ψ _ h2]
    refine Subalgebra.mul_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomial_symm_fst_mem_adjoin H ψ Q'' (G : Set (Fin r' → ℤ)) hG
      (fun q hq => Or.inl ⟨q, hq, rfl⟩) h1) ?_
    apply prod_mem; intro j _; apply pow_mem; apply Algebra.subset_adjoin; exact Or.inr ⟨j, rfl⟩
  have hFfin : F.Finite := by
    refine Set.Finite.union (Set.Finite.image _ G.finite_toSet) (Set.finite_range _)
  have hfin : ((sE : Set K'') ∪ F).Finite := Set.Finite.union sE.finite_toSet hFfin
  refine Subalgebra.fg_def.2 ⟨_, hfin, ?_⟩
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (hx | (⟨q, hq, rfl⟩ | ⟨j, rfl⟩))
    · refine Algebra.subset_adjoin (Or.inl ?_)
      rw [← hsE]; exact Algebra.subset_adjoin hx
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomial_mem_blowupChart H g (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.symm_fst_mem_torificChartMonoid H ψ Q'' g hmem (hG ▸ AddSubmonoid.subset_closure hq))
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomial_mem_blowupChart H g (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.symm_single_mem_torificChartMonoid H ψ Q'' g hmem j)
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨y, hy, rfl⟩)
    · have : x ∈ Algebra.adjoin k (sE : Set K'') := by rw [hsE]; exact hx
      exact Algebra.adjoin_mono Set.subset_union_left this
    · exact Algebra.adjoin_mono Set.subset_union_right (hQt y hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.isFractionField_blowupChart {c : K'} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartSetting p T E r c f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g) := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hT.chart.2.1 x
  exact ⟨a, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.le_blowupChart H hT.inv g ha, b, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.le_blowupChart H hT.inv g hb, hb0, rfl⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.FiniteGenerationOfChart
