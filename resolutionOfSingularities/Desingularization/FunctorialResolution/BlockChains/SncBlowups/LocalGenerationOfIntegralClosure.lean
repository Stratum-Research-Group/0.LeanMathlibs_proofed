import Desingularization.SemistableReduction.SncBlowups.LocalGenerationOfIntegralClosure
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GluedStarIdeal
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.localGeneration_of_integralClosure {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hI : IntegralClosureProperties k) (hId : CoherentIdealProperties k)
    (hN : NormalizedBlowupChartDescription k) (hV : NormalVarietyProperties k) (hRB : NormalizedClosureProperties k) (hCS : ExistsChartBlowupSnc k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncOfFiniteCoverBlowup k := by
  classical
  intro A ξ r c E φ σ K' _ _ F' c' ρ a hS hR ha hsnc hc
  let Good : Subalgebra k A.K → Prop := fun O => Desingularization.LogRegularModels.IsAffineChart O ∧ Desingularization.LogRegularModels.spec O ⊆ A.space ∧ O ≤ ξ ∧
    ∃ φ₀ ∈ O, ∃ p ∈ O, ∃ x : Fin r → A.K, (∀ i, x i ∈ O) ∧ IsGeneratedOn O φ {φ₀} ∧ IsGeneratedOn O A.F.π {p} ∧
      ∀ i, IsGeneratedOn O (E i) {x i}
  have hgood : ∀ R ∈ A.space, R ≤ ξ → ∃ O, Good O ∧ R ∈ Desingularization.LogRegularModels.spec O := by
    intro R hRX hRξ
    obtain ⟨O, hO, hRO, hOX, φ₀, h1, p, h2, x, h3, g1, g2, g3⟩ := exists_isChart_isGeneratedOn_singleton hB hV A.F.var hRX
      hS.phi.1.1.1 A.F.idl (fun i => (hS.E_st i).1.1.1) (hS.phi.2 R hRX) (A.pp R hRX)
      (fun i => (hS.E_st i).2 R hRX)
    exact ⟨O, ⟨hO, hOX, (le_of_mem_spec hRO).trans hRξ, φ₀, h1, p, h2, x, h3, g1, g2, g3⟩, hRO⟩
  let U : Option (Subalgebra k A.K) → Desingularization.LogRegularModels.Model k A.K := fun i => match i with
    | none => {R ∈ A.space | ¬ R ≤ ξ}
    | some O => if Good O then Desingularization.LogRegularModels.spec O else ∅
  have hUo : ∀ i, Desingularization.LogRegularModels.IsOpenSubspace (U i) A.space := by
    rintro (_ | O)
    · exact (hId.closure A.F.var hS.mem hS.ne).2
    · show Desingularization.LogRegularModels.IsOpenSubspace (if Good O then Desingularization.LogRegularModels.spec O else ∅) A.space
      split_ifs with hg
      · exact ⟨hg.2.1, fun R hR => ⟨O, hg.1, hR, le_rfl⟩⟩
      · exact ⟨Set.empty_subset _, fun R hR => absurd hR (Set.notMem_empty R)⟩
  obtain ⟨sc, hscf, hsc⟩ := hV.subcover U A.F.var hUo
  let G : Set (Subalgebra k A.K) := {O | some O ∈ sc ∧ Good O}
  have hGf : G.Finite := (hscf.preimage (Option.some_injective _).injOn).subset (fun O hO => hO.1)
  have hcov : ∀ R ∈ A.space, R ≤ ξ → ∃ O ∈ G, R ∈ Desingularization.LogRegularModels.spec O := by
    intro R hRX hRξ
    obtain ⟨O, hO, hRO⟩ := hgood R hRX hRξ
    have hmem : R ∈ ⋃ i, U i := Set.mem_iUnion.2 ⟨some O, by
      show R ∈ (if Good O then Desingularization.LogRegularModels.spec O else ∅); rw [if_pos hO]; exact hRO⟩
    rw [hsc] at hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
    obtain ⟨his, hRi⟩ := Set.mem_iUnion.1 hi
    rcases i with _ | O'
    · exact absurd hRξ hRi.2
    · have h' : R ∈ (if Good O' then Desingularization.LogRegularModels.spec O' else ∅) := hRi
      by_cases hg : Good O'
      · rw [if_pos hg] at h'; exact ⟨O', ⟨his, hg⟩, h'⟩
      · rw [if_neg hg] at h'; exact absurd h' (Set.notMem_empty R)
  have hstep : ∀ O ∈ G, ∃ s₀ d₀ : ℕ, ∀ s ≥ s₀, ∀ d ≥ d₀, ∃ e₀ : ℕ, ∀ e ≥ e₀,
      ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncOfFiniteCoverBlowup.globalWeightedBlowupIdeal A E F' ρ a s d e), O ≤ R → R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R := by
    rintro O ⟨-, hO, hOX, hOξ, φ₀, h1, p, h2, x, h3, g1, g2, g3⟩
    exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncOfFiniteCoverBlowup.exists_globalWeightedBlowupIdeal_isRegularWithNormalCrossings hB hI hId hN hRB hCS hS hR ha hsnc hc hO hOX hOξ h1 h2 x h3 g1 g2 g3
  choose! s₀ d₀ hsd using hstep
  have he : ∀ O ∈ G, ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncOfFiniteCoverBlowup.globalWeightedBlowupIdeal A E F' ρ a (hGf.toFinset.sup s₀)
      (hGf.toFinset.sup d₀) e), O ≤ R → R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R := fun O hO =>
    hsd O hO _ (Finset.le_sup (f := s₀) (hGf.mem_toFinset.2 hO)) _
      (Finset.le_sup (f := d₀) (hGf.mem_toFinset.2 hO))
  choose! e₀ he₀ using he
  refine ⟨hGf.toFinset.sup s₀, hGf.toFinset.sup d₀, hGf.toFinset.sup e₀, fun R hRn hRξ => ?_⟩
  obtain ⟨R0, hR0X, j, -, -, B, -, -, hdom⟩ := id hRn
  obtain ⟨O, hOG, hR0O⟩ := hcov R0 hR0X (hdom.1.trans hRξ)
  exact he₀ O hOG _ (Finset.le_sup (f := e₀) (hGf.mem_toFinset.2 hOG)) R hRn
    ((le_of_mem_spec hR0O).trans hdom.1) hRξ

end Desingularization.SemistableReduction.SingularLocusIdeals
