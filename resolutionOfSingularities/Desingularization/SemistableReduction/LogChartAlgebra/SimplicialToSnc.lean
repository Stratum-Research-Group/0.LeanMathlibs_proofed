import Desingularization.SemistableReduction.LogChartAlgebra.TrivialLogBlowup
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem ord_one (hL : LocalToricStructure k) {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀)
    {ξ : Subalgebra k K} (hξ : IsPoint ξ) (hc : IsBoundaryComponent (Desingularization.LogRegularModels.pullback X π₀) ξ) : ord (Desingularization.LogRegularModels.pullback X π₀) ξ 1 = 0 := by
  have h1 := one_mem_mono hX hπ ξ
  exact (((hL.ordF K (Desingularization.LogRegularModels.pullback X π₀) ξ hξ hc).1 1 h1 1 h1).2.2.2).mpr
    ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩

theorem isSimplicial_of_strata (hL : LocalToricStructure k) {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ V)
    (hs : ∀ η ∈ strata V (Desingularization.LogRegularModels.pullback X π₀), IsSimplicial V (Desingularization.LogRegularModels.pullback X π₀) η) {R : Subalgebra k K} (hR : R ∈ V) :
    IsSimplicial V (Desingularization.LogRegularModels.pullback X π₀) R := by
  have hX : Desingularization.LogRegularModels.IsNormalVariety X := hG.1
  have hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀ := hG.2.1
  have hV : Desingularization.LogRegularModels.IsNormalVariety V := hG.2.2.1
  obtain ⟨η, hηV, hRη, hηs, -, hcomp⟩ := hL.face K X π₀ V hG R hR 1 (one_mem_mono hX hπ R)
  have hc : components V (Desingularization.LogRegularModels.pullback X π₀) η = components V (Desingularization.LogRegularModels.pullback X π₀) R := by
    ext ξ
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, le_trans hRη h2, h3⟩
    · intro hξ
      exact ⟨hξ.1, (hcomp ξ hξ).mpr (ord_one hL hX hπ (isPoint_of_isNormalVariety hV hξ.1) hξ.2.2), hξ.2.2⟩
  have hS : IsSimplicial V (Desingularization.LogRegularModels.pullback X π₀) η := hs η ⟨hηV, hηs⟩
  unfold IsSimplicial at hS ⊢
  rw [monomialLattice_eq_orderLattice] at hS ⊢
  rw [hc] at hS
  have := hS
  refine AddSubgroup.finiteIndex_of_le (H := orderLattice (Desingularization.LogRegularModels.pullback X π₀) (components V (Desingularization.LogRegularModels.pullback X π₀) R) (Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η)) (orderLattice_le_of_ord_eq ?_)
  intro m' hm'
  obtain ⟨m, hm, hu⟩ := (hL.gen K X π₀ V hG R hR η hηV hRη).2 m' hm'
  refine ⟨m, hm, fun ξ hξ => ?_⟩
  have hξ' : ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) η := by rw [hc]; exact hξ
  have hη : η ≤ ξ := hξ'.2.1
  have hu' : Desingularization.LogRegularModels.IsUnitIn ξ (m' / m) := ⟨hη hu.1, hu.2.1, hη hu.2.2⟩
  have hm0 : m ≠ 0 := hm.2.1
  have := (hL.ordF K (Desingularization.LogRegularModels.pullback X π₀) ξ (isPoint_of_isNormalVariety hV hξ.1) hξ.2.2).2 (m' / m) hu' m
  rwa [div_mul_cancel₀ m' hm0] at this

theorem strata_isSimplicial_of_minimalNonSimplicialStrata_empty {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hfin : (strata V π).Finite)
    (h0 : minimalNonSimplicialStrata V π = ∅) : ∀ η ∈ strata V π, IsSimplicial V π η := by
  by_contra hne
  push Not at hne
  have hNf : {η | η ∈ strata V π ∧ ¬ IsSimplicial V π η}.Finite := hfin.subset (fun η h => h.1)
  obtain ⟨η, hη⟩ := hNf.exists_maximal (by obtain ⟨η, h1, h2⟩ := hne; exact ⟨η, h1, h2⟩)
  have hmem : η ∈ minimalNonSimplicialStrata V π := ⟨hη.prop.1, hη.prop.2, fun ρ hρ hle hne' => by
    by_contra hs
    exact hne' (le_antisymm (hη.2 ⟨hρ, hs⟩ hle) hle)⟩
  rw [h0] at hmem
  exact hmem

theorem exists_logBlowup_minimalNonSimplicialStrata_empty (hL : LocalToricStructure k) (hP1 : StarSubdivisionRemovesMinimalNonSimplicial k) (hC : LogBlowupTransitive k) (hN : NormalizedBlowupChartDescription k) (hB : SubalgebraSpectrumProperties k)
    {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} :
    ∀ n : ℕ, ∀ V : Desingularization.LogRegularModels.Model k K, (minimalNonSimplicialStrata V (Desingularization.LogRegularModels.pullback X π₀)).ncard = n → IsGoodModelOver X π₀ V →
      ∃ V₁, IsLogBlowup (Desingularization.LogRegularModels.pullback X π₀) V V₁ ∧ IsGoodModelOver X π₀ V₁ ∧ minimalNonSimplicialStrata V₁ (Desingularization.LogRegularModels.pullback X π₀) = ∅ ∧
        ∀ R ∈ V, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R → R ∈ V₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V hn hG
  have hX : Desingularization.LogRegularModels.IsNormalVariety X := hG.1
  have hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀ := hG.2.1
  have hV : Desingularization.LogRegularModels.IsNormalVariety V := hG.2.2.1
  by_cases h0 : (minimalNonSimplicialStrata V (Desingularization.LogRegularModels.pullback X π₀)).Nonempty
  · obtain ⟨J, hJ, hJm, hG', hlt, hsnc⟩ := hP1 K X π₀ V hG h0
    have hfin : (minimalNonSimplicialStrata V (Desingularization.LogRegularModels.pullback X π₀)).Finite := (hL.strata K X π₀ V hG).subset (fun η h => h.1)
    have hlt' : (minimalNonSimplicialStrata (Desingularization.LogRegularModels.normalizedBlowup V J) (Desingularization.LogRegularModels.pullback X π₀)).ncard < n := hn ▸ Set.ncard_lt_ncard hlt hfin
    obtain ⟨V₁, hb, hG₁, he, hs⟩ := ih _ hlt' (Desingularization.LogRegularModels.normalizedBlowup V J) rfl hG'
    refine ⟨V₁, hC K X π₀ V (Desingularization.LogRegularModels.normalizedBlowup V J) V₁ hG ⟨J, hJ, hJm, rfl⟩ hb, hG₁, he, fun R hR hsR => hs R ?_ hsR⟩
    exact mem_normalizedBlowup_of_one_mem hN hV hJ hR (hsnc R hR hsR)
  · exact ⟨V, isLogBlowup_refl hN hB hX hπ hV, hG, Set.not_nonempty_iff_eq_empty.mp h0, fun R hR _ => hR⟩

theorem exists_logBlowup_snc_of_isSimplicial (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k) (hN : NormalizedBlowupChartDescription k) (hB : SubalgebraSpectrumProperties k)
    {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} :
    ∀ a : ℕ ×ₗ ℕ, ∀ V : Desingularization.LogRegularModels.Model k K, multiplicityMeasure V (Desingularization.LogRegularModels.pullback X π₀) = a → IsGoodModelOver X π₀ V →
      (∀ R ∈ V, IsSimplicial V (Desingularization.LogRegularModels.pullback X π₀) R) →
      ∃ V', IsLogBlowup (Desingularization.LogRegularModels.pullback X π₀) V V' ∧ (∀ R ∈ V', Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R) ∧
        ∀ R ∈ V, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R → R ∈ V' := by
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  intro V ha hG hS
  have hX : Desingularization.LogRegularModels.IsNormalVariety X := hG.1
  have hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀ := hG.2.1
  have hV : Desingularization.LogRegularModels.IsNormalVariety V := hG.2.2.1
  by_cases h : ∃ R ∈ V, ¬ Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R
  · obtain ⟨J, hJ, hJm, hG', hS', hlt, hsnc⟩ := hP2 K X π₀ V hG hS h
    have hlt' : multiplicityMeasure (Desingularization.LogRegularModels.normalizedBlowup V J) (Desingularization.LogRegularModels.pullback X π₀) < a := by rw [← ha]; exact hlt
    obtain ⟨V', hb, hs', hp⟩ := ih _ hlt' (Desingularization.LogRegularModels.normalizedBlowup V J) rfl hG' hS'
    exact ⟨V', hC K X π₀ V (Desingularization.LogRegularModels.normalizedBlowup V J) V' hG ⟨J, hJ, hJm, rfl⟩ hb, hs',
      fun R hR hsR => hp R (mem_normalizedBlowup_of_one_mem hN hV hJ hR (hsnc R hR hsR)) hsR⟩
  · push Not at h
    exact ⟨V, isLogBlowup_refl hN hB hX hπ hV, h, fun R hR _ => hR⟩

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals
