import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupUnitIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem ord_one_eq_zero_of_isPoint (hL : LocalToricProperties k) {X : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hπ : IsCoherentIdeal X π₀)
    {ξ : Subalgebra k K} (hξ : IsPoint ξ) (hc : IsBoundaryComponent (pullback X π₀) ξ) : ord (pullback X π₀) ξ 1 = 0 := by
  have h1 := one_mem_monomials hX hπ ξ
  refine (((hL.ordF K (pullback X π₀) ξ hξ hc).1 1 h1 1 h1).2.2.2).mpr ?_
  refine ⟨ξ.one_mem, one_ne_zero, ?_⟩
  rw [inv_one]
  exact ξ.one_mem

theorem isSimplicial_of_forall_strata (hL : LocalToricProperties k) {X : BirationalSpace k K} {π₀ : IdealSheaf k K} {V : BirationalSpace k K} (hG : IsGoodOver X π₀ V)
    (hs : ∀ η ∈ strata V (pullback X π₀), IsSimplicial V (pullback X π₀) η) {R : Subalgebra k K} (hR : R ∈ V) :
    IsSimplicial V (pullback X π₀) R := by
  have hX : IsNormalSeparatedVariety X := hG.1
  have hπ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalSeparatedVariety V := hG.2.2.1
  obtain ⟨η, hηV, hRη, hηs, -, hcomp⟩ := hL.face K X π₀ V hG R hR 1 (one_mem_monomials hX hπ R)
  have hc : components V (pullback X π₀) η = components V (pullback X π₀) R := by
    ext ξ
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, le_trans hRη h2, h3⟩
    · intro hξ
      exact ⟨hξ.1, (hcomp ξ hξ).mpr (ord_one_eq_zero_of_isPoint hL hX hπ (isPoint_of_mem hV hξ.1) hξ.2.2), hξ.2.2⟩
  have hS : IsSimplicial V (pullback X π₀) η := hs η ⟨hηV, hηs⟩
  unfold IsSimplicial at hS ⊢
  rw [monomialLattice_eq_orderLatticeOn] at hS ⊢
  rw [hc] at hS
  refine AddSubgroup.finiteIndex_of_le
    (H := orderLatticeOn (pullback X π₀) (components V (pullback X π₀) R) (monomials (pullback X π₀) η)) (orderLatticeOn_le_of_forall_exists_ord_eq ?_)
  intro m' hm'
  obtain ⟨m, hm, hu⟩ := (hL.gen K X π₀ V hG R hR η hηV hRη).2 m' hm'
  refine ⟨m, hm, fun ξ hξ => ?_⟩
  have hξ' : ξ ∈ components V (pullback X π₀) η := by rw [hc]; exact hξ
  have hη : η ≤ ξ := hξ'.2.1
  have hu' : IsUnitIn ξ (m' / m) := ⟨hη hu.1, hu.2.1, hη hu.2.2⟩
  have hm0 : m ≠ 0 := hm.2.1
  have key := (hL.ordF K (pullback X π₀) ξ (isPoint_of_mem hV hξ.1) hξ.2.2).2 (m' / m) hu' m
  rwa [div_mul_cancel₀ m' hm0] at key

theorem isSimplicial_of_minimalNonSimplicialStrata_eq_empty {V : BirationalSpace k K} {π : IdealSheaf k K} (hfin : (strata V π).Finite)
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

theorem exists_isLogBlowup_minimalNonSimplicialStrata_eq_empty (hL : LocalToricProperties k) (hP1 : StarSubdivisionShrinksMinNonSimplicial k) (hC : LogBlowupTransitive k) (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k)
    {X : BirationalSpace k K} {π₀ : IdealSheaf k K} :
    ∀ n : ℕ, ∀ V : BirationalSpace k K, (minimalNonSimplicialStrata V (pullback X π₀)).ncard = n → IsGoodOver X π₀ V →
      ∃ V₁, IsLogBlowup (pullback X π₀) V V₁ ∧ IsGoodOver X π₀ V₁ ∧ minimalNonSimplicialStrata V₁ (pullback X π₀) = ∅ ∧
        ∀ R ∈ V, IsSimpleNormalCrossingsAt (pullback X π₀) R → R ∈ V₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V hn hG
  have hX : IsNormalSeparatedVariety X := hG.1
  have hπ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalSeparatedVariety V := hG.2.2.1
  by_cases h0 : (minimalNonSimplicialStrata V (pullback X π₀)).Nonempty
  · obtain ⟨J, hJ, hJm, hG', hlt, hsnc⟩ := hP1 K X π₀ V hG h0
    have hfin : (minimalNonSimplicialStrata V (pullback X π₀)).Finite := (hL.strata K X π₀ V hG).subset (fun η h => h.1)
    have hlt' : (minimalNonSimplicialStrata (normalizedBlowup V J) (pullback X π₀)).ncard < n := hn ▸ Set.ncard_lt_ncard hlt hfin
    obtain ⟨V₁, hb, hG₁, he, hs⟩ := ih _ hlt' (normalizedBlowup V J) rfl hG'
    refine ⟨V₁, hC K X π₀ V (normalizedBlowup V J) V₁ hG ⟨J, hJ, hJm, rfl⟩ hb, hG₁, he,
      fun R hR hsR => hs R ?_ hsR⟩
    exact mem_normalizedBlowup_of_one_mem hN hV hJ hR (hsnc R hR hsR)
  · exact ⟨V, isLogBlowup_refl hN hB hX hπ hV, hG, Set.not_nonempty_iff_eq_empty.mp h0,
      fun R hR _ => hR⟩

theorem exists_isLogBlowup_isSimpleNormalCrossingsAt (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k) (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k)
    {X : BirationalSpace k K} {π₀ : IdealSheaf k K} :
    ∀ a : ℕ ×ₗ ℕ, ∀ V : BirationalSpace k K, multiplicityMeasure V (pullback X π₀) = a → IsGoodOver X π₀ V →
      (∀ R ∈ V, IsSimplicial V (pullback X π₀) R) →
      ∃ V', IsLogBlowup (pullback X π₀) V V' ∧ (∀ R ∈ V', IsSimpleNormalCrossingsAt (pullback X π₀) R) ∧
        ∀ R ∈ V, IsSimpleNormalCrossingsAt (pullback X π₀) R → R ∈ V' := by
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  intro V ha hG hS
  have hX : IsNormalSeparatedVariety X := hG.1
  have hπ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalSeparatedVariety V := hG.2.2.1
  by_cases h : ∃ R ∈ V, ¬ IsSimpleNormalCrossingsAt (pullback X π₀) R
  · obtain ⟨J, hJ, hJm, hG', hS', hlt, hsnc⟩ := hP2 K X π₀ V hG hS h
    have hlt' : multiplicityMeasure (normalizedBlowup V J) (pullback X π₀) < a := by rw [← ha]; exact hlt
    obtain ⟨V', hb, hs', hp⟩ := ih _ hlt' (normalizedBlowup V J) rfl hG' hS'
    exact ⟨V', hC K X π₀ V (normalizedBlowup V J) V' hG ⟨J, hJ, hJm, rfl⟩ hb, hs',
      fun R hR hsR => hp R (mem_normalizedBlowup_of_one_mem hN hV hJ hR (hsnc R hR hsR)) hsR⟩
  · push Not at h
    exact ⟨V, isLogBlowup_refl hN hB hX hπ hV, h, fun R hR _ => hR⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups
