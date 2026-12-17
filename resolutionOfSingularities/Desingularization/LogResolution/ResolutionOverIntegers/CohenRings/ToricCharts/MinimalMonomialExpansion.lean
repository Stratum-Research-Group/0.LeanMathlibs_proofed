import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricLogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialSpanIntersection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MinimalMonomialSupport
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ChartAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MinimalExponents Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (MonomialSpanInterSubset ExistsMinimalMonomialExpansion ExistsToricChartOfPrincipal ToricChartMonomialProperties)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure (HasPrincipalOpenNeighborhood HasPrincipalOpenNeighborhood.and HasPrincipalOpenNeighborhood.mem_spanIn HasPrincipalOpenNeighborhood.forall_of_fintype chartAxioms_of_frobeniusLiftBase exists_generator_of_isPrincipalAt_or_isSncAt)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood (ExistsMinimalMonomialExpansionOfToricChartMonomial)
universe u

theorem monomialSpanInterSubset_of_toricChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hE : ExistsToricChartOfPrincipal Λ) (hM : ToricChartMonomialProperties Λ) :
    MonomialSpanInterSubset Λ := by
  intro p _ κ _ _ red ee m sb t ph hW K _ _ _ π R C hpt hpu hpπ htπ hPS hπR E E' hE₁ hE₂
  have hBa := chartAxioms_of_frobeniusLiftBase hW
  by_cases h1r : (1 : K) ∈ radicalIn R (π R)
  · exact monomialSpan_inter_subset_of_one_mem_radicalIn C h1r E E'
  obtain ⟨A, hA, hRA⟩ := hpt
  obtain ⟨g, hgA, hπg, hgrad⟩ := exists_generator_of_isPrincipalAt_or_isSncAt hW hA hRA hπR hPS
  have hN : HasPrincipalOpenNeighborhood A R (fun R' => (p : K) ∈ spanIn R' {g} ∧ ∀ i, algebraMap Λ K (t i) ∈ spanIn R' {g}) :=
    HasPrincipalOpenNeighborhood.and hBa (HasPrincipalOpenNeighborhood.mem_spanIn hBa hRA (hπg hpπ)) (HasPrincipalOpenNeighborhood.forall_of_fintype hBa _ fun i => HasPrincipalOpenNeighborhood.mem_spanIn hBa hRA (hπg (htπ i)))
  obtain ⟨s₀, hs₀A, hs₀U, hN⟩ := hN
  obtain ⟨hA₁, hspec₁⟩ := hBa.away_chart hA hs₀A hs₀U.2.1
  have hRA₁ : R ∈ spec (away A s₀) := by rw [hspec₁]; exact ⟨hRA, hs₀U⟩
  have hgA₁ : g ∈ away A s₀ := Algebra.subset_adjoin (Or.inl hgA)
  let π' : IdealSheaf Λ K := fun R' => spanIn R' {g}
  have hradg : radicalIn R (π R) = radicalIn R {g} :=
    Set.Subset.antisymm ((radicalIn_mono hπg).trans (radicalIn_spanIn R {g}).subset)
      ((radicalIn_mono (Set.singleton_subset_iff.2 hgrad)).trans (radicalIn_idem R (π R)).subset)
  have hrr : radicalIn R (π R) = radicalIn R (π' R) := by
    show radicalIn R (π R) = radicalIn R (spanIn R {g}); rw [radicalIn_spanIn]; exact hradg
  have h1 : (1 : K) ∉ π' R := by
    intro h1g
    apply h1r
    rw [hrr]; exact ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1g⟩
  let C' : LogCoordinates R (π' R) := logCoordOfRadicalEq hπR hrr C
  obtain ⟨s, hsA₁, hsU, α, ⟨T, -⟩, -⟩ := hE p κ red ee m sb t ph hW K π' (away A s₀) R {g} hpu hA₁ hRA₁
    (Set.finite_singleton g) ⟨Set.singleton_subset_iff.2 hgA₁, fun R' _ => rfl⟩
    (fun R' hR' => by rw [hspec₁] at hR'; exact (hN R' hR'.1 hR'.2).1)
    (fun R' hR' i => by rw [hspec₁] at hR'; exact (hN R' hR'.1 hR'.2).2 i)
    h1 ⟨g, rfl⟩ C'
  have hRA₂ : R ∈ spec (away (away A s₀) s) := by
    rw [(hBa.away_chart hA₁ hsA₁ hsU.2.1).2]; exact ⟨hRA₁, hsU⟩
  obtain ⟨-, -, -, -, he, -⟩ := hM p κ red ee m sb t ph hW K (away (away A s₀) s) C'.Q C'.e α hpu T R hRA₂
  have key := (he E E' hE₁ hE₂).1
  have e1 : C.monomialSpan E = monomialSpanOfSet R C'.e E := monomialSpan_eq_monomialSpanOfSet C E
  have e2 : C.monomialSpan E' = monomialSpanOfSet R C'.e E' := monomialSpan_eq_monomialSpanOfSet C E'
  have e3 : C.monomialSpan (E ∩ E') = monomialSpanOfSet R C'.e (E ∩ E') := monomialSpan_eq_monomialSpanOfSet C (E ∩ E')
  rw [e1, e2, e3, key]

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee m : ℕ} {sb : Fin ee → Λ} {t : Fin m → Λ} {ph : Λ →+* Λ}

theorem exists_minimal_monomial_expansion_of_isPrincipalAt_or_isSncAt (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) (hI : MonomialSpanInterSubset Λ) {K : Type u} [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {π : IdealSheaf Λ K} {R : Subalgebra Λ K} (C : LogCoordinates R (π R))
    (hR : IsChartPoint R) (hπ : π R ⊆ R) (hpu : ¬ IsUnit (p : Λ)) (hpπ : (p : K) ∈ π R)
    (htπ : ∀ i, algebraMap Λ K (t i) ∈ π R) (hPS : IsPrincipalAt π R ∨ IsSncAt π R) {f : K} (hf : f ∈ R) :
    ∃ T : Set K, T.Finite ∧ T ⊆ boundaryMonoid π R ∧ f ∈ spanIn R T ∧
      ∀ M ⊆ boundaryMonoid π R, f ∈ spanIn R M → T ⊆ spanIn R M := by
  classical
  haveI := hW.noeth
  obtain ⟨hloc, -, -, hnoeth, -⟩ := NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint hR
  have : IsLocalRing R := NormalAffineChart.isLocalSubalgebra_iff.1 hloc
  let E₀ : Set (Fin C.r → ℤ) := {a | a ∈ C.Q ∧ ∀ E, C.IsMonoidIdeal E → f ∈ C.monomialSpan E → a ∈ E}
  have hE₀ : C.IsMonoidIdeal E₀ := ⟨fun a ha => ha.1, fun a ha b hb =>
    ⟨C.Q.add_mem ha.1 hb, fun E hE hfE => hE.2 a (ha.2 E hE hfE) b hb⟩⟩
  have hQ : C.IsMonoidIdeal (C.Q : Set (Fin C.r → ℤ)) := ⟨subset_rfl, fun a ha b hb => C.Q.add_mem ha hb⟩
  have hfQ : f ∈ C.monomialSpan (C.Q : Set (Fin C.r → ℤ)) := by
    have : (⟨f, hf⟩ : R) • C.monomial 0 ∈ Submodule.span R (C.monomial '' (C.Q : Set (Fin C.r → ℤ))) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, C.Q.zero_mem, rfl⟩)
    have e : (⟨f, hf⟩ : R) • C.monomial 0 = f := by rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MinimalExponents.monomial_zero]; exact mul_one f
    change f ∈ Submodule.span R (C.monomial '' (C.Q : Set (Fin C.r → ℤ)))
    rw [← e]; exact this
  have hfin : ∀ s : Finset (Fin C.r → ℤ), ∃ D, C.IsMonoidIdeal D ∧ f ∈ C.monomialSpan D ∧ ∀ a ∈ s, a ∉ E₀ → a ∉ D := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨C.Q, hQ, hfQ, by simp⟩
    | insert a s ha ih =>
      obtain ⟨D, hD, hfD, hs⟩ := ih
      by_cases hgood : a ∉ E₀ ∧ a ∈ C.Q
      · have : ¬ ∀ E, C.IsMonoidIdeal E → f ∈ C.monomialSpan E → a ∈ E := fun h => hgood.1 ⟨hgood.2, h⟩
        push Not at this
        obtain ⟨E, hE, hfE, haE⟩ := this
        refine ⟨D ∩ E, isMonoidIdeal_inter hD hE,
          hI p κ red ee m sb t ph hW K π R C hR hpu hpπ htπ hPS hπ D E hD hE ⟨hfD, hfE⟩, fun b hb hbE => ?_⟩
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact fun h => haE h.2
        · exact fun h => hs b hb hbE h.1
      · refine ⟨D, hD, hfD, fun b hb hbE => ?_⟩
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact fun h => hgood ⟨hbE, hD.1 h⟩
        · exact hs b hb hbE
  let P := IsLocalRing.maximalIdeal R
  let J := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MinimalExponents.monomialIdeal C E₀
  have hstep : ∀ N : ℕ, (⟨f, hf⟩ : R) ∈ J ⊔ P ^ N := by
    intro N
    obtain ⟨D, hD, hfD, hs⟩ := hfin (finite_monomial_not_mem_maximalIdeal_pow C N).toFinset
    have hfD' := (mem_monomialSpan_iff C hD.1 ⟨f, hf⟩).1 hfD
    refine (Ideal.span_le.2 ?_) hfD'
    rintro y ⟨a, haD, hy⟩
    by_cases haE : a ∈ E₀
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨a, haE, hy⟩)
    · apply Ideal.mem_sup_right
      have hnot : a ∉ (finite_monomial_not_mem_maximalIdeal_pow C N).toFinset := fun h => hs a h haE haD
      rw [Set.Finite.mem_toFinset] at hnot
      have hyy : y = ⟨C.monomial a, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MinimalExponents.monomial_mem C (hD.1 haD)⟩ := Subtype.ext hy
      by_contra hc
      exact hnot ⟨hD.1 haD, hyy ▸ hc⟩
  have hfJ : (⟨f, hf⟩ : R) ∈ J := mem_of_forall_mem_sup_maximalIdeal_pow J _ hstep
  have hfE₀ : f ∈ C.monomialSpan E₀ := (mem_monomialSpan_iff C hE₀.1 ⟨f, hf⟩).2 hfJ
  have hS : C.monomial '' E₀ ⊆ R := fun _ ⟨a, ha, h⟩ => h ▸ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MinimalExponents.monomial_mem C (hE₀.1 ha)
  obtain ⟨T, hTS, hTfin, hTeq⟩ := AwayLocalization.exists_finite_subset_spanIn_eq hnoeth hS
  refine ⟨T, hTfin, fun t ht => ?_, ?_, fun M hM hfM => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hTS ht; exact monomial_mem_boundaryMonoid C hπ (hE₀.1 ha)
  · rw [hTeq]; exact hfE₀
  · obtain ⟨E, hE, hME⟩ := exists_isMonoidIdeal_spanIn_eq_monomialSpan C M hM
    rw [hME] at hfM ⊢
    intro t ht
    obtain ⟨a, ha, rfl⟩ := hTS ht
    exact Submodule.subset_span ⟨a, ha.2 E hE hfM, rfl⟩

end

theorem minimalExponentOfChartAxioms (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : ExistsMinimalMonomialExpansionOfToricChartMonomial Λ := by
  intro p _ κ _ _ red ee m sb t ph hW hB hE hM
  intro K _ _ _ X π₀ V p' hp hpu hpπ htπ hG R hRV hPS f hf
  obtain rfl := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure.eq_of_prime_of_not_isUnit_natCast hW hp hpu
  obtain ⟨hX, hπ, hV, hOv, hgood⟩ := hG
  obtain ⟨C⟩ := hgood R hRV
  obtain ⟨R₀, hR₀, hd⟩ := hOv R hRV
  exact exists_minimal_monomial_expansion_of_isPrincipalAt_or_isSncAt hW (monomialSpanInterSubset_of_toricChart Λ hE hM) C (isChartPoint_of_isNormalVariety hV hRV) (pullback_subset hX hπ R) hpu
    (natCast_mem_pullback hpπ hR₀ hd) (fun i => Submodule.subset_span ⟨R₀, hR₀, hd, htπ R₀ hR₀ i⟩) hPS hf

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ChartAxioms
