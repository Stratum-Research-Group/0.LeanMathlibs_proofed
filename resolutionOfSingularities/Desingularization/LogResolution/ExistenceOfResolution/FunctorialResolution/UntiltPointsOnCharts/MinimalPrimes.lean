import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.ChartValuativeCriterion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.AffineStructureMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.LiftingConditions
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.MinimalPrimes
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.isNoetherianRing_sections_of_finiteType {V : Scheme.{u}} (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (U : V.affineOpens)
    (hs : LocallyOfFiniteType s) : IsNoetherianRing Γ(V, U) := by
  have hZ : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  let _ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnAffine s U).toAlgebra
  have : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Γ(V, U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnAffine_finiteType s U hs
  exact Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Γ(V, U)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_not_mem_minimal_prime_le {R : Type u} [CommRing R] [IsNoetherianRing R] (q : Ideal R)
    (hq : q ∈ minimalPrimes R) : ∃ f : R, f ∉ q ∧ ∀ r : Ideal R, r.IsPrime → f ∉ r → q ≤ r := by
  classical
  have hfin := minimalPrimes.finite_of_isNoetherianRing R
  have hqp : q.IsPrime := hq.1.1
  have hsep : ∀ q' ∈ minimalPrimes R, q' ≠ q → ∃ f ∈ q', f ∉ q := by
    intro q' hq' hne
    by_contra h
    push Not at h
    exact hne (le_antisymm h (hq.2 ⟨hq'.1.1, bot_le⟩ h))
  let g : Ideal R → R := fun q' =>
    if h : q' ∈ minimalPrimes R ∧ q' ≠ q then Classical.choose (hsep q' h.1 h.2) else 1
  have hg1 : ∀ q', q' ∈ minimalPrimes R → q' ≠ q → g q' ∈ q' ∧ g q' ∉ q := by
    intro q' h1 h2
    simp only [g, dif_pos (And.intro h1 h2)]
    exact Classical.choose_spec (hsep q' h1 h2)
  have hgq : ∀ q', g q' ∉ q := by
    intro q'
    by_cases h : q' ∈ minimalPrimes R ∧ q' ≠ q
    · exact (hg1 q' h.1 h.2).2
    · simp only [g, dif_neg h]; exact (Ideal.ne_top_iff_one q).1 hqp.ne_top
  refine ⟨∏ q' ∈ hfin.toFinset.erase q, g q', ?_, ?_⟩
  · intro hmem
    have := hqp
    obtain ⟨q', -, hq'⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact hgq q' hq'
  · intro r hr hfr
    obtain ⟨q'', hq'', hle⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ r)
    by_contra hne
    have hne' : q'' ≠ q := fun h => hne (h ▸ hle)
    apply hfr
    have hmem : q'' ∈ hfin.toFinset.erase q := Finset.mem_erase.2 ⟨hne', hfin.mem_toFinset.2 hq''⟩
    exact r.mem_of_dvd (Finset.dvd_prod_of_mem g hmem) (hle (hg1 q'' hq'' hne').1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ideal_not_le_minimal_prime : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.IdealNotInMinimalPrimes.{u} p := by
  intro V s π ι B hV U q hq hπq
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.isNoetherianRing_sections_of_finiteType s U hV.2.1
  obtain ⟨f, hfq, hf⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_not_mem_minimal_prime_le q hq
  have hnd : IsNowhereDense (π.support : Set V) := hV.2.2.2.2.2.2.1
  let qP : PrimeSpectrum Γ(V, U) := ⟨q, hq.1.1⟩
  have hmemW : ∀ r : PrimeSpectrum Γ(V, U), U.2.fromSpec.base r ∈ V.basicOpen f ↔ f ∉ r.asIdeal := by
    intro r
    have h := congrArg (fun W : (Spec Γ(V, U)).Opens => r ∈ W) (U.2.fromSpec_preimage_basicOpen f)
    exact h.to_iff.trans Iff.rfl
  have hW : (V.basicOpen f : Set V) ⊆ (π.support : Set V) := by
    intro y hy
    have hyU : y ∈ (U.1 : Set V) := V.basicOpen_le f hy
    rw [← U.2.range_fromSpec] at hyU
    obtain ⟨r, rfl⟩ := hyU
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.fromSpec_mem_support_iff_ideal_le U r π).2 <| le_trans hπq (hf r.asIdeal r.2 ((hmemW r).1 hy))
  have hsub : (V.basicOpen f : Set V) ⊆ interior (closure (π.support : Set V)) :=
    interior_maximal (hW.trans subset_closure) (V.basicOpen f).isOpen
  have hx : U.2.fromSpec.base qP ∈ (V.basicOpen f : Set V) := (hmemW qP).2 hfq
  have := hsub hx
  rw [hnd] at this
  exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.MinimalPrimes
