import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TorusCharacterMonomials
import Desingularization.LogResolution.TorusFamilies.TorificationLatticeSplitting
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogCoordinatesGenerate
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PBasisTaylorIntegralOfFrobeniusFinite
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.Torification Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.GradedChartLocalization
universe u

theorem invariantPartIsLogChart_of_goodPointHasLogChartRing (k : Type u) [Field k] (hB : LocalizationAxioms k) (hGr : GradedChartLocalizes k) (hT : TorificationLatticeSplitting) (hGC : GoodPointHasLogChartRing k) :
    InvariantPartIsLogChart k := by
  intro K K' _ _ _ _ i μ E M c g hS R' hR' D
  obtain ⟨⟨a, r₀, f, ψ, Q'', hfg, hsat, hgen, hmem, ha2, ha1, hun⟩, -, -⟩ :=
    hT D.r D.c M D.Q D.a₀ D.wt D.q D.m₁ D.fg D.sat D.gen D.a0_mem D.unit hS.pos D.hq D.hm.1 D.hm.2.1 D.hm.2.2
  have hmem' : ∀ x : D.wt.ker, (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j := hmem
  obtain ⟨hE0, -, hspec, -⟩ := hGr K K' i μ E M c hS.tr hS.top hS.pos hS.chart hS.inv hS.unit
  have hR0 : R'.comap i ∈ Desingularization.LogRegularModels.spec (E.comap i) := hspec R' hR'
  have hL : IsLocalSubring (R'.comap i) := (hB.spec_iff.mp hR0).1
  have hER : E ≤ R' := (hB.spec_iff.mp hR').2.1
  obtain ⟨C, hC, hCR, hEC⟩ := exists_finite_le_adjoin_union_character D E hS.chart.1 hS.inv hER
  have haQ : (a : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c := (hmem' a).mpr ⟨ha1, fun j => by rw [ha2]; rfl⟩
  have hTR : i ⁻¹' C ∪ {character D a} ⊆ R'.comap i := by
    rintro r (hr | hr)
    · obtain ⟨r', hr', he⟩ := Subalgebra.mem_map.mp (hCR hr)
      rw [← inj i he]
      exact hr'
    · rw [Set.mem_singleton_iff.mp hr]
      exact character_mem_comap D ψ Q'' hmem' a haQ
  obtain ⟨s', hs'E, hs'U, hTs'⟩ := hB.spread hR0
    ((hC.preimage (inj i).injOn).union (Set.finite_singleton _)) hTR
  obtain ⟨hAch, hAspec⟩ := hB.away_chart hE0 hs'E hs'U.2.1
  have hR0A : R'.comap i ∈ Desingularization.LogRegularModels.spec (away (E.comap i) s') := by rw [hAspec]; exact ⟨hR0, hs'U⟩
  let π : Desingularization.LogRegularModels.IdealSheaf k K := fun R => Desingularization.LogRegularModels.spanIn R {character D a}
  have hGen : ∃ S : Set K, S.Finite ∧ IsGeneratedOn (away (E.comap i) s') π S :=
    ⟨{character D a}, Set.finite_singleton _,
      Set.singleton_subset_iff.mpr (hTs' (Or.inr rfl)), fun R _ => rfl⟩
  obtain ⟨s, hsA, hsU, a₀', hLC⟩ :=
    hGC K π _ _ hAch hR0A hGen (logCoordOfCharacter D ψ Q'' hmem' hB hL hfg hsat hgen a ha2 ha1 hun)
  have hA0ch := hLC.1
  have hPle := hLC.2.2.2.2.1.1
  have hLG := hLC.2.2.2.2.1.2
  have hA0spec := (hB.away_chart hAch hsA hsU.2.1).2
  have hR0A0 : R'.comap i ∈ Desingularization.LogRegularModels.spec (away (away (E.comap i) s') s) := by rw [hA0spec]; exact ⟨hR0A, hsU⟩
  have hA0R : away (away (E.comap i) s') s ≤ R'.comap i := (hB.spec_iff.mp hR0A0).2.1
  refine ⟨away (away (E.comap i) s') s, character D, map_character D, hA0ch, hR0A0, ⟨?_, ?_⟩, ?_⟩
  · rw [monoidSubalgebra_eq_monomialSubalgebra D ψ Q'' hmem']
    exact hPle
  · exact isGeneratedOverPthPowers_of_isGeneratedByPthPowersAndMonomials D ψ Q'' hmem' _ hLG
  · refine hB.mid hR' (le_trans hEC (Algebra.adjoin_le (Set.union_subset ?_ ?_))) (Algebra.adjoin_le (Set.union_subset ?_ ?_))
    · intro x hx
      obtain ⟨r, -, he⟩ := Subalgebra.mem_map.mp (hCR hx)
      have hr : r ∈ i ⁻¹' C := by rw [Set.mem_preimage, he]; exact hx
      refine Algebra.subset_adjoin (Or.inl ⟨r, ?_, he⟩)
      exact Algebra.subset_adjoin (Or.inl (hTs' (Or.inl hr)))
    · intro x hx
      exact Algebra.subset_adjoin (Or.inr hx)
    · rintro x ⟨r, hr, rfl⟩
      exact hA0R hr
    · rintro x ⟨y, hy, rfl⟩
      exact D.mem y hy

theorem invariantPartIsLogChart (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] : InvariantPartIsLogChart k :=
  invariantPartIsLogChart_of_goodPointHasLogChartRing k (localizationAxioms k) (gradedChartLocalizes_of_localizationAxioms k (localizationAxioms k)) torificationLatticeSplitting
    (goodPointHasLogChartRing_of_logCoordPBasisTaylorIntegral k p (logCoordPBasisTaylorIntegral_of_frobeniusFinite k p))

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
