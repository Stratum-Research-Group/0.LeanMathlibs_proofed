import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Mathlib
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayPullbackSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SncPrincipalDomination

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent IsLocalRing MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator

universe u

theorem exists_isUnitIn_pullback_eq_spanIn_away {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [IsNoetherianRing k]
    {j : ℕ} (F : EquivariantBoundaryVariety k K j)
    {chart R : Subalgebra k K} (_hA0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart chart) (hR : R ∈ spec chart) (hdom0 : ∃ R0 ∈ F.X, Dominates R R0) {m0 : K}
    (_hm0R : m0 ∈ R) (hm0 : pullback F.X F.π R = spanIn R {m0}) :
    ∃ h ∈ chart, IsUnitIn R h ∧ ∀ R' ∈ spec (away chart h), pullback F.X F.π R' = spanIn R' {m0} := by
  classical
  have hB : ChartAxioms k := chartAxioms_of_isNoetherianRing k
  have hG : GradingProperties k := gradingProperties_of_chartAxioms (k := k) hB
  have hV : VarietyProperties k := varietyProperties_of_gradingProperties k hB hG
  have hI : IdealSheafProperties k := idealSheafProperties_of_varietyProperties hB hG hV
  obtain ⟨R0, hR0X, hdom⟩ := hdom0
  have hRloc : IsLocalSubalgebra R := (hB.spec_iff.1 hR).1
  obtain ⟨Bc, hBc, hR0B, hBX⟩ := hV.pt F.var hR0X
  obtain ⟨S, hSfin, hSB, -, hSgen⟩ := F.idl Bc hBc hBX
  have hBR0 : Bc ≤ R0 := (hB.spec_iff.1 hR0B).2.1
  have hpullR : pullback F.X F.π R = spanIn R S := by
    rw [hI.pull_at F.var hR0X hRloc hdom, hSgen R0 hR0B, spanIn_spanIn_of_le hdom.1]
  rw [hpullR] at hm0
  have hc : ∀ s ∈ S, ∃ c ∈ R, s = c * m0 := fun s hs => by
    have : s ∈ spanIn R {m0} := hm0 ▸ (Submodule.subset_span hs : s ∈ Submodule.span R S)
    exact mem_spanIn_singleton.1 this
  choose! c hcR hcs using hc
  have hm0S : m0 ∈ Submodule.span R S := by
    have : m0 ∈ spanIn R {m0} := (Submodule.subset_span rfl : m0 ∈ Submodule.span R {m0})
    rw [← hm0] at this; exact this
  obtain ⟨n, dd, gg, hsum⟩ := Submodule.mem_span_set'.1 hm0S
  obtain ⟨G, hG⟩ := hBc.1
  let T : Set K := (G : Set K) ∪ (c '' S) ∪ Set.range (fun i => ((dd i : R) : K))
  have hTfin : T.Finite :=
    ((G.finite_toSet.union (hSfin.image c)).union (Set.finite_range _))
  have hTR : T ⊆ R := by
    rintro t ((ht | ⟨s, hs, rfl⟩) | ⟨i, rfl⟩)
    · exact hBR0.trans hdom.1 (hG ▸ Algebra.subset_adjoin ht)
    · exact hcR s hs
    · exact (dd i).2
  obtain ⟨h, hhA, hhU, hT⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_isUnitIn_subset_away hR hTfin hTR
  refine ⟨h, hhA, hhU, fun R' hR' => ?_⟩
  have hR'loc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR').1
  have hawR' : away chart h ≤ R' := (hB.spec_iff.1 hR').2.1
  have hTR' : T ⊆ R' := fun t ht => hawR' (hT ht)
  have hBcR' : Bc ≤ R' := by
    rw [← hG, Algebra.adjoin_le_iff]
    exact fun t ht => hTR' (Or.inl (Or.inl ht))
  obtain ⟨R1, ⟨hR1B, hdom1⟩, -⟩ := hB.centre hR'loc hBcR'
  have hR1B' : Bc ≤ R1 := (hB.spec_iff.1 hR1B).2.1
  rw [hI.pull_at F.var (hBX hR1B) hR'loc hdom1, hSgen R1 hR1B, spanIn_spanIn_of_le hdom1.1]
  apply Set.Subset.antisymm
  · intro y hy
    have hy' : y ∈ Submodule.span R' S := hy
    show y ∈ Submodule.span R' {m0}
    refine (Submodule.span_le.2 (fun s hs => ?_)) hy'
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨c s, hTR' (Or.inl (Or.inr ⟨s, hs, rfl⟩))⟩, (hcs s hs).symm⟩
  · intro y hy
    obtain ⟨e, he, rfl⟩ := mem_spanIn_singleton.1 hy
    show e * m0 ∈ Submodule.span R' S
    have : m0 ∈ Submodule.span R' S := by
      rw [← hsum]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      have : dd i • (gg i : K) = (⟨((dd i : R) : K), hTR' (Or.inr ⟨i, rfl⟩)⟩ : R') • (gg i : K) := rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (gg i).2)
    have hs : e * m0 = (⟨e, he⟩ : R') • m0 := rfl
    rw [hs]; exact Submodule.smul_mem _ _ this

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SncPrincipalDomination
