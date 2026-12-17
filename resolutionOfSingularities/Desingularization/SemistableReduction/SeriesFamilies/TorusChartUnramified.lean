import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.LogCoordinates
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace QuotientUnramifiedOverMonomials
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isFormallyUnramifiedInclusion_of_isEtaleInclusion {P A : Subalgebra k K} (h : P ≤ A) (het : LogCharts.IsEtaleInclusion P A h) : IsFormallyUnramifiedInclusion P A := by
  refine ⟨h, ?_⟩
  let _ := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : Algebra.Etale P A := het
  show Algebra.FormallyUnramified P A
  infer_instance

theorem exists_finite_le_adjoin_union_character {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}
    (D : HomogeneousLogCoordinates i μ M g R') (E : Subalgebra k K') (hE : E.FG) (hinv : IsMuInvariant i μ E) (hER : E ≤ R') :
    ∃ C : Set K', C.Finite ∧ C ⊆ (R'.comap i).map i ∧
      E ≤ Algebra.adjoin k (C ∪ D.χ '' augmentedMonoid D.Q D.c) := by
  obtain ⟨t, ht⟩ := hE
  have hG : ∀ x ∈ {x | x ∈ E ∧ IsMuHomogeneous i μ x}, ∃ C : Set K', C.Finite ∧ C ⊆ (R'.comap i).map i ∧
      x ∈ Algebra.adjoin k (C ∪ D.χ '' augmentedMonoid D.Q D.c) := by
    rintro x ⟨hxE, l, hl⟩
    have h1 := D.span l x (hER hxE) hl
    have hsub : {h | ∃ x ∈ augmentedMonoid D.Q D.c, D.wt x = l ∧ h = D.χ x} ⊆ D.χ '' augmentedMonoid D.Q D.c := by
      rintro h ⟨x, hx, -, rfl⟩
      exact ⟨x, hx, rfl⟩
    exact exists_finite_mem_adjoin_union_of_mem_idealSpan _ _ (Submodule.span_mono hsub h1)
  obtain ⟨C, hC, hCR, hCt⟩ := exists_finite_forall_mem_adjoin_union ((R'.comap i).map i) (D.χ '' augmentedMonoid D.Q D.c) t
    (fun x hx => exists_finite_mem_adjoin_union_of_mem_span _ _ _ hG (hinv x (ht ▸ Algebra.subset_adjoin hx)))
  refine ⟨C, hC, hCR, ?_⟩
  rw [← ht]
  exact Algebra.adjoin_le fun x hx => hCt x hx
end QuotientUnramifiedOverMonomials

open Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials in
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] in
theorem quotientUnramifiedOverMonomials_of_existsLogChartNearPoint (hB : SubalgebraSpectrumProperties k) (hGr : MuInvariantChartDescends k) (hT : TorificationLatticeSplits) (hGC : LogCharts.ExistsLogChartNearPoint k) : QuotientUnramifiedOverMonomials k := by
  intro K K' _ _ _ _ i μ E M c g hS R' hR' D
  obtain ⟨⟨a, r₀, f, ψ, Q'', hfg, hsat, hgen, hmem, ha2, ha1, hun⟩, -, -⟩ :=
    hT D.r D.c M D.Q D.a₀ D.wt D.q D.m₁ D.fg D.sat D.gen D.a0_mem D.unit hS.pos D.hq D.hm.1 D.hm.2.1 D.hm.2.2
  have hmem' : ∀ x : D.wt.ker, (x : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j := hmem
  obtain ⟨hE0, -, hspec, -⟩ := hGr K K' i μ E M c hS.tr hS.top hS.pos hS.chart hS.inv hS.unit
  have hR0 : R'.comap i ∈ Desingularization.LogRegularModels.spec (E.comap i) := hspec R' hR'
  have hL : IsLocalSubalgebra (R'.comap i) := (hB.spec_iff.mp hR0).1
  have hER : E ≤ R' := (hB.spec_iff.mp hR').2.1
  obtain ⟨C, hC, hCR, hEC⟩ := Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.exists_finite_le_adjoin_union_character D E hS.chart.1 hS.inv hER
  have haQ : (a : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c := (hmem' a).mpr ⟨ha1, fun j => by rw [ha2]; rfl⟩
  have hTR : i ⁻¹' C ∪ {Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.weightZeroCharacter D a} ⊆ R'.comap i := by
    rintro r (hr | hr)
    · obtain ⟨r', hr', he⟩ := Subalgebra.mem_map.mp (hCR hr)
      rw [← _root_.Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.inj i he]
      exact hr'
    · rw [Set.mem_singleton_iff.mp hr]
      exact Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.weightZeroCharacter_mem_comap D ψ Q'' hmem' a haQ
  obtain ⟨s', hs'E, hs'U, hTs'⟩ := hB.spread hR0
    ((hC.preimage (_root_.Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.inj i).injOn).union (Set.finite_singleton _)) hTR
  obtain ⟨hAch, hAspec⟩ := hB.away_chart hE0 hs'E hs'U.2.1
  have hR0A : R'.comap i ∈ Desingularization.LogRegularModels.spec (away (E.comap i) s') := by rw [hAspec]; exact ⟨hR0, hs'U⟩
  let π : Desingularization.LogRegularModels.IdealSheaf k K := fun R => Desingularization.LogRegularModels.spanIn R {Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.weightZeroCharacter D a}
  have hGen : ∃ S : Set K, S.Finite ∧ IsGeneratedOn (away (E.comap i) s') π S :=
    ⟨{Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.weightZeroCharacter D a}, Set.finite_singleton _,
      Set.singleton_subset_iff.mpr (hTs' (Or.inr rfl)), fun R _ => rfl⟩
  obtain ⟨s, hsA, hsU, a₀', hLC⟩ := hGC K π _ _ hAch hR0A hGen (Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.logCoordinates D ψ Q'' hmem' hB hL hfg hsat hgen a ha2 ha1 hun)
  obtain ⟨hA0ch, -, -, -, ⟨hPle, hEt⟩, -⟩ := hLC
  have hA0spec := (hB.away_chart hAch hsA hsU.2.1).2
  have hR0A0 : R'.comap i ∈ Desingularization.LogRegularModels.spec (away (away (E.comap i) s') s) := by rw [hA0spec]; exact ⟨hR0A, hsU⟩
  have hA0R : away (away (E.comap i) s') s ≤ R'.comap i := (hB.spec_iff.mp hR0A0).2.1
  refine ⟨away (away (E.comap i) s') s, Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.weightZeroCharacter D, Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.apply_weightZeroCharacter D, hA0ch, hR0A0, ?_, ?_⟩
  · rw [Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.monoidSubalgebra_eq_monomialSubalgebra D ψ Q'' hmem']
    exact Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.isFormallyUnramifiedInclusion_of_isEtaleInclusion (P := LogCharts.monomialSubalgebra (Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.unitCoord D ψ) Q'' (Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.regularCoord D ψ) D.W) hPle hEt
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
end Desingularization.SemistableReduction.BallFamilies
