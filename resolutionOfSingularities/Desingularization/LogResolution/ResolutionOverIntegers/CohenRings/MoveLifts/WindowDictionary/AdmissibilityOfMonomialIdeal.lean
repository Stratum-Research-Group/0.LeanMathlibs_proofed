import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.MonomialIdealBoundary
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace BoundaryMonomialIdeal

theorem exists_prod_pow_mem_piece {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j r : ℕ} (G : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K j)
    (f : Fin r → K) (b : Fin r → ℕ) (hf : ∀ i, ∃ l, f i ∈ G.pc l) : ∃ l, ∏ i, f i ^ b i ∈ G.pc l := by
  classical
  have hpow : ∀ (x : K) (n : ℕ), (∃ l, x ∈ G.pc l) → ∃ l, x ^ n ∈ G.pc l := by
    intro x n ⟨l, hl⟩
    induction n with
    | zero => exact ⟨0, by rw [pow_zero]; exact G.one⟩
    | succ n ih =>
      obtain ⟨l', hl'⟩ := ih
      exact ⟨l' + l, by rw [pow_succ]; exact G.mul _ _ _ _ hl' hl⟩
  have key : ∀ s : Finset (Fin r), ∃ l, ∏ i ∈ s, f i ^ b i ∈ G.pc l := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by rw [Finset.prod_empty]; exact G.one⟩
    | insert a s ha ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨l', hl'⟩ := hpow (f a) (b a) (hf a)
      exact ⟨l' + l, by rw [Finset.prod_insert ha]; exact G.mul _ _ _ _ hl' hl⟩
  exact key Finset.univ

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
variable {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem tiltCoord_ne_zero (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (i : Fin yy.tiltData.r) : yy.tiltData.tiltCoord i ≠ 0 := by
  classical
  set Fb := yy.tiltData.T.Fb
  obtain ⟨⟨s, -, ⟨A, hAs⟩, hch, hX⟩, -⟩ := Fb.var
  have hAX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ Fb.X := by
    rw [hX]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) hAs
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := Fb.idl A (hch A hAs) hAX
  have hR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A ⊥ ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A := ⟨⊥, Ideal.isPrime_bot, rfl⟩
  have hfπ : f ∈ Fb.π (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A ⊥) := by rw [hS _ hR]; exact Submodule.subset_span hfS
  have hfp : f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Fb.X Fb.π (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A ⊥) :=
    Submodule.subset_span ⟨_, hAX hR, ⟨le_rfl, subset_rfl⟩, hfπ⟩
  rw [yy.tiltData.clauses.2.2.2.2.2.2.2.1 _ (hAX hR)] at hfp
  intro h0
  have hprod : ∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; exact zero_pow (by have := yy.tiltData.clauses.2.2.2.2.2.1 i; omega))
  rw [hprod] at hfp
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hfp
  exact hf0 (by rw [← hr, smul_zero])

theorem monomialGenerator_ne_zero (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (b : Fin yy.tiltData.r → ℕ) : monomialGenerator yy b ≠ 0 :=
  (map_ne_zero yy.ib).2 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (tiltCoord_ne_zero yy i))

theorem monomialGenerator_mem_of_spec_subset (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (b : Fin yy.tiltData.r → ℕ) {A : Subalgebra kb yy.A.K}
    (hAX : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A ⊆ yy.A.F.X) : monomialGenerator yy b ∈ A :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_iff_forall_mem_spec.2 fun _ hR => monomialGenerator_mem yy b (hAX hR)

theorem exists_monomialGenerator_mem_component (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (b : Fin yy.tiltData.r → ℕ) :
    ∃ l, monomialGenerator yy b ∈ yy.A.F.G.pc l := by
  obtain ⟨l, hl⟩ := exists_prod_pow_mem_piece yy.tiltData.T.Fb.G yy.tiltData.tiltCoord b
    (fun i => ⟨_, (yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.2.1 i).2⟩)
  exact ⟨_, yy.prod.G_eq l _ hl⟩

end

end BoundaryMonomialIdeal

theorem monomialIdealIsAdmissiblePrincipal : MonomialIdealIsAdmissiblePrincipal.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om _ yy b
  refine ⟨⟨?_, ?_, BoundaryMonomialIdeal.isCosupportedIn_monomialIdeal yy b⟩, fun R hR => ⟨?_, BoundaryMonomialIdeal.isPrincipalAt_pullback_monomialIdeal yy b hR⟩⟩
  · intro A _ hAX
    exact ⟨{BoundaryMonomialIdeal.monomialGenerator yy b}, Set.finite_singleton _, Set.singleton_subset_iff.2 (BoundaryMonomialIdeal.monomialGenerator_mem_of_spec_subset yy b hAX),
      ⟨_, rfl, BoundaryMonomialIdeal.monomialGenerator_ne_zero yy b⟩, fun _ _ => rfl⟩
  · intro A _ _ hAX
    obtain ⟨l, hl⟩ := BoundaryMonomialIdeal.exists_monomialGenerator_mem_component yy b
    exact ⟨{BoundaryMonomialIdeal.monomialGenerator yy b}, Set.singleton_subset_iff.2 (BoundaryMonomialIdeal.monomialGenerator_mem_of_spec_subset yy b hAX),
      fun f hf => ⟨l, (Set.mem_singleton_iff.1 hf) ▸ hl⟩, fun _ _ => rfl⟩
  · refine Set.Subset.antisymm ?_ ?_
    · refine Submodule.span_le.2 ?_
      rintro x rfl
      exact Submodule.subset_span ⟨Submodule.subset_span rfl, BoundaryMonomialIdeal.monomialGenerator_mem yy b hR, BoundaryMonomialIdeal.monomialGenerator_ne_zero yy b,
        BoundaryMonomialIdeal.boundaryIdeal_subset_radicalIn_monomialGenerator yy b hR⟩
    · exact Submodule.span_le.2 fun x hx => hx.1

theorem tiltMonomialIdealLiftsPrincipal_of_monomialNormEqLiftValue (hV : MonomialNormEqLiftValue.{u}) : TiltMonomialIdealLiftsPrincipalOfRefinedTilt.{u} :=
  tiltMonomialIdealLiftsPrincipal_of_admissible_of_normEq monomialIdealIsAdmissiblePrincipal hV

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
