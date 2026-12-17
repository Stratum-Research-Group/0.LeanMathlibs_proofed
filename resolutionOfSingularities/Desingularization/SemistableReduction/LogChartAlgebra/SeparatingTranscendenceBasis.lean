import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace SeparatingBases

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isSeparable_of_isEtaleInclusion (hB : SubalgebraSpectrumProperties k) {A P : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (h : P ≤ A)
    (hE : IsEtaleInclusion P A h) (L : IntermediateField k K) (hPL : P ≤ L.toSubalgebra) :
    Algebra.IsSeparable L K := by
  obtain ⟨-, hfrac, -, hft⟩ := hB.chart hA
  let : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : Algebra.Etale P A := hE
  have : IsScalarTower P A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyUnramified A K :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyUnramified P K := Algebra.FormallyUnramified.comp P A K
  let : Algebra P L := (Subalgebra.inclusion hPL).toRingHom.toAlgebra
  have : IsScalarTower P L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyUnramified L K := Algebra.FormallyUnramified.of_restrictScalars P L K
  have : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  have : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp k L K
  exact Algebra.FormallyUnramified.isSeparable L K

theorem monomialSubalgebra_le_adjoin {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    monomialSubalgebra (k := k) e Q y W ≤
      (IntermediateField.adjoin k (Set.range (Sum.elim (fun i => (e i : K)) (Sum.elim y W)))).toSubalgebra := by
  refine Algebra.adjoin_le ?_
  rintro f ((⟨a, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubalgebra]
    unfold laurentMonomial
    rw [Units.coe_prod]
    refine prod_mem fun i _ => ?_
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem (IntermediateField.subset_adjoin k _ (Set.mem_range_self (Sum.inl i))) _
  · exact IntermediateField.subset_adjoin k _ (Set.mem_range_self (Sum.inr (Sum.inl i)))
  · exact IntermediateField.subset_adjoin k _ (Set.mem_range_self (Sum.inr (Sum.inr i)))

theorem algebraicIndependent_of_isSeparable_of_trdeg_eq {ι : Type} [Fintype ι] (x : ι → K)
    (hs : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) K)
    (hd : Algebra.trdeg k K = (Fintype.card ι : Cardinal)) : AlgebraicIndependent k x := by
  open IntermediateField.algebraAdjoinAdjoin in
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range x)) (IntermediateField.adjoin k (Set.range x)) K
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (R := k) (A := K) (x := x) ?_).1
  rw [hd]
  simp

theorem prod_zpow_mem_of_mem_monoid {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ R := by
  by_cases h0 : a = 0
  · subst h0
    simp
  · have h : ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
    exact h.1

theorem rad_spanIn_singleton (R : Subalgebra k K) (m : K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R {m}) = Desingularization.LogRegularModels.radical R {m} := by
  simp only [Desingularization.LogRegularModels.radical, Desingularization.LogRegularModels.spanIn, Submodule.span_eq]

end SeparatingBases

theorem logCoordSeparatingTranscendenceBasis_of_logChart (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : ExistsLogChartNearPoint k) :
    LogCoordSeparatingTranscendenceBasis k := by
  intro K _ _ π R hR C
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨a₀, ha₀, hord, -⟩ := C.bdry
  have hmR := SeparatingBases.prod_zpow_mem_of_mem_monoid C ha₀
  obtain ⟨f, hfA, hfR, hmf⟩ := hB.spread hRA (Set.finite_singleton _) (Set.singleton_subset_iff.mpr hmR)
  obtain ⟨hA1, hspec⟩ := hB.away_chart hA hfA hfR.2.1
  have hRA1 : R ∈ Desingularization.LogRegularModels.spec (away A f) := by
    rw [hspec]
    exact ⟨hRA, hfR⟩
  let π' : Desingularization.LogRegularModels.IdealSheaf k K := fun R' => Desingularization.LogRegularModels.spanIn R' {((∏ i, C.e i ^ a₀ i : Kˣ) : K)}
  let C' : Desingularization.LogRegularModels.LogCoordinates R (π' R) := { C with bdry := ⟨a₀, ha₀, hord, SeparatingBases.rad_spanIn_singleton R _⟩ }
  obtain ⟨s, -, -, a₁, hL⟩ :=
    hG K π' (away A f) R hA1 hRA1 ⟨_, Set.finite_singleton _, hmf, fun _ _ => rfl⟩ C'
  obtain ⟨hA2, -, -, -, ⟨hPA, hE⟩, -⟩ := hL
  have hsep := SeparatingBases.isSeparable_of_isEtaleInclusion hB hA2 hPA hE _ (SeparatingBases.monomialSubalgebra_le_adjoin C.e C.Q C.y C.W)
  refine ⟨SeparatingBases.algebraicIndependent_of_isSeparable_of_trdeg_eq _ hsep ?_, hsep⟩
  rw [C.dim, Fintype.card_sum, Fintype.card_sum]
  simp [add_assoc]
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
