import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace SeparatingBases

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isSeparable_of_isEtaleInclusion (hB : SpecLocalizationProperties vk) {A P : Subalgebra vk.integer K} (hA : IsAffineChart A) (h : P ≤ A)
    (hE : IsEtaleInclusion P A h) (L : IntermediateField k K) (hPL : (P : Set K) ⊆ L) :
    Algebra.IsSeparable L K := by
  obtain ⟨-, hfrac, -, -⟩ := hB.chart hA
  let : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : Algebra.Etale P A := hE
  have : IsScalarTower P A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyUnramified A K :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyUnramified P K := Algebra.FormallyUnramified.comp P A K
  let φ : P →+* L :=
    { toFun := fun x => ⟨x, hPL x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let : Algebra P L := φ.toAlgebra
  have : IsScalarTower P L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyUnramified L K := Algebra.FormallyUnramified.of_restrictScalars P L K
  have : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  have : Algebra.EssFiniteType P K := Algebra.EssFiniteType.comp P A K
  have : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp P L K
  exact Algebra.FormallyUnramified.isSeparable L K

theorem monoidTermAlgebra_subset_adjoin {r c d : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) :
    (monoidTermAlgebra (vk := vk) e Q y W : Set K) ⊆
      IntermediateField.adjoin k (Set.range (Sum.elim (fun i => (e i : K)) (Sum.elim y W))) := by
  set L := IntermediateField.adjoin k (Set.range (Sum.elim (fun i => (e i : K)) (Sum.elim y W)))
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨q, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · unfold monomialTerm
      refine L.mul_mem (L.algebraMap_mem q.1) ?_
      rw [Units.coe_prod]
      refine prod_mem fun i _ => ?_
      rw [Units.val_zpow_eq_zpow_val]
      exact zpow_mem (IntermediateField.subset_adjoin k _ (Set.mem_range_self (Sum.inl i))) _
    · exact IntermediateField.subset_adjoin k _ (Set.mem_range_self (Sum.inr (Sum.inl i)))
    · exact IntermediateField.subset_adjoin k _ (Set.mem_range_self (Sum.inr (Sum.inr i)))
  | algebraMap x =>
    exact L.algebraMap_mem (x : k)
  | add x y _ _ hx hy => exact L.add_mem hx hy
  | mul x y _ _ hx hy => exact L.mul_mem hx hy

theorem algebraicIndependent_of_isSeparable_of_trdeg_eq {ι : Type} [Fintype ι] (x : ι → K)
    (hs : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) K)
    (hd : Algebra.trdeg k K = (Fintype.card ι : Cardinal)) : AlgebraicIndependent k x := by
  open IntermediateField.algebraAdjoinAdjoin in
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range x)) (IntermediateField.adjoin k (Set.range x)) K
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (R := k) (A := K) (x := x) ?_).1
  rw [hd]
  simp

theorem radical_span_singleton (R : Subalgebra vk.integer K) (m : K) : radical R (span R {m}) = radical R {m} := by
  simp only [radical, span, Submodule.span_eq]

end SeparatingBases

theorem logCoordIsSeparatingTranscendenceBasis_of_perfect (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : LogChartNearGoodPoint vk) :
    LogCoordIsSeparatingTranscendenceBasis vk := by
  intro K _ _ π R hR C
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := C.bdry
  have hϖA : algebraMap k K ϖ ∈ A := A.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer)
  let π' : IdealSheaf vk K := fun R' => span R' {algebraMap k K ϖ}
  let C' : LogCoordinates R (π' R) := { C with bdry := ⟨ϖ, hϖ0, hϖ1, SeparatingBases.radical_span_singleton R _⟩ }
  obtain ⟨s, -, -, a₁, hL⟩ :=
    hG K π' A R hA hRA ⟨_, Set.finite_singleton _, ⟨Set.singleton_subset_iff.mpr hϖA, fun _ _ => rfl⟩⟩ C'
  obtain ⟨hA2, -, ⟨hPA, hE⟩, -⟩ := hL
  have hsep := SeparatingBases.isSeparable_of_isEtaleInclusion hB hA2 hPA hE _ (SeparatingBases.monoidTermAlgebra_subset_adjoin C.e C.monoid C.y C.W)
  refine ⟨SeparatingBases.algebraicIndependent_of_isSeparable_of_trdeg_eq _ hsep ?_, hsep⟩
  rw [C.dim, Fintype.card_sum, Fintype.card_sum]
  simp [add_assoc]
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
