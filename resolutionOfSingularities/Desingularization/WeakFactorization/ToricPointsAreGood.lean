import Desingularization.WeakFactorization.ToricPointHypotheses
import Desingularization.WeakFactorization.GoodToricPoint.UnitsInAdjoin
import Desingularization.WeakFactorization.GoodToricPoint.ExtendedMonoidSplitting
import Desingularization.SemistableReduction.SeriesFamilies.AdjoinMapCharacters
import Desingularization.SemistableReduction.SeriesFamilies.UnramifiedOverMonoidAlgebra
import Desingularization.SemistableReduction.LogChartAlgebra.SaturatedMonoidAlgebraNormal
import Desingularization.SemistableReduction.LogChartAlgebra.EtaleOfFormallyUnramified
import Desingularization.SemistableReduction.LogChartAlgebra.LogCoordAtPoint
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMapExistsUnique
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BirationalAlgebra

universe u

theorem good_of_toricPoint : GoodOfToricPoint.{u} := by
  intro k K _ _ _ _ C R D T hC
  haveI : PerfectBaseField k := ⟨inferInstance⟩
  have hSP := subalgebraSpectrumProperties k
  have hGood : UnramifiedOverMonoidAlgebraGood k :=
    unramifiedOverMonoidAlgebraGood k (LogCharts.saturatedMonoidAlgebraIsNormal k)
      LogCharts.etaleOfFormallyUnramifiedOverNormalDomain
      (LogCharts.logChartPointHasLogCoord_of_dimensionFormula k hSP (LogCharts.dimensionFormula k)
        (LogCharts.logChartTaylorExistsUnique_of_subalgebraSpectrumProperties k hSP))
  obtain ⟨A0, d, W, hA0, hcen, hchar, hunr⟩ := hC
  obtain ⟨a₀, ha₀, hunit, hrad⟩ := T.boundary_radical
  
  obtain ⟨jj, hjjS, hjj_inj, hjj_surj⟩ : ∃ jj : Fin T.freeCoords.card → Fin C.dim,
      (∀ i, jj i ∈ T.freeCoords) ∧ Function.Injective jj ∧ ∀ j ∈ T.freeCoords, ∃ i, jj i = j :=
    ⟨fun i => (T.freeCoords.equivFin.symm i).1, fun i => (T.freeCoords.equivFin.symm i).2,
      fun i i' h => T.freeCoords.equivFin.symm.injective (Subtype.ext h),
      fun j hj => ⟨T.freeCoords.equivFin ⟨j, hj⟩, by simp⟩⟩
  obtain ⟨uu, huu_def⟩ : ∃ uu : Fin T.freeCoords.card → Fin C.dim → ℤ,
      ∀ i, uu i = T.freeGenerator (jj i) := ⟨_, fun _ => rfl⟩
  have huu : ∀ i i', uu i (jj i') = if i = i' then 1 else 0 := by
    intro i i'
    obtain ⟨_, h1, h0⟩ := T.freeGenerator_spec (jj i) (hjjS i)
    rw [huu_def]
    split_ifs with h
    · subst h; exact h1
    · exact h0 (jj i') (hjjS i') (fun h' => h (hjj_inj h'.symm))
  have hrange : Set.range uu = T.freeGenerator '' (T.freeCoords : Set (Fin C.dim)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨jj i, hjjS i, (huu_def i).symm⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, rfl⟩ := hjj_surj j hj
      exact ⟨i, huu_def i⟩
  have hE : GoodToricPoint.extendedMonoid T.faceMonoid uu =
      T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) := by
    rw [GoodToricPoint.extendedMonoid, hrange]
  have hsplit := GoodToricPoint.split_extendedMonoid T.faceMonoid huu T.faceMonoid_fg
    T.faceMonoid_saturated (fun q hq i => T.faceMonoid_apply_freeCoords q hq (jj i) (hjjS i)) ha₀ hunit
  
  have hker : AddSubgroup.closure (GoodToricPoint.extendedMonoid T.faceMonoid uu : Set (Fin C.dim → ℤ)) ≤
      C.weightHom.ker := by
    rw [AddSubgroup.closure_le]
    intro x hx
    have hx' : x ∈ (C.weightHom.ker).toAddSubmonoid := by
      revert hx x
      show GoodToricPoint.extendedMonoid T.faceMonoid uu ≤ (C.weightHom.ker).toAddSubmonoid
      rw [GoodToricPoint.extendedMonoid]
      refine sup_le (fun q hq => ?_) ((AddSubmonoid.closure_le).2 ?_)
      · exact T.weight_eq_zero_of_mem q hq
      · rintro _ ⟨i, rfl⟩
        rw [huu_def]
        exact (T.freeGenerator_spec (jj i) (hjjS i)).1
    exact hx'
  have hmono0 : C.monomial 0 = 1 := by
    simp [ToricChart.monomial]
  have hmonoAdd : ∀ x y, C.monomial (x + y) = C.monomial x * C.monomial y := by
    intro x y
    simp [ToricChart.monomial, ofAdd_add]
  have hchar' : IsCharacterSystem k
      (fun x : AddSubgroup.closure (GoodToricPoint.extendedMonoid T.faceMonoid uu : Set (Fin C.dim → ℤ)) =>
        C.monomial x) W :=
    TorificationBlowupPreservesGood.isCharacterSystem_of_injective (AlgHom.id k K)
      _ (fun m : C.weightHom.ker => C.monomial m) (AddSubgroup.inclusion hker)
      (AddSubgroup.inclusion_injective hker) (fun _ => rfl) W hchar
  have hχ : ∀ x ∈ {m : C.weightHom.ker | (m : Fin C.dim → ℤ) ∈ C.exponentCone},
      ∃ y ∈ {x : AddSubgroup.closure (GoodToricPoint.extendedMonoid T.faceMonoid uu : Set (Fin C.dim → ℤ)) |
        (x : Fin C.dim → ℤ) ∈ GoodToricPoint.extendedMonoid T.faceMonoid uu},
        (AlgHom.id k K) (C.monomial x) = C.monomial y := by
    intro x hx
    have hz : (x : Fin C.dim → ℤ) ∈ C.zeroWeightCone := by
      rw [ToricChart.zeroWeightCone]
      exact ⟨hx, by rw [ToricChart.weight]; exact x.2⟩
    have hxE : (x : Fin C.dim → ℤ) ∈ GoodToricPoint.extendedMonoid T.faceMonoid uu := by
      rw [hE]; exact T.zeroWeightCone_subset hz
    exact ⟨⟨x, AddSubgroup.subset_closure hxE⟩, hxE, rfl⟩
  have hunr' := TorificationBlowupPreservesGood.isFormallyUnramifiedInclusion_adjoinMapCharacters
    (AlgHom.id k K) (fun m : C.weightHom.ker => C.monomial m) {m | (m : Fin C.dim → ℤ) ∈ C.exponentCone}
    (fun x : AddSubgroup.closure (GoodToricPoint.extendedMonoid T.faceMonoid uu : Set (Fin C.dim → ℤ)) =>
        C.monomial x)
    {x | (x : Fin C.dim → ℤ) ∈ GoodToricPoint.extendedMonoid T.faceMonoid uu} W A0 hunr hχ
  have hFG := TorificationBlowupPreservesGood.adjoinMapCharacters_fg (AlgHom.id k K)
    (χ := fun x : AddSubgroup.closure (GoodToricPoint.extendedMonoid T.faceMonoid uu : Set (Fin C.dim → ℤ)) =>
        C.monomial x)
    (by simpa using hmono0) (fun x y => by simpa using hmonoAdd x y) hA0.1 hsplit
  have hSpan : SpansFractionField (TorificationBlowupPreservesGood.adjoinMapCharacters (AlgHom.id k K) A0
      (fun x : AddSubgroup.closure (GoodToricPoint.extendedMonoid T.faceMonoid uu : Set (Fin C.dim → ℤ)) =>
        C.monomial x)
      {x | (x : Fin C.dim → ℤ) ∈ GoodToricPoint.extendedMonoid T.faceMonoid uu}) := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA0.2.1 x
    exact ⟨a, TorificationBlowupPreservesGood.map_mem_adjoinMapCharacters (AlgHom.id k K) _ _ ha, b,
      TorificationBlowupPreservesGood.map_mem_adjoinMapCharacters (AlgHom.id k K) _ _ hb, hb0, rfl⟩
  have hRA : R ∈ LogRegularModels.spec (TorificationBlowupPreservesGood.adjoinMapCharacters (AlgHom.id k K) A0
      (fun x : AddSubgroup.closure (GoodToricPoint.extendedMonoid T.faceMonoid uu : Set (Fin C.dim → ℤ)) =>
        C.monomial x)
      {x | (x : Fin C.dim → ℤ) ∈ GoodToricPoint.extendedMonoid T.faceMonoid uu}) := by
    have hR0 := T.mem_spec
    rw [ToricChart.adjoinMonomials] at hR0
    have hR1 := GoodToricPoint.mem_spec_adjoin_of_localization hSP hcen _ hR0
    convert hR1 using 3
    rw [TorificationBlowupPreservesGood.adjoinMapCharacters]
    congr 2
    · ext z; simp
    · ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, by rw [← hE]; exact hx, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        rw [← hE] at hm
        exact ⟨⟨m, AddSubgroup.subset_closure hm⟩, hm, rfl⟩
  exact (hGood _ _ _ W _ hchar' hsplit hFG hSpan hunr').2 R hRA D hrad

end Desingularization.WeakFactorization
