import Desingularization.WeakFactorization.FreeFactorSplitting.SplittingWithFreeFactor
import Desingularization.WeakFactorization.FreeFactorSplitting.SurjectionOfSnc
import Desingularization.WeakFactorization.FreeFactorSplitting.SplittingOfSurjection
import Desingularization.WeakFactorization.ToricPointHypotheses
import Desingularization.WeakFactorization.GoodToricPoint.UnitsInAdjoin
import Desingularization.SemistableReduction.SeriesFamilies.AdjoinMapCharacters
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.FreeFactorSplitting

universe u

theorem toricPoint_monoid_splits : ToricPointMonoidSplits.{u} := by
  intro k K _ _ _ _ C R D T hsm hsnc
  have : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  obtain ⟨A0, d, W, hA0, hcen, hCS, hFU⟩ := hsm
  obtain ⟨a₀, ha₀, hunit, hrad⟩ := T.boundary_radical
  set Q0 := T.faceMonoid with hQ0
  set f := T.freeCoords.card
  let jj : Fin f → Fin C.dim := fun i => (T.freeCoords.equivFin.symm i : Fin C.dim)
  have hjj_mem : ∀ i, jj i ∈ T.freeCoords := fun i => (T.freeCoords.equivFin.symm i).2
  have hjj_inj : Function.Injective jj := by
    intro i i' h
    exact T.freeCoords.equivFin.symm.injective (Subtype.ext h)
  let uu : Fin f → (Fin C.dim → ℤ) := fun i => T.freeGenerator (jj i)
  have hu : ∀ i i', uu i (jj i') = if i = i' then 1 else 0 := by
    intro i i'
    obtain ⟨_, h1, h0⟩ := T.freeGenerator_spec (jj i) (hjj_mem i)
    by_cases h : i = i'
    · subst h; simp [uu, h1]
    · rw [if_neg h]
      exact h0 (jj i') (hjj_mem i') (fun h' => h (hjj_inj h').symm)
  have hrange : Set.range uu = T.freeGenerator '' (T.freeCoords : Set (Fin C.dim)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨jj i, hjj_mem i, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨T.freeCoords.equivFin ⟨j, hj⟩, ?_⟩
      simp [uu, jj]
  have hext : GoodToricPoint.extendedMonoid Q0 uu =
      T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) := by
    simp only [GoodToricPoint.extendedMonoid, hrange, hQ0]
  have hfree : ∀ q ∈ Q0, ∀ i, q (jj i) = 0 := fun q hq i =>
    T.faceMonoid_apply_freeCoords q hq (jj i) (hjj_mem i)
  obtain ⟨r, ψ, ι, φ0, hfg'', hsat'', hgen'', hmem, ha2, ha1, hunit'', hψι, hιφ⟩ :=
    split_extendedMonoid_with_free_factor (jj := jj) (uu := uu) Q0 hu T.faceMonoid_fg
      T.faceMonoid_saturated hfree ha₀ hunit
  
  let E := GoodToricPoint.extendedMonoid Q0 uu
  let Λ := AddSubgroup.closure (E : Set (Fin C.dim → ℤ))
  let χ : Λ → K := fun m => C.monomial (m : Fin C.dim → ℤ)
  let Q' : Set Λ := {x | (x : Fin C.dim → ℤ) ∈ E}
  have hEker : E ≤ (C.weightHom.ker).toAddSubmonoid := by
    refine sup_le ?_ ?_
    · intro q hq
      exact T.weight_eq_zero_of_mem q hq
    · rw [AddSubmonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      exact (T.freeGenerator_spec (jj i) (hjj_mem i)).1
  have hle : Λ ≤ C.weightHom.ker := by
    rw [AddSubgroup.closure_le]
    exact hEker
  have hChar : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k χ W :=
    Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.isCharacterSystem_of_injective
      (AlgHom.id k K) χ (fun m : C.weightHom.ker => C.monomial (m : Fin C.dim → ℤ))
      (AddSubgroup.inclusion hle) (AddSubgroup.inclusion_injective hle) (fun _ => rfl) W hCS
  let A := Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters
    (AlgHom.id k K) A0 χ Q'
  have hU : Desingularization.SemistableReduction.BallFamilies.IsFormallyUnramifiedInclusion
      (Desingularization.SemistableReduction.BallFamilies.monoidSubalgebra k χ Q' W) A := by
    refine Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.isFormallyUnramifiedInclusion_adjoinMapCharacters
      (AlgHom.id k K) _ _ χ Q' W A0 hFU ?_
    intro x hx
    have hxE : (x : Fin C.dim → ℤ) ∈ GoodToricPoint.extendedMonoid Q0 uu := by
      rw [hext]
      exact T.zeroWeightCone_subset ⟨hx, x.2⟩
    exact ⟨⟨x, AddSubgroup.subset_closure hxE⟩, hxE, rfl⟩
  have hsplit : Desingularization.SemistableReduction.BallFamilies.IsSplitWithOrderUnit Q'
      (⟨a₀, AddSubgroup.subset_closure (AddSubmonoid.mem_sup_left ha₀)⟩ : Λ) :=
    ⟨r, f, ψ, Q0.comap ι, hfg'', hsat'', hgen'', hmem, ha2, ha1, hunit''⟩
  have hχ0 : χ 0 = 1 := by
    simp [χ, ToricChart.monomial]
  have hχadd : ∀ x y : Λ, χ (x + y) = χ x * χ y := by
    intro x y
    simp [χ, ToricChart.monomial, ofAdd_add]
  have hAfg : A.FG :=
    Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters_fg
      (AlgHom.id k K) hχ0 hχadd hA0.1 hsplit
  have hA0A : ∀ a ∈ A0, a ∈ A := fun a ha =>
    Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.map_mem_adjoinMapCharacters
      (AlgHom.id k K) χ Q' ha
  have hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA0.2.1 x
    exact ⟨a, hA0A a ha, b, hA0A b hb, hb0, rfl⟩
  have hAeq : A = Algebra.adjoin k ((A0 : Set K) ∪ C.monomial '' (E : Set (Fin C.dim → ℤ))) := by
    show Algebra.adjoin k (⇑(AlgHom.id k K) '' (A0 : Set K) ∪ χ '' Q') = _
    congr 2
    · ext x; simp
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, AddSubgroup.subset_closure hy⟩, hy, rfl⟩
  have hRA : R ∈ _root_.Desingularization.LogRegularModels.spec A := by
    rw [hAeq]
    refine GoodToricPoint.mem_spec_adjoin_of_localization
      (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) hcen _ ?_
    have := T.mem_spec
    rw [← hext] at this
    exact this
  have hπ : _root_.Desingularization.LogRegularModels.radical R (D R) =
      _root_.Desingularization.LogRegularModels.radical R
        {χ (⟨a₀, AddSubgroup.subset_closure (AddSubmonoid.mem_sup_left ha₀)⟩ : Λ)} := hrad
  have hface : ∀ a ∈ Q0.comap ι, _root_.Desingularization.LogRegularModels.IsUnitIn R (χ (ψ.symm (a, 0))) →
      -a ∈ Q0.comap ι := by
    intro a ha hunitR
    have h1 : ((ψ.symm (a, 0) : Λ) : Fin C.dim → ℤ) = ι a := hψι a
    have h2 : _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial (ι a)) := by
      simpa [χ, h1] using hunitR
    have h3 := T.neg_mem_of_isUnitIn (ι a) ha h2
    show ι (-a) ∈ Q0
    rw [map_neg]
    exact h3
  obtain ⟨c, g, hgsurj, hg⟩ := exists_surjection_of_snc χ Q' W A hChar ψ (Q0.comap ι) hfg'' hsat'' hgen''
    hmem _ ha2 ha1 hunit'' hAfg hfrac hU R hRA D hπ hsnc hface
  obtain ⟨b, Esp, hEsp⟩ := exists_splitting_of_surjective g hgsurj
  refine ⟨c, b, φ0.trans Esp, ?_⟩
  intro q
  rw [AddEquiv.trans_apply, hEsp, ← hg]
  show (q : Fin C.dim → ℤ) ∈ Q0 ↔ ι (φ0 q) ∈ Q0
  rw [hιφ]

end Desingularization.WeakFactorization
