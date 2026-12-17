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
namespace Desingularization.WeakFactorization.FreeFactorSplitting
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization

universe u

theorem chart_of_weight_kernel_face {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (C : ToricChart k K)
    {A₀ : Subalgebra k K} {d : ℕ} {W : Fin d → K} (hA₀ : Desingularization.LogRegularModels.IsAffineChart A₀)
    (hchar : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k (fun m : C.weightHom.ker => C.monomial m) W)
    (hunr : Desingularization.SemistableReduction.BallFamilies.IsFormallyUnramifiedInclusion (Desingularization.SemistableReduction.BallFamilies.monoidSubalgebra k (fun m : C.weightHom.ker => C.monomial m) {m | (m : Fin C.dim → ℤ) ∈ C.exponentCone} W) A₀)
    (Q0 : AddSubmonoid (Fin C.dim → ℤ)) (Fs : Finset (Fin C.dim)) (u : Fin C.dim → (Fin C.dim → ℤ))
    (huw : ∀ j ∈ Fs, C.weight (u j) = 0 ∧ u j j = 1 ∧ ∀ j' ∈ Fs, j' ≠ j → u j j' = 0)
    (hfg : Q0.FG) (hsat : ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ Q0 → a ∈ Q0) (hinM : ∀ q ∈ Q0, C.weight q = 0)
    (hfree0 : ∀ q ∈ Q0, ∀ j ∈ Fs, q j = 0)
    (hP0 : C.zeroWeightCone ⊆ ((Q0 ⊔ AddSubmonoid.closure (u '' (Fs : Set (Fin C.dim)))) : AddSubmonoid (Fin C.dim → ℤ)))
    {a₀ : Fin C.dim → ℤ} (ha₀ : a₀ ∈ Q0) (hunit : ∀ a ∈ Q0, ∃ N : ℕ, N • a₀ - a ∈ Q0) :
    Desingularization.LogRegularModels.IsAffineChart (Algebra.adjoin k ((A₀ : Set K) ∪ C.monomial '' ((Q0 ⊔ AddSubmonoid.closure (u '' (Fs : Set (Fin C.dim))) :
      AddSubmonoid (Fin C.dim → ℤ)) : Set (Fin C.dim → ℤ)))) := by
  classical
  have : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  let jj : Fin Fs.card → Fin C.dim := fun i => (Fs.equivFin.symm i : Fin C.dim)
  let uu : Fin Fs.card → (Fin C.dim → ℤ) := fun i => u (jj i)
  have hjjmem : ∀ i, jj i ∈ Fs := fun i => (Fs.equivFin.symm i).2
  have hjjinj : Function.Injective jj := fun i i' h => Fs.equivFin.symm.injective (Subtype.ext h)
  have hu : ∀ i i', uu i (jj i') = if i = i' then 1 else 0 := by
    intro i i'
    by_cases h : i = i'
    · subst h
      rw [if_pos rfl]
      exact (huw _ (hjjmem i)).2.1
    · rw [if_neg h]
      exact (huw _ (hjjmem i)).2.2 _ (hjjmem i') (fun e => h (hjjinj e).symm)
  have hfree : ∀ q ∈ Q0, ∀ i, q (jj i) = 0 := fun q hq i => hfree0 q hq _ (hjjmem i)
  have hrange : Set.range uu = u '' (Fs : Set (Fin C.dim)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨jj i, hjjmem i, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨Fs.equivFin ⟨j, hj⟩, ?_⟩
      simp only [uu, jj, Equiv.symm_apply_apply]
  have hP : Desingularization.WeakFactorization.GoodToricPoint.extendedMonoid Q0 uu =
      (Q0 ⊔ AddSubmonoid.closure (u '' (Fs : Set (Fin C.dim)))) := by
    rw [Desingularization.WeakFactorization.GoodToricPoint.extendedMonoid, hrange]
  rw [← hP] at hP0 ⊢
  set E := Desingularization.WeakFactorization.GoodToricPoint.extendedMonoid Q0 uu with hE
  have hEker : E ≤ C.weightHom.ker.toAddSubmonoid := by
    rw [hE, Desingularization.WeakFactorization.GoodToricPoint.extendedMonoid]
    refine sup_le (fun q hq => hinM q hq) ?_
    rw [AddSubmonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact (huw _ (hjjmem i)).1
  have hker : ∀ x : AddSubgroup.closure (E : Set (Fin C.dim → ℤ)), (x : Fin C.dim → ℤ) ∈ C.weightHom.ker := by
    intro x
    exact (AddSubgroup.closure_le _).2 (fun y hy => hEker hy) x.2
  let χ : AddSubgroup.closure (E : Set (Fin C.dim → ℤ)) → K := fun x => C.monomial (x : Fin C.dim → ℤ)
  let Q' : Set (AddSubgroup.closure (E : Set (Fin C.dim → ℤ))) := {x | (x : Fin C.dim → ℤ) ∈ E}
  have hsplit : Desingularization.SemistableReduction.BallFamilies.IsSplitWithOrderUnit Q'
      (⟨a₀, AddSubgroup.subset_closure (AddSubmonoid.mem_sup_left ha₀)⟩ : AddSubgroup.closure (E : Set (Fin C.dim → ℤ))) :=
    Desingularization.WeakFactorization.GoodToricPoint.split_extendedMonoid Q0 hu hfg hsat hfree ha₀ hunit
  have hχ0 : χ 0 = 1 := by
    simp [χ, ToricChart.monomial]
  have hχadd : ∀ x y, χ (x + y) = χ x * χ y := by
    intro x y
    simp [χ, ToricChart.monomial, ofAdd_add, map_mul]
  let e : AddSubgroup.closure (E : Set (Fin C.dim → ℤ)) →+ C.weightHom.ker :=
    { toFun := fun x => ⟨x, hker x⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he : Function.Injective e := fun x y h => Subtype.ext (show (x : Fin C.dim → ℤ) = y from congrArg (fun z : C.weightHom.ker => (z : Fin C.dim → ℤ)) h)
  have hcs : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k χ W :=
    Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.isCharacterSystem_of_injective
      (AlgHom.id k K) χ (fun m : C.weightHom.ker => C.monomial m) e he (fun _ => rfl) W hchar
  have hmap : ∀ x ∈ {m : C.weightHom.ker | (m : Fin C.dim → ℤ) ∈ C.exponentCone}, ∃ y ∈ Q',
      (AlgHom.id k K) (C.monomial (x : Fin C.dim → ℤ)) = χ y := by
    intro x hx
    have hz : (x : Fin C.dim → ℤ) ∈ C.zeroWeightCone := ⟨hx, x.2⟩
    exact ⟨⟨x, AddSubgroup.subset_closure (hP0 hz)⟩, hP0 hz, rfl⟩
  have hunr' := Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.isFormallyUnramifiedInclusion_adjoinMapCharacters
      (AlgHom.id k K) (fun m : C.weightHom.ker => C.monomial m) {m | (m : Fin C.dim → ℤ) ∈ C.exponentCone} χ Q' W A₀ hunr hmap
  have hfgB := Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters_fg
      (AlgHom.id k K) (A₀ := A₀) (χ := χ) (Q := Q') hχ0 hχadd hA₀.1 hsplit
  have hB : Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters
      (AlgHom.id k K) A₀ χ Q' = Algebra.adjoin k ((A₀ : Set K) ∪ C.monomial '' (E : Set (Fin C.dim → ℤ))) := by
    rw [Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters]
    congr 2
    · ext y
      simp
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨⟨m, AddSubgroup.subset_closure hm⟩, hm, rfl⟩
  have hspan : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField
      (Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters
        (AlgHom.id k K) A₀ χ Q') := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA₀.2.1 x
    have hle : ∀ z ∈ A₀, z ∈ Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters
        (AlgHom.id k K) A₀ χ Q' := fun z hz =>
      Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.map_mem_adjoinMapCharacters
        (AlgHom.id k K) χ Q' hz
    exact ⟨a, hle a ha, b, hle b hb, hb0, rfl⟩
  have hgood : Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood k :=
    Desingularization.SemistableReduction.BallFamilies.unramifiedOverMonoidAlgebraGood k
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.saturatedMonoidAlgebraIsNormal k)
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.etaleOfFormallyUnramifiedOverNormalDomain
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartPointHasLogCoord_of_dimensionFormula k
      (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k)
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k)
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartTaylorExistsUnique_of_subalgebraSpectrumProperties k
        (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k)))
  have hmain := (hgood (K := K) χ Q' (⟨a₀, AddSubgroup.subset_closure (AddSubmonoid.mem_sup_left ha₀)⟩ : AddSubgroup.closure (E : Set (Fin C.dim → ℤ))) W
    (Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.adjoinMapCharacters (AlgHom.id k K) A₀ χ Q')
    hcs hsplit hfgB hspan hunr').1
  rw [hB] at hmain
  exact hmain

end Desingularization.WeakFactorization.FreeFactorSplitting
