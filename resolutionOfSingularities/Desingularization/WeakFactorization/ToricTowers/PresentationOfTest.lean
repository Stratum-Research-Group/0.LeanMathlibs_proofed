import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.WeakFactorization.LeadingMonomialPresentation.ResidueBasis
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.LeadingMonomialPresentation
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers
universe u

theorem leading_monomial_presentation {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k)
    (hP : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormulaAtPoint k) (X : ToricChart k K) (N : ℕ) (sg : ℤ) (R : Subalgebra k K) (D II : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (T : ToricChartData X N sg R D) (hC : GoodChart X) (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) (hL : IsLogMonomialWrtBasis T.toToricBasis II R)
    (hne : ∃ e ∈ II R, e ≠ 0) :
    ∃ Pp : MonomialTowers.LogMonomialPresentation D II R, ∃ (ex : Fin Pp.coordinates.r ≃ Fin T.numCoords) (ey : Fin Pp.coefficient' ≃ T.UnitIndex),
      (∀ i, ((Pp.coordinates.e i : Kˣ) : K) = T.coordinate (ex i)) ∧ (∀ j, Pp.coordinates.y (Pp.unit j) = T.unit (ey j)) := by
  classical
  obtain ⟨nn, hnn⟩ := hL
  have hR' := hR
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsPoint at hR'
  obtain ⟨A, -, hA⟩ := hR'
  have hLoc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := (hB.1.mp hA).1
  unfold GoodChart at hC
  obtain ⟨-, -, hG⟩ := hC
  obtain ⟨-, ⟨d', zz, -, hnon, hdim⟩, -, -⟩ := hG N sg R D T
  obtain ⟨dr, W, hres, hpoly, htr⟩ :=
    exists_residue_basis_presentation hB hP R hR (T.numCoords + T.UnitIndex.card + d') hdim
  let ey : Fin T.UnitIndex.card ≃ T.UnitIndex := T.UnitIndex.equivFin.symm
  obtain ⟨e, he⟩ : ∃ e : Fin T.numCoords → Kˣ, ∀ i, (e i : K) = T.coordinate i :=
    ⟨fun i => X.monomialHom (Multiplicative.ofAdd (T.exponentVectors (Sum.inl i))), fun i => rfl⟩
  obtain ⟨y, hyl, hyr⟩ : ∃ y : Fin (T.UnitIndex.card + d') → K,
      (∀ j, y (Fin.castAdd d' j) = T.unit (ey j)) ∧ (∀ j, y (Fin.natAdd T.UnitIndex.card j) = zz j) :=
    ⟨Fin.append (fun j => T.unit (ey j)) zz, fun j => by simp, fun j => by simp⟩
  have hrange : Set.range y = Set.range T.unit ∪ Set.range zz := by
    ext x
    simp only [Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨j, rfl⟩
      induction j using Fin.addCases with
      | left j => exact Or.inl ⟨ey j, (hyl j).symm⟩
      | right j => exact Or.inr ⟨j, (hyr j).symm⟩
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Fin.castAdd d' (ey.symm j), by rw [hyl, Equiv.apply_symm_apply]⟩
      · exact ⟨Fin.natAdd _ j, hyr j⟩
  have hcoordRange : Set.range (fun i => (e i : K)) = Set.range T.coordinate := by
    simp only [he]
  have hspan0 : _root_.Desingularization.LogRegularModels.nonUnits R =
      _root_.Desingularization.LogRegularModels.spanIn R (Set.range (fun i => (e i : K)) ∪ Set.range y) := by
    rw [hnon, hrange, hcoordRange, Set.union_assoc]
  have hy : ∀ j, y j ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro j
    rw [hspan0]
    unfold _root_.Desingularization.LogRegularModels.spanIn
    exact Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)
  have hmaxl := nonUnits_eq_span_of_generators hB R hLoc e y
    (fun i => by rw [he]; exact T.coordinate_nonunit i) hy hspan0
  have hQ : ∀ a : Fin T.numCoords → ℤ, a ∈ nonnegOrthant T.numCoords ↔ ∀ i, 0 ≤ a i :=
    fun a => Iff.rfl
  have htr' : Algebra.trdeg k K = ((T.numCoords + (T.UnitIndex.card + d') + dr : ℕ) : Cardinal) := by
    rw [htr, Nat.add_assoc T.numCoords T.UnitIndex.card d']
  have hbdry : ∃ a₀ ∈ nonnegOrthant T.numCoords,
      (∀ a ∈ nonnegOrthant T.numCoords, ∃ n : ℕ, n • a₀ - a ∈ nonnegOrthant T.numCoords) ∧
        _root_.Desingularization.LogRegularModels.radical R (D R) =
          _root_.Desingularization.LogRegularModels.radical R {((∏ i, e i ^ a₀ i : Kˣ) : K)} := by
    refine ⟨fun _ => 1, (hQ _).2 (fun _ => zero_le_one), ?_, ?_⟩
    · intro a ha
      refine ⟨∑ i, (a i).toNat, (hQ _).2 fun i => ?_⟩
      have h1 : a i ≤ ((a i).toNat : ℤ) := Int.self_le_toNat (a i)
      have h2 : (a i).toNat ≤ ∑ j, (a j).toNat :=
        Finset.single_le_sum (f := fun j => (a j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      have h3 : (((a i).toNat : ℕ) : ℤ) ≤ ((∑ j, (a j).toNat : ℕ) : ℤ) := by exact_mod_cast h2
      show (0 : ℤ) ≤ (∑ j, (a j).toNat) • (1 : ℤ) - a i
      rw [nsmul_eq_mul, mul_one]
      linarith
    · rw [T.boundary]
      congr 2
      simp only [zpow_one, Units.coe_prod, he]
  let coords : _root_.Desingularization.LogRegularModels.LogCoordinates R (D R) :=
    ⟨T.numCoords, T.UnitIndex.card + d', dr, e, nonnegOrthant T.numCoords, y, W,
      nonnegOrthant_fg _, mem_nonnegOrthant_of_nsmul_mem, closure_nonnegOrthant_eq_top _,
      hmaxl, hres, hpoly, htr', hbdry⟩
  have hm : ∀ a : Fin T.numCoords → ℕ, MonomialTowers.monomial coords a = ∏ i, T.coordinate i ^ a i := by
    intro a
    unfold MonomialTowers.monomial
    simp only [coords, he]
  refine ⟨⟨coords, fun a => hQ a, T.UnitIndex.card, Fin.castAdd d', Fin.castAdd_injective _ _,
    ↑(nn none), fun j => ↑(nn (some (ey j))), ?_, ?_⟩, Equiv.refl _, ey, fun i => he i, fun j => hyl j⟩
  · rw [hnn]
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_iUnion, Finset.mem_coe, hm]
    constructor
    · rintro ⟨o, a, ha, rfl⟩
      cases o with
      | none => exact Or.inl ⟨a, ha, by simp⟩
      | some j =>
        refine Or.inr ⟨ey.symm j, a, by simpa using ha, ?_⟩
        simp only [coords, hyl, Equiv.apply_symm_apply, Option.elim_some]
    · rintro (⟨a, ha, rfl⟩ | ⟨j, a, ha, rfl⟩)
      · exact ⟨none, a, ha, by simp⟩
      · exact ⟨some (ey j), a, ha, by simp only [coords, hyl, Option.elim_some]⟩
  · by_contra hcon
    obtain ⟨x, hx, hx0⟩ := hne
    apply hx0
    rw [hnn] at hx
    have hempty : {f | ∃ o, ∃ a ∈ nn o, f = (∏ i, T.coordinate i ^ a i) * o.elim 1 T.unit} = (∅ : Set K) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨o, a, ha, -⟩
      apply hcon
      cases o with
      | none => exact ⟨a, Or.inl ha⟩
      | some j => exact ⟨a, Or.inr (Set.mem_iUnion.mpr ⟨ey.symm j, by simpa using ha⟩)⟩
    rw [hempty] at hx
    unfold _root_.Desingularization.LogRegularModels.spanIn at hx
    simpa using hx

end Desingularization.WeakFactorization.LeadingMonomialPresentation

namespace Desingularization.WeakFactorization.ToricTowers
universe u

theorem leading_monomial_presentation_of_test (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.LogMonomialPresentationOfBasis' k := by
  intro K _ _ X N sg R D II T hC hR hL hne
  haveI : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  exact Desingularization.WeakFactorization.LeadingMonomialPresentation.leading_monomial_presentation
    (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormulaAtPoint k
      (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k)
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k))
    X N sg R D II T hC hR hL hne

end Desingularization.WeakFactorization.ToricTowers
