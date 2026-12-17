import Desingularization.WeakFactorization.ToricDomination.ComparisonPair.ComparisonPair
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricDomination
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma le_normalize (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  exact isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

lemma dominates_trans {A B C : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates A B) (h2 : _root_.Desingularization.LogRegularModels.Dominates B C) : _root_.Desingularization.LogRegularModels.Dominates A C := by
  obtain ⟨hBA, hnBA⟩ := h1
  obtain ⟨hCB, hnCB⟩ := h2
  exact ⟨hCB.trans hBA, hnCB.trans hnBA⟩

lemma center_eq_of_dominates (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {R R0 R1 : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    (h0 : R0 ∈ W) (h1 : R1 ∈ W) (hd0 : _root_.Desingularization.LogRegularModels.Dominates R R0) (hd1 : _root_.Desingularization.LogRegularModels.Dominates R R1) : R0 = R1 := by
  obtain ⟨O, hO, hOR⟩ := hB.val_ex hR
  exact hW.2 R0 h0 R1 h1 O (fun x => hO x) (dominates_trans hOR hd0) (dominates_trans hOR hd1)

lemma pullback_eq_span_of_unique_dominated {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {S R0 : Subalgebra k K} (hR0 : R0 ∈ W) (hd : _root_.Desingularization.LogRegularModels.Dominates S R0)
    (huniq : ∀ R1 ∈ W, _root_.Desingularization.LogRegularModels.Dominates S R1 → R1 = R0) : _root_.Desingularization.LogRegularModels.pullback W J S = _root_.Desingularization.LogRegularModels.spanIn S (J R0) := by
  show _root_.Desingularization.LogRegularModels.spanIn S
      {f | ∃ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates S R ∧ f ∈ J R} = _
  congr 1
  ext f
  constructor
  · rintro ⟨R1, hR1, hd1, hf⟩
    rwa [huniq R1 hR1 hd1] at hf
  · intro hf
    exact ⟨R0, hR0, hd, hf⟩

lemma span_eq_span_singleton_of_div_mem {R : Subalgebra k K} {S : Set K} {γ : K} (hγ : γ ∈ S) (h0 : γ ≠ 0)
    (hS : ∀ s ∈ S, s / γ ∈ R) : _root_.Desingularization.LogRegularModels.spanIn R S = _root_.Desingularization.LogRegularModels.spanIn R {γ} := by
  show ((Submodule.span R S : Submodule R K) : Set K) = ((Submodule.span R {γ} : Submodule R K) : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro s hs
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨s / γ, hS s hs⟩, ?_⟩
    rw [Subalgebra.smul_def]
    exact div_mul_cancel₀ s h0
  · exact Submodule.span_mono (Set.singleton_subset_iff.mpr hγ)

lemma monomial_sub_mem_of_marked_minimal (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (T : ToricChartData X N sg R D) (hN : 0 < N) {g : Fin X.dim → ℤ} (hgM : T.Marked g)
    (hmin : ∀ m ∈ X.exponentCone, X.weight m = X.weight g → ∀ i, T.coordinateExponent i g ≤ T.coordinateExponent i m) {m : Fin X.dim → ℤ} (hm : m ∈ X.exponentCone)
    (hw : X.weight m = X.weight g) : X.monomial (m - g) ∈ R := by
  have hw0 : X.weight (m - g) = 0 := by
    rw [ToricChart.weight, ToricChart.weight] at hw
    rw [ToricChart.weight, map_sub, hw, sub_self]
  have hA : X.adjoinMonomials T.exponentSet ≤ R := by
    obtain ⟨p, -, hp⟩ := T.localized
    intro x hx
    have hx' : x ∈ _root_.Desingularization.LogRegularModels.localizationAt
        (X.adjoinMonomials T.exponentSet) p :=
      Algebra.subset_adjoin (Set.mem_union_left _ hx)
    rwa [← hp] at hx'
  apply hA
  apply Algebra.subset_adjoin
  refine Set.mem_union_right _ ⟨m - g, ?_, rfl⟩
  show X.weight (m - g) = 0 ∧ (∀ i, 0 ≤ T.coordShifted i (m - g)) ∧ ∀ j, 0 ≤ T.unitShifted j (m - g)
  refine ⟨hw0, ?_, ?_⟩
  · intro i
    have h := hmin m hm hw i
    rw [ToricChartData.coordinateExponent, ToricChartData.coordinateExponent, hw] at h
    have hNq : (0 : ℚ) < N := by exact_mod_cast hN
    rw [div_le_div_iff_of_pos_right hNq] at h
    have h' : T.coordShifted i ((N : ℤ) • g - X.weight g • T.weightMap)
        ≤ T.coordShifted i ((N : ℤ) • m - X.weight g • T.weightMap) := by exact_mod_cast h
    simp only [map_sub, map_zsmul, smul_eq_mul] at h'
    have key : (N : ℤ) * T.coordShifted i g ≤ (N : ℤ) * T.coordShifted i m := by linarith
    have hle : T.coordShifted i g ≤ T.coordShifted i m :=
      le_of_mul_le_mul_left key (by exact_mod_cast hN)
    rw [map_sub]
    linarith
  · intro j
    rw [T.unit_exponent j (m - g) hw0]
    have hgj : g j = 0 := (show ∀ j ∈ T.UnitIndex, g j = 0 from hgM) j j.2
    have hvar : X.numBoundaryCoords ≤ ((j : Fin X.dim) : ℕ) ∧ ((j : Fin X.dim) : ℕ) < X.numPolynomialCoords :=
      T.finite_index j j.2
    have hmj : 0 ≤ m j :=
      (show ∀ j' : Fin X.dim, (j' : ℕ) < X.numPolynomialCoords → 0 ≤ m j' from hm) j hvar.2
    rw [Pi.sub_apply, hgj, sub_zero]
    exact hmj

lemma exists_marked_minimal_of_mem_weights {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)
    {Λ : Finset ℤ} (hH : LevelCondition T Λ Λ.card) {l : ℤ} (hl : l ∈ Λ) :
    ∃ g ∈ X.exponentCone, T.Marked g ∧ X.weight g = l ∧ ∀ m ∈ X.exponentCone, X.weight m = l → ∀ i, T.coordinateExponent i g ≤ T.coordinateExponent i m := by
  obtain ⟨g, hg, hM, hw, hmin⟩ := hH {l} (Finset.singleton_subset_iff.mpr hl)
    (by rw [Finset.card_singleton]; omega)
  exact ⟨g, hg, hM, Finset.mem_singleton.mp hw,
    fun m hm hml i => hmin m hm (Finset.mem_singleton.mpr hml) i⟩

end Desingularization.WeakFactorization.ToricDomination
