import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.Existence
import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.PrimeParameters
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
namespace Desingularization.WeakFactorization.WallCharts.ToricLogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers Desingularization.SemistableReduction.BirationalAlgebra.Localizations

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomial_sum (X : ToricChart k K) {ι : Type*} (s : Finset ι) (c : ι → ℤ) (v : ι → Fin X.dim → ℤ) :
    X.monomial (∑ t ∈ s, c t • v t) = ∏ t ∈ s, X.monomial (v t) ^ c t := by
  rw [ToricChart.monomial, ofAdd_sum, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [ToricChart.monomial, ofAdd_zsmul, map_zpow, Units.val_zpow_eq_zpow_val]

theorem monomial_neg (X : ToricChart k K) (m : Fin X.dim → ℤ) : X.monomial (-m) = (X.monomial m)⁻¹ := by
  rw [ToricChart.monomial, ToricChart.monomial, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]

theorem monomial_ne_zero (X : ToricChart k K) (m : Fin X.dim → ℤ) : X.monomial m ≠ 0 := by
  rw [ToricChart.monomial]
  exact Units.ne_zero _

theorem isUnit_zpow {R : Subalgebra k K} {u : K} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R u) (n : ℤ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (u ^ n) := by
  obtain ⟨h1, h2, h3⟩ := hu
  have key : ∀ n : ℕ, u ^ n ∈ R ∧ (u ^ n)⁻¹ ∈ R := fun n =>
    ⟨pow_mem h1 n, by rw [← inv_pow]; exact pow_mem h3 n⟩
  refine ⟨?_, zpow_ne_zero n h2, ?_⟩ <;> rcases n with n | n
  · simpa using (key n).1
  · rw [zpow_negSucc]; exact (key (n + 1)).2
  · simpa using (key n).2
  · rw [zpow_negSucc, inv_inv]; exact (key (n + 1)).1

theorem isUnit_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (g i)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, g i) := by
  refine ⟨prod_mem fun i hi => (h i hi).1, Finset.prod_ne_zero_iff.mpr fun i hi => (h i hi).2.1, ?_⟩
  rw [← Finset.prod_inv_distrib]
  exact prod_mem fun i hi => (h i hi).2.2

theorem monomial_eq_prod_basis {X : ToricChart k K} (T : ToricBasis X) (m : Fin X.dim → ℤ) (hm : X.weight m = 0) :
    X.monomial m = ∏ t : BasisIndex T, X.monomial (T.exponentVectors t) ^ T.coefficients t m := by
  rw [congrArg X.monomial (T.span m hm), monomial_sum]

private theorem le_of_mem_spec' {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) :
    A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro a ha
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Or.inl ha)

theorem isUnit_basis_monomial {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)
    (l : Fin T.numExtra) : _root_.Desingularization.LogRegularModels.IsUnitIn R (X.monomial (T.exponentVectors (.inr (.inr l)))) := by
  set v := T.exponentVectors (.inr (.inr l)) with hv
  have hcoef : ∀ t, t ≠ (.inr (.inr l) : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra) →
      T.coefficients t v = 0 := by
    intro t ht
    rw [hv, T.dual, if_neg ht]
  have hw : X.weight v = 0 := T.mem_maximal _
  have hmem : ∀ s : ℤ, s • v ∈ T.exponentSet := by
    intro s
    unfold ToricBasis.exponentSet
    rw [Set.mem_ofPred_eq]
    refine ⟨?_, fun i => ?_, fun j => ?_⟩
    · unfold ToricChart.weight at hw ⊢
      rw [map_zsmul, hw, smul_zero]
    · unfold ToricBasis.coordShifted
      rw [map_zsmul, hcoef _ (by simp), smul_zero]
    · unfold ToricBasis.unitShifted
      rw [map_zsmul, hcoef _ (by simp), smul_zero]
  have hle := le_of_mem_spec' T.localized
  have hin : ∀ s : ℤ, X.monomial (s • v) ∈ R := fun s =>
    hle (by unfold ToricChart.adjoinMonomials; exact Algebra.subset_adjoin (Or.inr ⟨_, hmem s, rfl⟩))
  refine ⟨by simpa using hin 1, monomial_ne_zero X v, ?_⟩
  rw [← monomial_neg]
  simpa using hin (-1)
end

private theorem monomial_split {k K : Type u} [Field k] [Field K] [Algebra k K] {X : ToricChart k K} (T : ToricBasis X)
    (m : Fin X.dim → ℤ) (hm : X.weight m = 0) :
    X.monomial m = ((∏ i, T.coordinate i ^ T.coordShifted i m) * ∏ j, T.unit j ^ T.unitShifted j m) *
      ∏ l, X.monomial (T.exponentVectors (.inr (.inr l))) ^ T.coefficients (.inr (.inr l)) m := by
  rw [monomial_eq_prod_basis T m hm, Fintype.prod_sum_type, Fintype.prod_sum_type, mul_assoc]
  rfl

private theorem denom_ne_zero {k K : Type u} [Field k] [Field K] [Algebra k K] {X : ToricChart k K} (T : ToricBasis X)
    (m : Fin X.dim → ℤ) : (∏ i, T.coordinate i ^ T.coordShifted i m) * ∏ j, T.unit j ^ T.unitShifted j m ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (monomial_ne_zero X _))
    (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (monomial_ne_zero X _))

private theorem isUnit_quotient {k K : Type u} [Field k] [Field K] [Algebra k K] {X : ToricChart k K} {N : ℕ} {sg : ℤ}
    {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)
    (m : Fin X.dim → ℤ) (hm : X.weight m = 0) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R
      (X.monomial m / ((∏ i, T.coordinate i ^ T.coordShifted i m) * ∏ j, T.unit j ^ T.unitShifted j m)) := by
  rw [monomial_split T.toToricBasis m hm, mul_div_cancel_left₀ _ (denom_ne_zero T.toToricBasis m)]
  exact isUnit_prod _ _ fun l _ => isUnit_zpow (isUnit_basis_monomial T l) _

private theorem chart_conditions (k : Type u) [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K]
    [Algebra k K] {X : ToricChart k K} {x : Subalgebra k K} (hO : X.center = x) (hsm : X.IsSmoothAt x)
    {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (T : ToricChartData X N sg R D) :
    IsRegularLocalRing R ∧
      (∃ (d : ℕ) (zz : Fin d → K), (∀ l, zz l ∈ R) ∧
        _root_.Desingularization.LogRegularModels.nonUnits R =
          _root_.Desingularization.LogRegularModels.spanIn R (Set.range T.coordinate ∪ Set.range T.unit ∪ Set.range zz) ∧
        ringKrullDim R = ↑(T.numCoords + T.UnitIndex.card + d)) ∧
      (∀ m : Fin X.dim → ℤ, X.weight m = 0 → _root_.Desingularization.LogRegularModels.IsUnitIn R
        (X.monomial m / ((∏ i, T.coordinate i ^ T.coordShifted i m) * ∏ j, T.unit j ^ T.unitShifted j m))) ∧
      ∀ m : Fin X.dim → ℤ, X.weight m = 0 → (X.monomial m ∈ R ↔ m ∈ T.exponentSet) := by
  classical
  set B := T.toToricBasis with hB
  obtain ⟨A, d, W, hC, hL, hRA⟩ := exists_toric_log_chart k hO hsm T
  have hy : ∀ l, charValueOnBasisSnd (fun m : X.weightHom.ker => X.monomial m) (basisEquiv B) l =
      X.monomial (B.exponentVectors (indexEquiv B (.inr l))) := by
    intro l
    unfold charValueOnBasisSnd
    rw [basisEquiv_symm_single]
  have hnon : ∀ l, charValueOnBasisSnd (fun m : X.weightHom.ker => X.monomial m) (basisEquiv B) l ∈
      _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro l
    rw [hy, indexEquiv_inr]
    cases splitEquiv B l with
    | inl i => exact T.coordinate_nonunit i
    | inr j => exact T.unit_nonzero j
  obtain ⟨c', z, b', hzb, hzR, hmax, hreg, hdim⟩ := regular_of_log_chart k _ _ _ _ hL hRA hnon
  have hzi : ∀ s, z (b' ((splitEquiv B).symm s)) = Sum.elim T.coordinate T.unit s := by
    intro s
    rw [hzb, hy, indexEquiv_inr, Equiv.apply_symm_apply]
    cases s <;> rfl
  let S : Finset (Fin c') := Finset.univ.filter (fun j => j ∉ Set.range b')
  have hS1 : (Finset.univ.filter (fun j => j ∈ Set.range b')).card = B.numCoords + B.UnitIndex.card := by
    rw [show Finset.univ.filter (fun j => j ∈ Set.range b') = Finset.univ.map b' by ext j; simp]
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c')))
    (fun j => j ∈ Set.range b')
  simp only [Finset.card_univ, Fintype.card_fin] at htot
  refine ⟨hreg, ⟨S.card, fun l => z (S.equivFin.symm l), fun l => hzR _, ?_, ?_⟩,
    isUnit_quotient T, fun m hm => ⟨fun hmR => ?_, fun hmE => ?_⟩⟩
  · rw [hmax]
    congr 1
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j ∈ Set.range b'
      · obtain ⟨l, rfl⟩ := hj
        have := hzi (splitEquiv B l)
        rw [Equiv.symm_apply_apply] at this
        rw [this]
        cases splitEquiv B l with
        | inl i => exact Or.inl (Or.inl ⟨i, rfl⟩)
        | inr u => exact Or.inl (Or.inr ⟨u, rfl⟩)
      · refine Or.inr ⟨S.equivFin ⟨j, by simpa [S] using hj⟩, ?_⟩
        simp
    · rintro ((⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨l, rfl⟩)
      · exact ⟨_, hzi (.inl i)⟩
      · exact ⟨_, hzi (.inr u)⟩
      · exact ⟨_, rfl⟩
  · have hc : c' = B.numCoords + B.UnitIndex.card + S.card := by
      simp only [S]
      omega
    rw [hdim]
    exact_mod_cast hc
  · have hU := isUnit_quotient T m hm
    have hprod : ∏ l, z (b' l) ^ B.coefficients (indexEquiv B (.inr l)) m =
        (∏ i, T.coordinate i ^ T.coordShifted i m) * ∏ j, T.unit j ^ T.unitShifted j m := by
      rw [← Equiv.prod_comp (splitEquiv B).symm, Fintype.prod_sum_type]
      simp only [hzi, indexEquiv_inr, Equiv.apply_symm_apply]
      rfl
    have key := exponents_nonneg R z hzR hmax hreg hdim b' _ hU
      (fun l => B.coefficients (indexEquiv B (.inr l)) m)
      (by rw [hprod, div_mul_cancel₀ _ (denom_ne_zero B m)]; exact hmR)
    unfold ToricBasis.exponentSet
    rw [Set.mem_ofPred_eq]
    refine ⟨hm, fun i => ?_, fun j => ?_⟩
    · have := key ((splitEquiv B).symm (.inl i))
      rwa [indexEquiv_inr, Equiv.apply_symm_apply] at this
    · have := key ((splitEquiv B).symm (.inr j))
      rwa [indexEquiv_inr, Equiv.apply_symm_apply] at this
  · exact le_of_mem_spec' T.localized
      (by unfold ToricChart.adjoinMonomials; exact Algebra.subset_adjoin (Or.inr ⟨m, hmE, rfl⟩))

theorem toric_chart_of_isChartAt (k : Type u) [Field k] [PerfectField k] : GoodChartOfIsChartAt k := by
  haveI := Desingularization.PerfectBaseField.of_perfectField k
  unfold GoodChartOfIsChartAt
  intro K L _ _ _ _ F Y I Wd x X _ hX
  unfold ToricChart.IsChartAt at hX
  obtain ⟨hO, -, -, hadm, hsm⟩ := hX
  unfold GoodChart
  refine ⟨?_, ?_, fun N sg R D T => chart_conditions k hO hsm T⟩
  · unfold ToricChart.WeightsAdmissible at hadm
    exact hadm.2.1
  · have hsm' := hsm
    unfold ToricChart.IsSmoothAt at hsm'
    obtain ⟨A0, -, -, hA0, hxA0, -⟩ := hsm'
    unfold _root_.Desingularization.LogRegularModels.IsAffineChart at hA0
    intro f
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA0.2.1 f
    have hle := le_of_mem_spec' hxA0
    rw [hO]
    exact ⟨a, hle ha, b, hle hb, hb0, rfl⟩

end Desingularization.WeakFactorization.WallCharts.ToricLogCharts
