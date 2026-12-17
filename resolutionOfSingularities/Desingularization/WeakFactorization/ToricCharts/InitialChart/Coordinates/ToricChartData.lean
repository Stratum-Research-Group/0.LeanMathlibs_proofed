import Desingularization.WeakFactorization.ToricCharts.InitialChart.Coordinates.ParameterIndices
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricCharts.InitialChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization
open scoped Classical

noncomputable section

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x g : K} : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  show x ∈ ((Submodule.span (↥R) {g} : Submodule R K) : Set K) ↔ _
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

private theorem radical_singleton_subset_of_pow_mem {R : Subalgebra k K} {f g : K} (N : ℕ)
    (h : f ^ N ∈ _root_.Desingularization.LogRegularModels.spanIn R {g}) :
    _root_.Desingularization.LogRegularModels.radical R {f} ⊆ _root_.Desingularization.LogRegularModels.radical R {g} := by
  obtain ⟨s, hs, hfs⟩ := mem_spanIn_singleton_iff.1 h
  intro x hx
  obtain ⟨hxR, n, hn⟩ : x ∈ R ∧ ∃ n : ℕ, x ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R {f} := hx
  obtain ⟨r, hr, hxr⟩ := mem_spanIn_singleton_iff.1 hn
  show x ∈ R ∧ ∃ n : ℕ, x ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R {g}
  refine ⟨hxR, n * N, mem_spanIn_singleton_iff.2 ⟨r ^ N * s, R.mul_mem (R.pow_mem hr N) hs, ?_⟩⟩
  rw [pow_mul, hxr, mul_pow, hfs]
  ring

theorem radical_singleton_eq_of_dvd_of_pow_dvd {R : Subalgebra k K} {f g : K} (N : ℕ) (h1 : f ∈ _root_.Desingularization.LogRegularModels.spanIn R {g}) (h2 : g ^ N ∈ _root_.Desingularization.LogRegularModels.spanIn R {f}) :
    _root_.Desingularization.LogRegularModels.radical R {f} = _root_.Desingularization.LogRegularModels.radical R {g} := by
  refine Set.Subset.antisymm (radical_singleton_subset_of_pow_mem 1 (by rwa [pow_one])) (radical_singleton_subset_of_pow_mem N h2)

namespace Coordinates
variable {C : ToricChart k K} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (S : Coordinates C R D)

private theorem isUnitIn_monomial_of_sub_mem (hA : C.adjoinMonomials (positiveCone S.torusPoint : Set (Fin C.dim → ℤ)) ≤ R)
    {m v : Fin C.dim → ℤ} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial m)) (hv : v ∈ positiveCone S.torusPoint)
    (hmv : m - v ∈ positiveCone S.torusPoint) : _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial v) := by
  obtain ⟨-, -, hinv⟩ : C.monomial m ∈ R ∧ C.monomial m ≠ 0 ∧ (C.monomial m)⁻¹ ∈ R := hu
  have e : (C.monomial v)⁻¹ = C.monomial (m - v) * (C.monomial m)⁻¹ := by
    rw [← monomial_neg, ← monomial_neg, ← monomial_add]
    congr 1
    abel
  show C.monomial v ∈ R ∧ C.monomial v ≠ 0 ∧ (C.monomial v)⁻¹ ∈ R
  refine ⟨monomial_mem_of_mem_positiveCone S.torusPoint hA hv, (C.monomialHom _).ne_zero, ?_⟩
  rw [e]
  exact R.mul_mem (monomial_mem_of_mem_positiveCone S.torusPoint hA hmv) hinv

theorem parameterCoordinate_eq_zero_of_isUnit_monomial (hA : C.adjoinMonomials (positiveCone S.torusPoint : Set (Fin C.dim → ℤ)) ≤ R) {m : Fin C.dim → ℤ} (hm : m ∈ positiveCone S.torusPoint)
    (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial m)) : (∀ i : S.ParameterIndex, S.parameterCoordinate i.1 m = 0) ∧ ∀ j ∈ S.torusPoint.freeCoords, m j = 0 := by
  have hw := (properties_of_mem_positiveCone S.torusPoint hm).2.2
  obtain ⟨hX, hF⟩ := (S.mem_positiveCone_iff hw).1 hm
  constructor
  · intro i
    refine le_antisymm (not_lt.1 fun hlt => i.2 ?_) (hX _)
    refine S.isUnitIn_monomial_of_sub_mem hA hu (AddSubmonoid.mem_sup_left (S.parameterVector_mem_monoid _)) ?_
    have hw' : C.weight (m - S.parameterVector i.1) = 0 := by
      rw [sub_eq_add_neg, weight_add, weight_neg, hw, S.weight_parameterVector, neg_zero, add_zero]
    refine (S.mem_positiveCone_iff hw').2 ⟨fun i' => ?_, fun j hj => ?_⟩
    · rw [map_sub, S.parameterCoordinate_parameterVector]
      split_ifs with h
      · subst h
        omega
      · simpa using hX i'
    · rw [Pi.sub_apply, S.torusPoint.faceMonoid_apply_freeCoords _ (S.parameterVector_mem_monoid _) j hj, sub_zero]
      exact hF j hj
  · intro j hj
    refine le_antisymm (not_lt.1 fun hlt => S.torusPoint.not_isUnitIn_freeGenerator j hj ?_) (hF j hj)
    refine S.isUnitIn_monomial_of_sub_mem hA hu
      (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (Finset.mem_coe.2 hj)))) ?_
    have hgen := S.torusPoint.freeGenerator_spec j hj
    have hw' : C.weight (m - S.torusPoint.freeGenerator j) = 0 := by
      rw [sub_eq_add_neg, weight_add, weight_neg, hw, hgen.1, neg_zero, add_zero]
    refine (S.mem_positiveCone_iff hw').2 ⟨fun i' => ?_, fun j' hj' => ?_⟩
    · rw [map_sub, S.parameterCoordinate_unitVector _ hj, sub_zero]
      exact hX i'
    · rw [Pi.sub_apply]
      by_cases h : j' = j
      · rw [h, hgen.2.1]
        omega
      · rw [hgen.2.2 j' hj' h, sub_zero]
        exact hF j' hj'

theorem mem_exponentSet_of_mem_hyperplane {m : Fin C.dim → ℤ} (hm : m ∈ positiveCone S.torusPoint) : m ∈ S.toricBasis.exponentSet := by
  have hw := (properties_of_mem_positiveCone S.torusPoint hm).2.2
  obtain ⟨hX, hF⟩ := (S.mem_positiveCone_iff hw).1 hm
  refine ⟨hw, fun i => ?_, fun j => ?_⟩
  · rw [toricBasis_parameterExponent_eq]
    exact hX _
  · rw [toricBasis_unitExponent_eq, S.unitCoordinate_apply _ hw]
    exact hF _ j.2

theorem monomial_mem_of_mem_exponentSet (hA : C.adjoinMonomials (positiveCone S.torusPoint : Set (Fin C.dim → ℤ)) ≤ R) {m : Fin C.dim → ℤ} (hm : m ∈ S.toricBasis.exponentSet) : C.monomial m ∈ R := by
  obtain ⟨hw, hX, hF⟩ := hm
  refine S.monomial_mem_of_nonneg hA hw (fun i => ?_) (fun j hj => ?_)
  · have h : 0 ≤ S.parameterCoordinate (S.parameterIndexEquiv (S.parameterIndexEquiv.symm i)).1 m :=
      hX (S.parameterIndexEquiv.symm i)
    rwa [Equiv.apply_symm_apply] at h
  · have h := hF ⟨j, hj⟩
    rwa [toricBasis_unitExponent_eq, S.unitCoordinate_apply _ hw] at h

theorem parameterCoordinate_sum_parameterVector_eq_one (i : S.ParameterIndex) : S.parameterCoordinate i.1 (∑ i' : S.ParameterIndex, S.parameterVector i'.1) = 1 := by
  rw [map_sum]
  simp_rw [S.parameterCoordinate_parameterVector]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Subtype.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem sum_parameterVector_apply_eq_zero_of_mem {j : Fin C.dim} (hj : j ∈ S.torusPoint.freeCoords) : (∑ i' : S.ParameterIndex, S.parameterVector i'.1) j = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i' _ => S.torusPoint.faceMonoid_apply_freeCoords _ (S.parameterVector_mem_monoid _) j hj

theorem weight_sum_parameterVector_eq_zero : C.weight (∑ i' : S.ParameterIndex, S.parameterVector i'.1) = 0 := by
  show C.weightHom _ = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun i' _ => S.weight_parameterVector _

private theorem monomial_sum_eq_prod {ι : Type*} (s : Finset ι) (f : ι → Fin C.dim → ℤ) :
    C.monomial (∑ i ∈ s, f i) = ∏ i ∈ s, C.monomial (f i) := by
  classical
  refine Finset.induction_on s (by simp [ToricChart.monomial]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.prod_insert ha, monomial_add, ih]

theorem radical_boundary_eq_radical_prod (hA : C.adjoinMonomials (positiveCone S.torusPoint : Set (Fin C.dim → ℤ)) ≤ R) :
    _root_.Desingularization.LogRegularModels.radical R (D R) = _root_.Desingularization.LogRegularModels.radical R {∏ i, S.toricBasis.coordinate i} := by
  obtain ⟨a₀, ha₀, hN, hrad⟩ := S.torusPoint.boundary_radical
  have hprod : ∏ i, S.toricBasis.coordinate i = C.monomial (∑ i' : S.ParameterIndex, S.parameterVector i'.1) := by
    rw [monomial_sum_eq_prod]
    exact Equiv.prod_comp S.parameterIndexEquiv (fun i' : S.ParameterIndex => C.monomial (S.parameterVector i'.1))
  rw [hrad, hprod]
  have hvF : (∑ i' : S.ParameterIndex, S.parameterVector i'.1) ∈ S.torusPoint.faceMonoid :=
    AddSubmonoid.sum_mem _ fun i' _ => S.parameterVector_mem_monoid _
  have hvw := S.weight_sum_parameterVector_eq_zero
  have hvp := S.parameterCoordinate_sum_parameterVector_eq_one
  have hvj : ∀ j ∈ S.torusPoint.freeCoords, (∑ i' : S.ParameterIndex, S.parameterVector i'.1) j = 0 :=
    fun j hj => S.sum_parameterVector_apply_eq_zero_of_mem hj
  generalize (∑ i' : S.ParameterIndex, S.parameterVector i'.1) = v at hvF hvw hvp hvj ⊢
  have hwa := S.torusPoint.weight_eq_zero_of_mem a₀ ha₀
  apply Set.Subset.antisymm
  · obtain ⟨N, hNv⟩ := hN v hvF
    refine radical_singleton_subset_of_pow_mem N (mem_spanIn_singleton_iff.2
      ⟨C.monomial (N • a₀ - v), monomial_mem_of_mem_positiveCone S.torusPoint hA (AddSubmonoid.mem_sup_left hNv), ?_⟩)
    rw [← monomial_nsmul, ← monomial_add, sub_add_cancel]
  · obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i : S.ParameterIndex, S.parameterCoordinate i.1 a₀ ≤ M :=
      ⟨∑ i : S.ParameterIndex, (S.parameterCoordinate i.1 a₀).toNat, by
        intro i
        have h1 := Int.self_le_toNat (S.parameterCoordinate i.1 a₀)
        have h2 : (S.parameterCoordinate i.1 a₀).toNat ≤ ∑ i' : S.ParameterIndex, (S.parameterCoordinate i'.1 a₀).toNat :=
          Finset.single_le_sum (f := fun i' : S.ParameterIndex => (S.parameterCoordinate i'.1 a₀).toNat)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega⟩
    have hw' : C.weight (M • v - a₀) = 0 := by
      show C.weightHom (M • v - a₀) = 0
      rw [map_sub, map_nsmul]
      change M • C.weight v - C.weight a₀ = 0
      rw [hvw, hwa]
      simp
    refine radical_singleton_subset_of_pow_mem M (mem_spanIn_singleton_iff.2
      ⟨C.monomial (M • v - a₀), S.monomial_mem_of_nonneg hA hw' (fun i => ?_) (fun j hj => ?_), ?_⟩)
    · rw [map_sub, map_nsmul, hvp i, nsmul_eq_mul, mul_one]
      have := hM i
      omega
    · rw [Pi.sub_apply, Pi.smul_apply, hvj j hj, S.torusPoint.faceMonoid_apply_freeCoords _ ha₀ j hj]
      simp
    · rw [← monomial_nsmul, ← monomial_add, sub_add_cancel]

def toToricChartData (hloc : R ∈ _root_.Desingularization.LogRegularModels.spec (C.adjoinMonomials (positiveCone S.torusPoint : Set (Fin C.dim → ℤ)))) (hA : C.adjoinMonomials (positiveCone S.torusPoint : Set (Fin C.dim → ℤ)) ≤ R)
    (N : ℕ) (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) (κ : Fin C.dim → ℤ) (hκ : C.weight κ = N)
    (hκF : ∀ j ∈ S.torusPoint.freeCoords, κ j = 0) (hI3 : ∀ e ∈ C.exponentCone, N • e - C.weight e • κ ∈ positiveCone S.torusPoint)
    (j0 : Fin C.dim) (hj0 : (j0 : ℕ) < C.numPolynomialCoords ∧ 0 < sg * C.coordWeight j0 ∨ C.numPolynomialCoords ≤ (j0 : ℕ)) (hω : C.numPolynomialCoords ≤ (j0 : ℕ) → C.coordWeight j0 ≠ 0)
    (hU : _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial (N • Pi.single j0 1 - C.coordWeight j0 • κ)))
    (huu : _root_.Desingularization.WeakFactorization.ToricTowers.chartWeightIdeal C (sg * N) R = _root_.Desingularization.LogRegularModels.spanIn R {C.monomial (sg • κ)}) : _root_.Desingularization.WeakFactorization.ToricTowers.ToricChartData C N sg R D where
  toToricBasis := S.toricBasis
  weightMap := κ
  weightMap_spec := hκ
  base_condition m hm hw := S.mem_exponentSet_of_mem_hyperplane (S.torusPoint.zeroWeightCone_subset ⟨hm, hw⟩)
  localized := by
    refine (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k).mid hloc ?_ ?_
    · exact Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono (fun m hm => S.mem_exponentSet_of_mem_hyperplane hm)))
    · refine Algebra.adjoin_le (Set.union_subset (fun x hx => hA (Algebra.subset_adjoin (Or.inl hx))) ?_)
      rintro _ ⟨m, hm, rfl⟩; exact S.monomial_mem_of_mem_exponentSet hA hm
  coordinate_nonunit i := ⟨monomial_mem_of_mem_positiveCone S.torusPoint hA (AddSubmonoid.mem_sup_left (S.parameterVector_mem_monoid _)), (S.parameterIndexEquiv i).2⟩
  unit_nonzero j := ⟨monomial_mem_of_mem_positiveCone S.torusPoint hA (AddSubmonoid.mem_sup_right
    (AddSubmonoid.subset_closure (Set.mem_image_of_mem S.torusPoint.freeGenerator (Finset.mem_coe.2 j.2)))), S.torusPoint.not_isUnitIn_freeGenerator j.1 j.2⟩
  boundary := S.radical_boundary_eq_radical_prod hA
  unit_exponent j m hm := by rw [toricBasis_unitExponent_eq, S.unitCoordinate_apply _ hm]
  weightMap_finite := hκF
  unit_eq := huu
  second_condition i j hj m hm hw := by
    rw [toricBasis_parameterExponent_eq]
    refine S.torusPoint.valuation_condition (S.parameterCoordinate (S.parameterIndexEquiv i).1) (fun q hq => ((S.mem_positiveCone_iff (S.torusPoint.weight_eq_zero_of_mem q hq)).1 (AddSubmonoid.mem_sup_left hq)).1 _)
      (fun q hq hu => (S.parameterCoordinate_eq_zero_of_isUnit_monomial hA (AddSubmonoid.mem_sup_left hq) hu).1 _) (fun j hj => S.parameterCoordinate_unitVector _ hj) j hj.1 hj.2 m hm ?_
    rw [hw]; exact weight_single C j
  third_condition e he := by
    have hH := hI3 e he
    rw [← natCast_zsmul] at hH
    have hw := (properties_of_mem_positiveCone S.torusPoint hH).2.2
    obtain ⟨hX, hF⟩ := (S.mem_positiveCone_iff hw).1 hH
    exact ⟨fun i => by rw [toricBasis_parameterExponent_eq]; exact hX _, fun j => by rw [toricBasis_unitExponent_eq, S.unitCoordinate_apply _ hw]; exact hF _ j.2⟩
  third_condition_strong := by
    have hsP : (Pi.single j0 1 : Fin C.dim → ℤ) ∈ C.exponentCone := fun j _ => by
      simp only [Pi.single_apply]; split_ifs <;> norm_num
    have hH := hI3 _ hsP
    rw [weight_single] at hH
    obtain ⟨hX, hF⟩ := S.parameterCoordinate_eq_zero_of_isUnit_monomial hA hH hU
    have hw := (properties_of_mem_positiveCone S.torusPoint hH).2.2
    have hd : ((N : ℤ) • Pi.single j0 1 - C.coordWeight j0 • κ) = N • Pi.single j0 1 - C.coordWeight j0 • κ := by
      rw [natCast_zsmul]
    by_cases hpos : 0 < sg * C.coordWeight j0
    · refine ⟨Pi.single j0 1, hsP, by rw [weight_single]; exact hpos, fun i => ?_, fun j => ?_⟩
      · rw [weight_single, toricBasis_parameterExponent_eq, hd]; exact hX _
      · rw [weight_single, toricBasis_unitExponent_eq, hd, S.unitCoordinate_apply _ hw]; exact hF _ j.2
    · have hnv : C.numPolynomialCoords ≤ (j0 : ℕ) := by
        rcases hj0 with h | h
        · exact absurd h.2 hpos
        · exact h
      have hω0 := hω hnv
      have hnP : -(Pi.single j0 1 : Fin C.dim → ℤ) ∈ C.exponentCone := fun j hj => by
        have : j ≠ j0 := fun h => by subst h; omega
        simp [Pi.single_apply, this]
      have hneg : ((N : ℤ) • -(Pi.single j0 1 : Fin C.dim → ℤ) - C.weight (-(Pi.single j0 1)) • κ) =
          -(N • Pi.single j0 1 - C.coordWeight j0 • κ) := by
        rw [weight_neg, weight_single, natCast_zsmul, smul_neg, neg_smul]; abel
      refine ⟨-(Pi.single j0 1), hnP, ?_, fun i => ?_, fun j => ?_⟩
      · rw [weight_neg, weight_single]
        rcases hsg with rfl | rfl
        · simp at hpos ⊢; omega
        · simp at hpos ⊢; omega
      · rw [hneg, toricBasis_parameterExponent_eq, map_neg, hX _, neg_zero]
      · rw [hneg, toricBasis_unitExponent_eq, map_neg, S.unitCoordinate_apply _ hw, hF _ j.2, neg_zero]

end Coordinates

end

end Desingularization.WeakFactorization.ToricCharts.InitialChart
