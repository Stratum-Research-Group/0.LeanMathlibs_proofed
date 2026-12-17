import Desingularization.WeakFactorization.ToricChartMonomials.MonomialExpressions
import Desingularization.Statements
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open IsLocalRing

namespace Desingularization.WeakFactorization.ToricChartMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)

def totalDegree (p : Fin X.dim → ℤ) : ℤ := ∑ i, T.coordShifted i p + ∑ j, T.unitShifted j p

theorem totalDegree_sub_parameterVector (p : Fin X.dim → ℤ) (i : Fin T.numCoords) : totalDegree T (p - T.exponentVectors (.inl i)) = totalDegree T p - 1 := by
  unfold totalDegree
  have h1 : ∀ i', T.coordShifted i' (p - T.exponentVectors (.inl i)) = T.coordShifted i' p - if i' = i then 1 else 0 := by
    intro i'
    rw [map_sub, parameterExponent_basisVector]
    simp only [Sum.inl.injEq]
  have h2 : ∀ j, T.unitShifted j (p - T.exponentVectors (.inl i)) = T.unitShifted j p := by
    intro j
    rw [map_sub, unitExponent_basisVector]
    simp
  simp only [h1, h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem totalDegree_sub_unitVector (p : Fin X.dim → ℤ) (j : T.UnitIndex) : totalDegree T (p - T.exponentVectors (.inr (.inl j))) = totalDegree T p - 1 := by
  unfold totalDegree
  have h1 : ∀ j', T.unitShifted j' (p - T.exponentVectors (.inr (.inl j))) = T.unitShifted j' p - if j' = j then 1 else 0 := by
    intro j'
    rw [map_sub, unitExponent_basisVector]
    simp only [Sum.inr.injEq, Sum.inl.injEq]
  have h2 : ∀ i, T.coordShifted i (p - T.exponentVectors (.inr (.inl j))) = T.coordShifted i p := by
    intro i
    rw [map_sub, parameterExponent_basisVector]
    simp
  simp only [h1, h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private theorem mem_ideal_span_of_coe_mem_span (Z : Set R) (m : R)
    (h : (m : K) ∈ Submodule.span R (Subtype.val '' Z)) : m ∈ Ideal.span Z := by
  have hZ : (Subtype.val '' Z : Set K) = (Algebra.linearMap R K) '' Z := rfl
  rw [hZ, Submodule.span_image] at h
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 h
  have hym : y = m := Subtype.ext hyx
  rw [← hym]
  exact hy

theorem exponent_pos_of_mem_span_coordinates (hC : GoodChart X) (A : Finset T.UnitIndex) (io : Option (Fin T.numCoords)) (p : Fin X.dim → ℤ) (hw : X.weight p = 0)
    (hx : ∀ i, 0 ≤ T.coordShifted i p) (hu : ∀ j, 0 ≤ T.unitShifted j p)
    (hmem : X.monomial p ∈ _root_.Desingularization.LogRegularModels.spanIn R (T.unit '' (A : Set _) ∪ Option.elim io ∅ (fun i => {T.coordinate i}))) :
    (∃ j ∈ A, 1 ≤ T.unitShifted j p) ∨ (∃ i, io = some i ∧ 1 ≤ T.coordShifted i p) := by
  obtain ⟨hreg, d, Y, hYc, hYu, hspan, hdim⟩ := exists_regular_parameters T hC
  have := hreg
  have hsp := hspan hreg
  obtain ⟨huR, hu0, huinv⟩ := (hC.2.2 N sg R D T).2.2.1 p hw
  by_contra hcon
  push Not at hcon
  obtain ⟨hcA, hcI⟩ := hcon
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin d),
      S = A.image (fun j => Sum.inr (Sum.inl j)) ∪ Option.elim io ∅ (fun i => {Sum.inl i}) := ⟨_, rfl⟩
  have hS1 : ∀ j ∈ A, (Sum.inr (Sum.inl j) : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin d) ∈ S := by
    intro j hj
    rw [hS, Finset.mem_union, Finset.mem_image]
    exact Or.inl ⟨j, hj, rfl⟩
  have hS2 : ∀ i, io = some i → (Sum.inl i : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin d) ∈ S := by
    intro i hi
    subst hi
    rw [hS, Finset.mem_union]
    exact Or.inr (by simp)
  have hS3 : ∀ t ∈ S, (∃ j ∈ A, t = Sum.inr (Sum.inl j)) ∨ (∃ i, io = some i ∧ t = Sum.inl i) := by
    intro t ht
    rw [hS, Finset.mem_union, Finset.mem_image] at ht
    rcases ht with ⟨j, hj, rfl⟩ | ht
    · exact Or.inl ⟨j, hj, rfl⟩
    · right
      cases io with
      | none => simp at ht
      | some i =>
        simp at ht
        exact ⟨i, rfl, ht⟩
  obtain ⟨P, hPdef⟩ : ∃ P : Ideal R, P = Ideal.span (Y '' (S : Set _)) := ⟨_, rfl⟩
  have hP : P.IsPrime := by
    rw [hPdef]
    exact RegularSystemOfParameters.isPrime_span_image Y hsp hdim S
  have := hP
  have hnot : ∀ t, t ∉ S → Y t ∉ P := by
    intro t ht
    have ht' : t ∉ (S : Set (Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin d)) := fun h => ht (Finset.mem_coe.1 h)
    have key := RegularSystemOfParameters.notMem_span_image_of_notMem Y hsp hdim
      (S : Set (Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin d)) t ht'
    rw [hPdef]
    exact key
  have hone : (1 : R) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hcoord0 : ∀ i, Sum.inl i ∈ S → (T.coordShifted i p).toNat = 0 := by
    intro i hi
    rcases hS3 _ hi with ⟨j, -, hj⟩ | ⟨i', hio, hi'⟩
    · exact absurd hj Sum.inl_ne_inr
    · have hii : i = i' := Sum.inl_injective hi'
      subst hii
      have h1 := hcI i hio
      have h2 := hx i
      omega
  have hunit0 : ∀ j, Sum.inr (Sum.inl j) ∈ S → (T.unitShifted j p).toNat = 0 := by
    intro j hj
    rcases hS3 _ hj with ⟨j', hj', he⟩ | ⟨i', -, he⟩
    · have hjj : j = j' := Sum.inl_injective (Sum.inr_injective he)
      subst hjj
      have h1 := hcA j hj'
      have h2 := hu j
      omega
    · exact absurd he Sum.inr_ne_inl
  have hA : (∏ i, Y (Sum.inl i) ^ (T.coordShifted i p).toNat) ∉ P := by
    intro h
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    by_cases hiS : Sum.inl i ∈ S
    · rw [hcoord0 i hiS, pow_zero] at hi
      exact hone hi
    · exact hnot _ hiS (hP.mem_of_pow_mem _ hi)
  have hB : (∏ j, Y (Sum.inr (Sum.inl j)) ^ (T.unitShifted j p).toNat) ∉ P := by
    intro h
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    by_cases hjS : Sum.inr (Sum.inl j) ∈ S
    · rw [hunit0 j hjS, pow_zero] at hj
      exact hone hj
    · exact hnot _ hjS (hP.mem_of_pow_mem _ hj)
  obtain ⟨ured, hured⟩ : ∃ r : R, (r : K) = X.monomial p /
      ((∏ i, T.coordinate i ^ (T.coordShifted i p)) * ∏ j, T.unit j ^ (T.unitShifted j p)) := ⟨⟨_, huR⟩, rfl⟩
  have h1 : ured * ⟨_, huinv⟩ = 1 := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, hured]
    exact mul_inv_cancel₀ hu0
  have hunit : IsUnit ured := by
    exact IsUnit.of_mul_eq_one _ h1
  have hU : ured ∉ P := fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h hunit)
  have hQne : (∏ i, T.coordinate i ^ (T.coordShifted i p)) * ∏ j, T.unit j ^ (T.unitShifted j p) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (monomial_ne_zero X _)
    · exact Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (monomial_ne_zero X _)
  have hQ : (∏ i, T.coordinate i ^ (T.coordShifted i p)) * ∏ j, T.unit j ^ (T.unitShifted j p)
      = (∏ i, T.coordinate i ^ (T.coordShifted i p).toNat) * ∏ j, T.unit j ^ (T.unitShifted j p).toNat := by
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hx i)]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hu j)]
  have hmK : ((ured * (∏ i, Y (Sum.inl i) ^ (T.coordShifted i p).toNat) *
      ∏ j, Y (Sum.inr (Sum.inl j)) ^ (T.unitShifted j p).toNat : R) : K) = X.monomial p := by
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hYc, hYu, hured]
    rw [mul_assoc, ← hQ]
    exact div_mul_cancel₀ _ hQne
  have hmP : (ured * (∏ i, Y (Sum.inl i) ^ (T.coordShifted i p).toNat) *
      ∏ j, Y (Sum.inr (Sum.inl j)) ^ (T.unitShifted j p).toNat) ∈ P := by
    rw [hPdef]
    apply mem_ideal_span_of_coe_mem_span
    rw [hmK]
    have hsub : (T.unit '' (A : Set _) ∪ Option.elim io ∅ (fun i => {T.coordinate i})) ⊆
        Subtype.val '' (Y '' (S : Set _)) := by
      intro x hx
      rcases hx with ⟨j, hj, rfl⟩ | hx
      · exact ⟨Y (Sum.inr (Sum.inl j)), ⟨_, hS1 j hj, rfl⟩, hYu j⟩
      · cases io with
        | none => simp at hx
        | some i =>
          have hx' : x = T.coordinate i := by simpa using hx
          subst hx'
          exact ⟨Y (Sum.inl i), ⟨_, hS2 i rfl, rfl⟩, hYc i⟩
    exact Submodule.span_mono hsub hmem
  rcases hP.mem_or_mem hmP with h | h
  · rcases hP.mem_or_mem h with h' | h'
    · exact hU h'
    · exact hA h'
  · exact hB h

end Desingularization.WeakFactorization.ToricChartMonomials
