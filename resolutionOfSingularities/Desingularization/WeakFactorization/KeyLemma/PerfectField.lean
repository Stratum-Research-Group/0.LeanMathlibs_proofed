import Desingularization.WeakFactorization.KeyLemma.CoordinateSet
import Desingularization.WeakFactorization.ToricChartMonomials.GeneratorExponents
import Desingularization.Statements
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open IsLocalRing

namespace Desingularization.WeakFactorization.KeyLemma
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity Desingularization.WeakFactorization.ToricChartMonomials

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

theorem monomial_nsmul (X : ToricChart k K) (n : ℕ) (v : Fin X.dim → ℤ) : X.monomial (n • v) = X.monomial v ^ n := by
  simp only [ToricChart.monomial, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem monomial_sum (X : ToricChart k K) {ι : Type*} (s : Finset ι) (f : ι → Fin X.dim → ℤ) :
    X.monomial (∑ i ∈ s, f i) = ∏ i ∈ s, X.monomial (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ToricChart.monomial]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, monomial_add, ih]

theorem weight_nsmul (X : ToricChart k K) (n : ℕ) (v : Fin X.dim → ℤ) : X.weight (n • v) = n • X.weight v := by
  simp only [ToricChart.weight, map_nsmul]

theorem weight_sum (X : ToricChart k K) {ι : Type*} (s : Finset ι) (f : ι → Fin X.dim → ℤ) :
    X.weight (∑ i ∈ s, f i) = ∑ i ∈ s, X.weight (f i) := by
  simp only [ToricChart.weight, map_sum]

theorem one_le_sum_coordinates (T : ToricChartData X N sg R D) (A : Finset T.UnitIndex) (io : Option (Fin T.numCoords)) (q : Fin X.dim → ℤ)
    (hx : ∀ i, 0 ≤ T.coordShifted i q) (hu : ∀ j, 0 ≤ T.unitShifted j q)
    (h : (∃ j ∈ A, 1 ≤ T.unitShifted j q) ∨ (∃ i, io = some i ∧ 1 ≤ T.coordShifted i q)) :
    1 ≤ ∑ t ∈ ((A.map ⟨fun j => .inr (.inl j), fun _ _ h => by simpa using h⟩) ∪
      Option.elim io ∅ (fun i => {.inl i}) : Finset (Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra)), T.coefficients t q := by
  classical
  have hnn : ∀ t ∈ ((A.map ⟨fun j => .inr (.inl j), fun _ _ h => by simpa using h⟩) ∪
      Option.elim io ∅ (fun i => {.inl i}) : Finset (Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra)),
      0 ≤ T.coefficients t q := by
    intro t ht
    rcases t with i | j | e
    · exact hx i
    · exact hu j
    · exfalso
      rcases Finset.mem_union.1 ht with h | h
      · obtain ⟨j, -, he⟩ := Finset.mem_map.1 h
        cases he
      · cases io <;> simp at h
  rcases h with ⟨j, hjA, hj⟩ | ⟨i, hio, hi⟩
  · refine le_trans hj (Finset.single_le_sum hnn ?_)
    exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ hjA)
  · subst hio
    refine le_trans hi (Finset.single_le_sum hnn ?_)
    exact Finset.mem_union_right _ (by simp)

private theorem kl_spanIn_subset {S : Set K} (h : S ⊆ (R : Set K)) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ (R : Set K) := by
  intro x hx
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem r.2 hx

private theorem kl_coord_vec (T : ToricChartData X N sg R D) (b : Fin T.numCoords → ℕ) (i : Fin T.numCoords) :
    T.coordShifted i (∑ i', b i' • T.exponentVectors (.inl i')) = (b i : ℤ) := by
  simp only [map_sum, map_nsmul, parameterExponent_basisVector]
  simp

private theorem kl_unit_vec (T : ToricChartData X N sg R D) (b : Fin T.numCoords → ℕ) (j : T.UnitIndex) :
    T.unitShifted j (∑ i', b i' • T.exponentVectors (.inl i')) = 0 := by
  simp only [map_sum, map_nsmul, unitExponent_basisVector]
  simp

private theorem kl_coord_unitVec (T : ToricChartData X N sg R D) (i : Fin T.numCoords) (j : T.UnitIndex) :
    T.coordShifted i (T.exponentVectors (.inr (.inl j))) = 0 := by
  simp [parameterExponent_basisVector]

private theorem kl_unit_unitVec (T : ToricChartData X N sg R D) (j' j : T.UnitIndex) :
    T.unitShifted j' (T.exponentVectors (.inr (.inl j))) = if j' = j then 1 else 0 := by
  simp [unitExponent_basisVector]

private theorem kl_coord_coordVec (T : ToricChartData X N sg R D) (i' i : Fin T.numCoords) :
    T.coordShifted i' (T.exponentVectors (.inl i)) = if i' = i then 1 else 0 := by
  simp [parameterExponent_basisVector]

private theorem kl_weight_vec (T : ToricChartData X N sg R D) (b : Fin T.numCoords → ℕ) :
    X.weight (∑ i', b i' • T.exponentVectors (.inl i')) = 0 := by
  rw [weight_sum]
  simp only [weight_nsmul, weight_basisVector, smul_zero, Finset.sum_const_zero]

private theorem kl_monomial_vec (T : ToricChartData X N sg R D) (b : Fin T.numCoords → ℕ) :
    X.monomial (∑ i', b i' • T.exponentVectors (.inl i')) = ∏ i, T.coordinate i ^ b i := by
  rw [monomial_sum]
  simp only [monomial_nsmul]
  rfl

private theorem kl_gens_props (T : ToricChartData X N sg R D) (A : Finset T.UnitIndex) (io : Option (Fin T.numCoords))
    (G : Set (Fin T.numCoords → ℕ)) (g : Fin X.dim → ℤ)
    (hg : ∃ b ∈ G, (∃ j ∈ A, g = T.exponentVectors (.inr (.inl j)) + ∑ i', b i' • T.exponentVectors (.inl i')) ∨
        (∃ i, io = some i ∧ g = T.exponentVectors (.inl i) + ∑ i', b i' • T.exponentVectors (.inl i'))) :
    X.weight g = 0 ∧ X.monomial g ∈ R := by
  have hprod : ∀ b : Fin T.numCoords → ℕ, (∏ i, T.coordinate i ^ b i) ∈ R := fun b =>
    Subalgebra.prod_mem R fun i _ => Subalgebra.pow_mem R (show _ ∈ R ∧ _ from T.coordinate_nonunit i).1 _
  obtain ⟨b, -, ⟨j, -, rfl⟩ | ⟨i, -, rfl⟩⟩ := hg
  · refine ⟨by rw [weight_add, weight_basisVector, kl_weight_vec, add_zero], ?_⟩
    rw [monomial_add, kl_monomial_vec]
    exact R.mul_mem (show _ ∈ R ∧ _ from T.unit_nonzero j).1 (hprod b)
  · refine ⟨by rw [weight_add, weight_basisVector, kl_weight_vec, add_zero], ?_⟩
    rw [monomial_add, kl_monomial_vec]
    exact R.mul_mem (show _ ∈ R ∧ _ from T.coordinate_nonunit i).1 (hprod b)

private theorem kl_mem_span_gens (T : ToricChartData X N sg R D) (A : Finset T.UnitIndex) (io : Option (Fin T.numCoords))
    (G : Set (Fin T.numCoords → ℕ)) (y : K)
    (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn R
      {f | ∃ g ∈ _root_.Desingularization.LogRegularModels.spanIn R (T.unit '' ↑A ∪ io.elim ∅ fun i => {T.coordinate i}),
        ∃ a ∈ G, f = g * ∏ i, T.coordinate i ^ a i}) :
    y ∈ _root_.Desingularization.LogRegularModels.spanIn R (X.monomial ''
      {g | ∃ b ∈ G, (∃ j ∈ A, g = T.exponentVectors (.inr (.inl j)) + ∑ i', b i' • T.exponentVectors (.inl i')) ∨
        (∃ i, io = some i ∧ g = T.exponentVectors (.inl i) + ∑ i', b i' • T.exponentVectors (.inl i'))}) := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hy ⊢
  refine (Submodule.span_le.mpr ?_) hy
  rintro f ⟨g, hg, a, ha, rfl⟩
  induction hg using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rcases hx with ⟨j, hj, rfl⟩ | hx
    · refine ⟨_, ⟨a, ha, Or.inl ⟨j, hj, rfl⟩⟩, ?_⟩
      rw [monomial_add, kl_monomial_vec]
      rfl
    · cases io with
      | none => simp at hx
      | some i =>
        simp only [Option.elim, Set.mem_singleton_iff] at hx
        subst hx
        refine ⟨_, ⟨a, ha, Or.inr ⟨i, rfl, rfl⟩⟩, ?_⟩
        rw [monomial_add, kl_monomial_vec]
        rfl
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

theorem key_lemma_of_perfect_field (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.KeyConditionOfPresentationCenter k := by
  classical
  unfold Desingularization.WeakFactorization.ToricTowers.KeyConditionOfPresentationCenter
  intro K _ _ X N sg R D C T cf Λ S w A io G hC _ _ _ _ hG hAG hCI hCR
  unfold Desingularization.WeakFactorization.ToricTowers.KeyCondition
  intro j hjTc m hm hwm
  have hjA : j ∈ A := by
    rcases Finset.mem_union.1 hjTc with h | h
    · obtain ⟨j', hj', he⟩ := Finset.mem_map.1 h
      cases he
      exact hj'
    · cases io <;> simp at h
  set p := m - variableExponent X (j : Fin X.dim) with hp
  have hvar : ∀ j' : T.UnitIndex, IsVariableCoordinate X j' := fun j' => T.finite_index j' j'.2
  have hmc : ∀ t : Fin X.dim, (t : ℕ) < X.numPolynomialCoords → 0 ≤ m t := hm
  have hm' : ∀ j' : T.UnitIndex, 0 ≤ m j' := fun j' => hmc j' (show _ ∧ _ from hvar j').2
  have hwp : X.weight p = 0 := by rw [hp, weight_sub, hwm, sub_self]
  have hpx : ∀ i, 0 ≤ T.coordShifted i p := fun i => T.second_condition i j (hvar j) m hm hwm
  have hpu : ∀ j' : T.UnitIndex, T.unitShifted j' p = m j' - if j' = j then 1 else 0 := by
    intro j'
    rw [T.unit_exponent j' p hwp, hp]
    by_cases h : j' = j
    · subst h
      simp [variableExponent]
    · have h' : (j' : Fin X.dim) ≠ j := fun e => h (Subtype.ext e)
      simp [variableExponent, h', h]
  obtain ⟨a0, ha0⟩ := hG
  have hex : ∃ n : ℕ, ∃ b ∈ G, io.elim 0 (fun i => b i) = n := ⟨_, a0, ha0, rfl⟩
  obtain ⟨a, haG, haφ⟩ := Nat.find_spec hex
  have hmin : ∀ b ∈ G, ∀ i, io = some i → a i ≤ b i := by
    intro b hb i hi
    have h1 := Nat.find_min' hex ⟨b, hb, rfl⟩
    rw [← haφ] at h1
    subst hi
    simpa using h1
  rw [hCR] at hCI
  obtain ⟨Fs, hFs⟩ : ∃ Fs : Set (Fin X.dim → ℤ), Fs = {f | ∃ m ∈ X.exponentCone, X.weight m ∈ S ∧
      f = m + cf.coefficient (w - X.weight m) - cf.coefficient w} := ⟨_, rfl⟩
  obtain ⟨Gs, hGs⟩ : ∃ Gs : Set (Fin X.dim → ℤ), Gs = {g | ∃ b ∈ G,
      (∃ j ∈ A, g = T.exponentVectors (.inr (.inl j)) + ∑ i', b i' • T.exponentVectors (.inl i')) ∨
      (∃ i, io = some i ∧ g = T.exponentVectors (.inl i) + ∑ i', b i' • T.exponentVectors (.inl i'))} := ⟨_, rfl⟩
  have hCIeq : coefficientIdeal X cf.coefficient S w R =
      _root_.Desingularization.LogRegularModels.spanIn R (X.monomial '' Fs) := by
    rw [hFs]; rfl
  have hGsub : ∀ y, y ∈ coefficientIdeal X cf.coefficient S w R →
      y ∈ _root_.Desingularization.LogRegularModels.spanIn R (X.monomial '' Gs) := by
    intro y hy
    rw [hGs]
    exact kl_mem_span_gens T A io G y (hCI hy)
  have hGsw : ∀ g ∈ Gs, X.weight g = 0 := by
    rw [hGs]; exact fun g hg => (kl_gens_props T A io G g hg).1
  have hGsR : ∀ g ∈ Gs, X.monomial g ∈ R := by
    rw [hGs]; exact fun g hg => (kl_gens_props T A io G g hg).2
  have hbigR : ∀ y ∈ _root_.Desingularization.LogRegularModels.spanIn R (X.monomial '' Gs), y ∈ R :=
    fun y hy => kl_spanIn_subset (by rintro _ ⟨g, hg, rfl⟩; exact hGsR g hg) hy
  have hFw : ∀ f ∈ Fs, X.weight f = 0 := by
    rw [hFs]
    rintro f ⟨m', -, -, rfl⟩
    rw [weight_sub, weight_add, cf.weight, cf.weight]
    ring
  have hFCI : ∀ f ∈ Fs, X.monomial f ∈ coefficientIdeal X cf.coefficient S w R := fun f hf => by
    rw [hCIeq]
    exact Submodule.subset_span (Set.mem_image_of_mem _ hf)
  have hFR : ∀ f ∈ Fs, X.monomial f ∈ R := fun f hf => hbigR _ (hGsub _ (hFCI f hf))
  have hx0 : ∀ i, T.coordShifted i (T.exponentVectors (.inr (.inl j)) + ∑ i', a i' • T.exponentVectors (.inl i')) = a i := by
    intro i; rw [map_add, kl_coord_unitVec, kl_coord_vec, zero_add]
  have hu0 : ∀ j', T.unitShifted j' (T.exponentVectors (.inr (.inl j)) + ∑ i', a i' • T.exponentVectors (.inl i')) =
      if j' = j then 1 else 0 := by
    intro j'; rw [map_add, kl_unit_unitVec, kl_unit_vec, add_zero]
  have hw0 : X.weight (T.exponentVectors (.inr (.inl j)) + ∑ i', a i' • T.exponentVectors (.inl i')) = 0 := by
    rw [weight_add, weight_basisVector, kl_weight_vec, add_zero]
  have hq0 : X.monomial (T.exponentVectors (.inr (.inl j)) + ∑ i', a i' • T.exponentVectors (.inl i')) ∈
      _root_.Desingularization.LogRegularModels.spanIn R (X.monomial '' Fs) := by
    have h := hAG j hjA a haG
    rw [hCIeq] at h
    rw [monomial_add, kl_monomial_vec, mul_comm]
    exact h
  obtain ⟨f0, hf0F, hf0x, hf0u⟩ := exists_generator_le_of_mem_span T hC _ hw0
    (fun i => by rw [hx0]; positivity) (fun j' => by rw [hu0]; split_ifs <;> norm_num) Fs hFw hFR hq0
  have hf0w : X.weight f0 = 0 := hFw f0 hf0F
  obtain ⟨hf0nx, hf0nu⟩ := exponents_nonneg_of_monomial_mem T hC f0 hf0w (hFR f0 hf0F)
  have h1 : 1 ≤ T.unitShifted j f0 := by
    obtain ⟨g, hgG, hgx, hgu⟩ := exists_generator_le_of_mem_span T hC f0 hf0w hf0nx hf0nu Gs hGsw hGsR
      (hGsub _ (hFCI f0 hf0F))
    rw [hGs] at hgG
    obtain ⟨b, hbG, ⟨j', hj'A, rfl⟩ | ⟨i, hio, rfl⟩⟩ := hgG
    · have e1 := hgu j'
      have e2 := hf0u j'
      rw [hu0] at e2
      rw [map_add, kl_unit_unitVec, kl_unit_vec, if_pos rfl, add_zero] at e1
      by_cases h : j' = j
      · rw [h] at e1; exact e1
      · rw [if_neg h] at e2; omega
    · exfalso
      have e1 := hgx i
      have e2 := hf0x i
      rw [hx0] at e2
      rw [map_add, kl_coord_coordVec, kl_coord_vec, if_pos rfl] at e1
      have e3 := hmin b hbG i hio
      omega
  rw [hFs] at hf0F
  obtain ⟨m0, hm0, hm0S, hf0eq⟩ := hf0F
  have hf0j : T.unitShifted j f0 = m0 j := by
    rw [T.unit_exponent j f0 hf0w, hf0eq]
    simp only [Pi.sub_apply, Pi.add_apply, cf.marked (w - X.weight m0) j j.2, cf.marked w j j.2, add_zero, sub_zero]
  have hm0j : 1 ≤ m0 j := hf0j ▸ h1
  have hm0c : ∀ t : Fin X.dim, (t : ℕ) < X.numPolynomialCoords → 0 ≤ m0 t := hm0
  have hm1 : m0 + p ∈ X.exponentCone := by
    show ∀ t : Fin X.dim, (t : ℕ) < X.numPolynomialCoords → 0 ≤ (m0 + p) t
    intro t ht
    simp only [hp, Pi.add_apply, Pi.sub_apply, variableExponent, Pi.single_apply]
    split_ifs with h
    · rw [h]; have := hm' j; omega
    · have := hm0c t ht; have := hmc t ht; omega
  have hwm1 : X.weight (m0 + p) = X.weight m0 := by rw [weight_add, hwp, add_zero]
  have hf1F : f0 + p ∈ Fs := by
    rw [hFs]
    refine ⟨m0 + p, hm1, by rw [hwm1]; exact hm0S, ?_⟩
    rw [hwm1, hf0eq]
    abel
  have hf1w := hFw _ hf1F
  obtain ⟨hf1nx, hf1nu⟩ := exponents_nonneg_of_monomial_mem T hC _ hf1w (hFR _ hf1F)
  obtain ⟨g1, hg1G, hg1x, hg1u⟩ := exists_generator_le_of_mem_span T hC _ hf1w hf1nx hf1nu Gs hGsw hGsR
    (hGsub _ (hFCI _ hf1F))
  have hdisj : (∃ j' ∈ A, 1 ≤ T.unitShifted j' (p + T.exponentVectors (.inr (.inl j)))) ∨
      (∃ i, io = some i ∧ 1 ≤ T.coordShifted i (p + T.exponentVectors (.inr (.inl j)))) := by
    rw [hGs] at hg1G
    obtain ⟨b, hbG, ⟨j', hj'A, rfl⟩ | ⟨i, hio, rfl⟩⟩ := hg1G
    · left
      refine ⟨j', hj'A, ?_⟩
      have e1 := hg1u j'
      have e2 := hf0u j'
      rw [hu0] at e2
      rw [map_add, kl_unit_unitVec, kl_unit_vec, if_pos rfl, add_zero, map_add] at e1
      rw [map_add, kl_unit_unitVec]
      split_ifs at e2 ⊢ <;> omega
    · right
      refine ⟨i, hio, ?_⟩
      have e1 := hg1x i
      have e2 := hf0x i
      rw [hx0] at e2
      rw [map_add, kl_coord_coordVec, kl_coord_vec, if_pos rfl, map_add] at e1
      rw [map_add, kl_coord_unitVec, add_zero]
      have e3 := hmin b hbG i hio
      omega
  have hqx : ∀ i, 0 ≤ T.coordShifted i (p + T.exponentVectors (.inr (.inl j))) := by
    intro i; rw [map_add, kl_coord_unitVec, add_zero]; exact hpx i
  have hqu : ∀ j', 0 ≤ T.unitShifted j' (p + T.exponentVectors (.inr (.inl j))) := by
    intro j'; rw [map_add, kl_unit_unitVec, hpu]; have := hm' j'; split_ifs <;> omega
  have key := one_le_sum_coordinates T A io _ hqx hqu hdisj
  simp only [map_add, Finset.sum_add_distrib, T.dual, Finset.sum_ite_eq'] at key
  split_ifs at key with hmem
  · linarith
  · exact absurd hjTc hmem

end Desingularization.WeakFactorization.KeyLemma
