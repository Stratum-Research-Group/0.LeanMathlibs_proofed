import Desingularization.WeakFactorization.WallCharts.FromData.MonomialExpansions
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.FromData
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization Desingularization.WeakFactorization.WallCharts
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {F : GradedExtension k K L} {Wd : Wall F Y I} {R0 : Subalgebra k K}
variable [Desingularization.PerfectBaseField k] {o : OrbitPoint F Wd R0} (cd : OrbitChartData F Wd R0 o)

omit [Desingularization.PerfectBaseField k] in
theorem chartWeight_single_mul (j : Fin cd.numCoords) (e : ℤ) : chartWeight cd (Pi.single j e) = cd.weights j * e := by
  classical
  unfold chartWeight
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

omit [Desingularization.PerfectBaseField k] in
theorem sign_mul_self_eq_natAbs (a : ℤ) : Int.sign a * a = (a.natAbs : ℤ) := by
  rw [Int.natCast_natAbs]
  rcases lt_trichotomy a 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h]
    ring
  · subst h
    simp
  · rw [Int.sign_eq_one_of_pos h, abs_of_pos h]
    ring

theorem exists_tail_le_of_one_extra (h : cd.numCoords = cd.numNonunitCoords + 1) (l : ℤ) : ∃ K, tailSpan cd K l ≤ nonunitIdeal o • Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l := by
  classical
  have hμ := Desingularization.SemistableReduction.BallFamilies.WeightGrading.ne_zero_of_transcendental F.embedding F.gradingElement F.transcendental
  set j0 : Fin cd.numCoords := ⟨cd.numNonunitCoords, by omega⟩ with hj0
  set M := (cd.weights j0).natAbs with hMdef
  have hM : 0 < M := Int.natAbs_pos.2 (cd.weights_ne_zero_of_le j0 (le_refl _))
  obtain ⟨c, hc⟩ := Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.hasMuWeight_zpow F.embedding hμ (cd.hasWeight_coordGenerators j0) (Int.sign (cd.weights j0))
  have hu : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (F.gradingElement ^ M * F.embedding c) := by
    have e : F.gradingElement ^ M * F.embedding c = (cd.coordGenerators j0 : L) ^ Int.sign (cd.weights j0) := by
      rw [hc, sign_mul_self_eq_natAbs, zpow_natCast]
      ring
    rw [e]
    exact isUnit_zpow (cd.isUnitIn_coordGenerators j0 (le_refl _)) _
  refine ⟨cd.numCoords * M + 1, ?_⟩
  rw [tailSpan, Submodule.span_le]
  rintro z ⟨α, hα0, hαN, b, hb, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, M ≤ α j := by
    by_contra hc'
    push Not at hc'
    have : ∑ j, α j ≤ ∑ _j : Fin cd.numCoords, M := Finset.sum_le_sum fun j _ => (hc' j).le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have hjv : (j : ℕ) < cd.numNonunitCoords := by
    by_contra hc'
    have := hα0 j (by omega)
    omega
  set β : Fin cd.numCoords → ℕ := α - Pi.single j M with hβ
  have hαβ : α = β + Pi.single j M := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [hβ]
      omega
    · simp [hβ, hi]
  have hcast : (fun i => (α i : ℤ)) = (fun i => (β i : ℤ)) + Pi.single j (M : ℤ) := by
    funext i
    rw [hαβ]
    by_cases hi : i = j
    · subst hi
      simp
    · simp [hi]
  have e : (generatorMonomial cd.coordGenerators (fun i => (α i : ℤ)) : L) * b
      = (cd.coordGenerators j : L) ^ M * ((generatorMonomial cd.coordGenerators (fun i => (β i : ℤ)) : L) * b) := by
    rw [hcast, generatorMonomial_add, Units.val_mul, unit_monomial_coe (m := Pi.single j (M : ℤ))]
    rw [Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp only [Pi.single_eq_same, zpow_natCast]
    ring
  have hβP : (fun i => (β i : ℤ)) ∈ positiveExponents cd := fun i _ => by positivity
  have hb' : (generatorMonomial cd.coordGenerators (fun i => (β i : ℤ)) : L) * b ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra (l - M * cd.weights j) := by
    refine ⟨o.localAlgebra.mul_mem (unit_monomial_mem cd _ hβP) hb.1, ?_⟩
    have := Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.hasMuWeight_mul F.embedding hμ (unit_monomial_weight cd (fun i => (β i : ℤ))) hb.2
    convert this using 1
    rw [hcast, chartWeight_add, chartWeight_single_mul]
    ring
  have := Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.pow_mul_mem_nonUnitsIdeal_smul_weightSubmodule (base_field_axioms k) (isLocal o) le_rfl F.transcendental hM hu (cd.coordGenerators_mem j) (cd.not_isUnitIn_coordGenerators j hjv) (cd.hasWeight_coordGenerators j) hb'
  rw [show l - M * cd.weights j + M * cd.weights j = l by ring] at this
  rw [SetLike.mem_coe, e]
  exact this

theorem exists_tail_le_of_no_extra (h : cd.numCoords = cd.numNonunitCoords) (l : ℤ) : ∃ K, tailSpan cd K l ≤ nonunitIdeal o • Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l := by
  classical
  obtain ⟨Tf, wt, hT, hexp⟩ := exists_monomial_expansion o
  have hU0 : ∀ t ∈ Tf, _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra t → wt t = 0 := by
    intro t ht hU
    obtain ⟨m, hm0, hmw⟩ := cd.exists_weight_combination_of_isUnitIn t (wt t) hU (hT t ht).2
    rw [← hmw]
    exact Finset.sum_eq_zero fun j _ => by rw [hm0 j (by omega)]; ring
  let a : Fin cd.numCoords ⊕ Tf → L := Sum.elim (fun j => (cd.coordGenerators j : L)) (fun t => (t : L))
  let w : Fin cd.numCoords ⊕ Tf → ℤ := Sum.elim cd.weights (fun t => wt t)
  let N : Finset (Fin cd.numCoords ⊕ Tf) := Finset.univ.filter
    (fun x => Sum.elim (fun _ : Fin cd.numCoords => True) (fun t : Tf => ¬ _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (t : L)) x)
  let W : ℕ := ∑ x, (w x).natAbs
  refine ⟨Fintype.card (Fin cd.numCoords ⊕ Tf) * W * (W + 1) + l.natAbs + 1, ?_⟩
  rw [tailSpan, Submodule.span_le]
  rintro z ⟨α, -, hαN, b, hb, rfl⟩
  have h1 := Submodule.mem_map_of_mem
    (f := LinearMap.mulLeft (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) (generatorMonomial cd.coordGenerators (fun j => (α j : ℤ)) : L)) (hexp _ b hb)
  rw [Submodule.map_span] at h1
  refine SetLike.le_def.1 (Submodule.span_le.2 ?_) h1
  rintro _ ⟨p, ⟨β, hβw, rfl⟩, rfl⟩
  show (generatorMonomial cd.coordGenerators (fun j => (α j : ℤ)) : L) * monomialOf Tf β ∈ nonunitIdeal o • Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l
  have e : (generatorMonomial cd.coordGenerators (fun j => (α j : ℤ)) : L) * monomialOf Tf β = ∏ x, a x ^ (Sum.elim α β x) := by
    rw [Fintype.prod_sum_type, unit_monomial_natCast]
    rfl
  rw [e]
  refine prod_pow_mem_of_large_degree (base_field_axioms k) (isLocal o) F.embedding F.transcendental a w N ?_ ?_ ?_ ?_ W ?_ _ ?_ ?_
  · rintro (j | t)
    · exact cd.coordGenerators_mem j
    · exact chart_le o (hT t t.2).1
  · rintro (j | t)
    · exact cd.hasWeight_coordGenerators j
    · exact (hT t t.2).2
  · rintro (j | t) hx
    · exact cd.not_isUnitIn_coordGenerators j (by omega)
    · simpa [N, a] using hx
  · rintro (j | t) hx
    · simp [N] at hx
    · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inr, not_not] at hx
      simp only [w, Sum.elim_inr]
      exact hU0 t t.2 hx
  · intro x
    rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun x => (w x).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  · have hsub : Finset.univ.map Function.Embedding.inl ⊆ N := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hx
      simp [N]
    have h2 := Finset.sum_le_sum_of_subset (f := Sum.elim α β) hsub
    rw [Finset.sum_map] at h2
    have h3 : N.card ≤ Fintype.card (Fin cd.numCoords ⊕ Tf) := Finset.card_le_univ N
    have h4 : N.card * W * (W + 1) ≤ Fintype.card (Fin cd.numCoords ⊕ Tf) * W * (W + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
    simp only [Function.Embedding.inl_apply, Sum.elim_inl] at h2
    omega
  · rw [Fintype.sum_sum_type]
    simp only [w, Sum.elim_inl, Sum.elim_inr]
    rw [hβw]
    simp only [chartWeight]
    rw [show ∑ j, (α j : ℤ) * cd.weights j = ∑ j, cd.weights j * (α j : ℤ) from
      Finset.sum_congr rfl fun j _ => mul_comm _ _]
    ring

theorem weight_space_le_chartSpan (l : ℤ) : Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l ≤ chartSpanAtWeight cd l := by
  obtain ⟨K, hK⟩ : ∃ K, tailSpan cd K l ≤ nonunitIdeal o • Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l := by
    rcases Nat.lt_or_ge cd.numNonunitCoords cd.numCoords with h | h
    · exact exists_tail_le_of_one_extra cd (by have := cd.numCoords_le_succ; omega) l
    · exact exists_tail_le_of_no_extra cd (by have := cd.numNonunitCoords_le; omega) l
  have h2 : Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l ≤ chartSpanAtWeight cd l ⊔ nonunitIdeal o • Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l :=
    (weight_space_le_tail cd K l).trans (sup_le le_sup_left (sup_le le_sup_right (hK.trans le_sup_right)))
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (weight_space_fg o l)
    (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.nonUnitsIdeal_le_jacobson (i := F.embedding) (base_field_axioms k) (isLocal o)) h2

end Desingularization.WeakFactorization.WallCharts.FromData
