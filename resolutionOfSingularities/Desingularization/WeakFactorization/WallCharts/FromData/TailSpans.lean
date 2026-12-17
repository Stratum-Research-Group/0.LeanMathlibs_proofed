import Desingularization.WeakFactorization.WallCharts.FromData.ChartWeights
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
variable [Desingularization.PerfectBaseField k]

noncomputable abbrev nonunitIdeal (o : OrbitPoint F Wd R0) : Ideal (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) := Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.nonUnitsIdeal (i := F.embedding) (base_field_axioms k) (isLocal o)

variable {o : OrbitPoint F Wd R0} (cd : OrbitChartData F Wd R0 o)

def firstOrderSpan (l : ℤ) : Submodule (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) L :=
  Submodule.span (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) {z | ∃ j : Fin cd.numCoords, (j : ℕ) < cd.numNonunitCoords ∧
    ∃ b ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra (l - cd.weights j), z = (cd.coordGenerators j : L) * b}

theorem invariant_coordinate_mem_nonunitIdeal (j : Fin cd.numResidueCoords) (h : F.embedding (cd.residueCoords j) ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) :
    (⟨F.embedding (cd.residueCoords j), h⟩ : Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) ∈ nonunitIdeal o := by
  show F.embedding (cd.residueCoords j) ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra
  exact embedding_mem_nonunits o (cd.residueCoords_mem_nonunits j)

omit [Desingularization.PerfectBaseField k] in
private lemma tailSpans_mu_ne_zero (F : GradedExtension k K L) : F.gradingElement ≠ 0 := fun h =>
  F.transcendental (by rw [h]; exact isAlgebraic_zero)

omit [Desingularization.PerfectBaseField k] in
private lemma tailSpans_hasMuWeight_inv {w : ℤ} {s : L}
    (hs : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w s) :
    Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (-w) s⁻¹ := by
  obtain ⟨d, rfl⟩ := hs
  exact ⟨d⁻¹, by rw [mul_inv, map_inv₀, zpow_neg]⟩

omit [Desingularization.PerfectBaseField k] in
private lemma tailSpans_weight_of_mul {w l : ℤ} {a s : L} (hs0 : s ≠ 0)
    (hs : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w s)
    (hz : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement l (a * s)) :
    Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (l - w) a := by
  have h := hasMuWeight_mul F.embedding (tailSpans_mu_ne_zero F) hz (tailSpans_hasMuWeight_inv hs)
  rw [mul_assoc, mul_inv_cancel₀ hs0, mul_one, ← sub_eq_add_neg] at h
  exact h

theorem mem_sup_firstOrderSpan {l : ℤ} {x : L} (hx : x ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l) :
    x ∈ chartSpanAtWeight cd l ⊔ (nonunitIdeal o • Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l ⊔ firstOrderSpan cd l) := by
  have hμ := tailSpans_mu_ne_zero F
  have hx' : x ∈ o.localAlgebra ∧ Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement l x := hx
  obtain ⟨hxA, hxw⟩ := hx'
  by_cases hu : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra x
  · obtain ⟨m, hm0, hmw⟩ := cd.exists_weight_combination_of_isUnitIn x l hu hxw
    have hmpos : m ∈ positiveExponents cd := fun j hj => by rw [hm0 j hj]
    have hnpos : -m ∈ positiveExponents cd := fun j hj => by simp [hm0 j hj]
    have hcw : chartWeight cd m = l := hmw
    have hinv : ((generatorMonomial cd.coordGenerators (-m) : Lˣ) : L) =
        ((generatorMonomial cd.coordGenerators m : Lˣ) : L)⁻¹ := by
      rw [unit_monomial_coe, unit_monomial_coe, ← Finset.prod_inv_distrib]
      simp [zpow_neg]
    have hyA : x * ((generatorMonomial cd.coordGenerators m : Lˣ) : L)⁻¹ ∈ o.localAlgebra :=
      o.localAlgebra.mul_mem hxA (hinv ▸ unit_monomial_mem cd (-m) hnpos)
    have hyw : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement 0
        (x * ((generatorMonomial cd.coordGenerators m : Lˣ) : L)⁻¹) := by
      have h := hasMuWeight_mul F.embedding hμ hxw (hinv ▸ unit_monomial_weight cd (-m))
      rwa [chartWeight_neg, hcw, add_neg_cancel] at h
    have hy0 := mem_invariants_of_weight_zero o hyA hyw
    apply Submodule.mem_sup_left
    have hxe : x = (⟨_, hy0⟩ : Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) • ((generatorMonomial cd.coordGenerators m : Lˣ) : L) := by
      rw [Subalgebra.smul_def]
      simp
    rw [hxe]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hmpos, hcw, rfl⟩)
  · have hxn : x ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra := ⟨hxA, hu⟩
    rw [cd.nonunits_eq_span] at hxn
    have key := Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.mem_span_weightZeroSubalgebra_of_mem_span
      (base_field_axioms k) (base_field_grading k) F.transcendental F.adjoin_eq_top o.chartAlgebra_invariant
      o.localAlgebra_mem_spec ?_ hxw hxn
    · apply Submodule.mem_sup_right
      refine Submodule.span_le.mpr ?_ key
      rintro z ⟨s, hs, a, haA, -, hzw, rfl⟩
      rcases hs with ⟨j, hj, rfl⟩ | ⟨t, rfl⟩
      · apply Submodule.mem_sup_right
        have haw := tailSpans_weight_of_mul (Units.ne_zero _) (cd.hasWeight_coordGenerators j) hzw
        exact Submodule.subset_span ⟨j, hj, a, (show a ∈ o.localAlgebra ∧ _ from ⟨haA, haw⟩), mul_comm _ _⟩
      · apply Submodule.mem_sup_left
        by_cases h0 : F.embedding (cd.residueCoords t) = 0
        · simp [h0]
        · have haw := tailSpans_weight_of_mul (w := 0) h0 ⟨cd.residueCoords t, by simp⟩ hzw
          rw [sub_zero] at haw
          have hr0 := embedding_mem_invariants o (cd.residueCoords_mem_nonunits t).1
          have h := Submodule.smul_mem_smul (invariant_coordinate_mem_nonunitIdeal cd t hr0)
            (show a ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l from ⟨haA, haw⟩)
          rw [Subalgebra.smul_def] at h
          simpa [mul_comm] using h
    · rintro f (⟨j, -, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨_, cd.hasWeight_coordGenerators j⟩
      · exact ⟨0, cd.residueCoords t, by simp⟩

def tailSpan (N : ℕ) (l : ℤ) : Submodule (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) L :=
  Submodule.span (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) {z | ∃ α : Fin cd.numCoords → ℕ, (∀ j : Fin cd.numCoords, cd.numNonunitCoords ≤ (j : ℕ) → α j = 0) ∧
    N ≤ ∑ j, α j ∧ ∃ b ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra (l - chartWeight cd (fun j => (α j : ℤ))),
      z = (generatorMonomial cd.coordGenerators (fun j => (α j : ℤ)) : L) * b}

omit [Desingularization.PerfectBaseField k] in
theorem natCast_add_single (α : Fin cd.numCoords → ℕ) (j : Fin cd.numCoords) :
    (fun i => (((α + Pi.single j 1 : Fin cd.numCoords → ℕ) i : ℕ) : ℤ)) = (fun i => (α i : ℤ)) + Pi.single j 1 := by
  funext i
  simp only [Pi.add_apply, Nat.cast_add]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

omit [Desingularization.PerfectBaseField k] in
private lemma tailSpans_monomial_add (m m' : Fin cd.numCoords → ℤ) :
    ((generatorMonomial cd.coordGenerators (m + m') : Lˣ) : L) =
      (generatorMonomial cd.coordGenerators m : L) * (generatorMonomial cd.coordGenerators m' : L) := by
  rw [unit_monomial_coe, unit_monomial_coe, unit_monomial_coe, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => zpow_add₀ (Units.ne_zero _) _ _

theorem tailSpan_le_succ (N : ℕ) (l : ℤ) : tailSpan cd N l ≤ chartSpanAtWeight cd l ⊔ (nonunitIdeal o • Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l ⊔ tailSpan cd (N + 1) l) := by
  have hμ := tailSpans_mu_ne_zero F
  rw [tailSpan, Submodule.span_le]
  rintro z ⟨α, hα0, hN, b, hb, rfl⟩
  have hαpos : (fun j => (α j : ℤ)) ∈ positiveExponents cd := fun j _ => Nat.cast_nonneg _
  have htA := unit_monomial_mem cd _ hαpos
  have htw := unit_monomial_weight cd (fun j => (α j : ℤ))
  have hb' := mem_sup_firstOrderSpan cd hb
  show b ∈ Submodule.comap (LinearMap.mulLeft (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra)
    ((generatorMonomial cd.coordGenerators (fun j => (α j : ℤ)) : Lˣ) : L))
    (chartSpanAtWeight cd l ⊔ (nonunitIdeal o • Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l ⊔ tailSpan cd (N + 1) l))
  refine (show chartSpanAtWeight cd (l - chartWeight cd (fun j => (α j : ℤ))) ⊔ (nonunitIdeal o • Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra (l - chartWeight cd (fun j => (α j : ℤ))) ⊔ firstOrderSpan cd (l - chartWeight cd (fun j => (α j : ℤ)))) ≤ Submodule.comap (LinearMap.mulLeft (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra)
    ((generatorMonomial cd.coordGenerators (fun j => (α j : ℤ)) : Lˣ) : L))
    (chartSpanAtWeight cd l ⊔ (nonunitIdeal o • Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l ⊔ tailSpan cd (N + 1) l)) from ?_) hb'
  refine sup_le ?_ (sup_le ?_ ?_)
  · rw [chartSpanAtWeight, Submodule.span_le]
    rintro y ⟨m, hm, hmw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, ← tailSpans_monomial_add]
    apply Submodule.mem_sup_left
    refine Submodule.subset_span ⟨_, fun j hj => add_nonneg (Nat.cast_nonneg _) (hm j hj), ?_, rfl⟩
    rw [show (fun j => (α j : ℤ) + m j) = (fun j => (α j : ℤ)) + m from rfl, chartWeight_add, hmw]
    ring
  · refine Submodule.smul_le.mpr fun r hr n hn => ?_
    rw [Submodule.mem_comap, map_smul, LinearMap.mulLeft_apply]
    apply Submodule.mem_sup_right
    apply Submodule.mem_sup_left
    have hn' : n ∈ o.localAlgebra ∧ _ := hn
    have hw := hasMuWeight_mul F.embedding hμ htw hn'.2
    rw [add_sub_cancel] at hw
    exact Submodule.smul_mem_smul hr (show _ ∈ o.localAlgebra ∧ _ from ⟨o.localAlgebra.mul_mem htA hn'.1, hw⟩)
  · rw [firstOrderSpan, Submodule.span_le]
    rintro y ⟨j, hj, b', hb'', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    apply Submodule.mem_sup_right
    apply Submodule.mem_sup_right
    refine Submodule.subset_span ⟨α + Pi.single j 1, ?_, ?_, b', ?_, ?_⟩
    · intro i hi
      have hij : i ≠ j := by
        rintro rfl
        omega
      simp [hα0 i hi, Pi.single_eq_of_ne hij]
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      simp
      omega
    · rw [natCast_add_single, chartWeight_add, chartWeight_single, ← sub_sub]
      exact hb''
    · rw [natCast_add_single, tailSpans_monomial_add, unit_monomial_single]
      ring

theorem weight_space_le_tail (N : ℕ) (l : ℤ) : Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l ≤ chartSpanAtWeight cd l ⊔ (nonunitIdeal o • Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l ⊔ tailSpan cd N l) := by
  induction N with
  | zero =>
    intro x hx
    apply Submodule.mem_sup_right
    apply Submodule.mem_sup_right
    refine Submodule.subset_span ⟨0, fun _ _ => rfl, Nat.zero_le _, x, ?_, ?_⟩
    · simpa [chartWeight] using hx
    · rw [unit_monomial_natCast]
      simp
  | succ n ih =>
    exact ih.trans (sup_le le_sup_left (sup_le (le_sup_left.trans le_sup_right) (tailSpan_le_succ cd n l)))

end Desingularization.WeakFactorization.WallCharts.FromData
