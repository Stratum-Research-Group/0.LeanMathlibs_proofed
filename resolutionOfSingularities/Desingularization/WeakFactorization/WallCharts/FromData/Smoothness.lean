import Desingularization.WeakFactorization.WallCharts.FromData.WallIdeals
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
theorem exists_positive_variable {m : Fin cd.numCoords → ℤ} (hm : m ∈ positiveExponents cd) (h0 : chartWeight cd m = 0) (hne : m ≠ 0) :
    ∃ j : Fin cd.numCoords, (j : ℕ) < cd.numNonunitCoords ∧ 0 < m j := by
  by_contra hcon
  push Not at hcon
  apply hne
  have hzero : ∀ j : Fin cd.numCoords, (j : ℕ) < cd.numNonunitCoords → m j = 0 := fun j hj =>
    le_antisymm (hcon j hj) (hm j hj)
  have hsucc := cd.numCoords_le_succ
  by_cases hlt : cd.numNonunitCoords < cd.numCoords
  · set j0 : Fin cd.numCoords := ⟨cd.numNonunitCoords, hlt⟩ with hj0
    have hrest : ∀ j : Fin cd.numCoords, j ≠ j0 → m j = 0 := by
      intro j hj
      apply hzero
      have h1 : (j : ℕ) ≠ cd.numNonunitCoords := fun h => hj (Fin.ext h)
      have h2 := j.isLt
      omega
    have hw : chartWeight cd m = cd.weights j0 * m j0 := by
      unfold chartWeight
      exact Finset.sum_eq_single j0 (fun j _ hj => by rw [hrest j hj, mul_zero]) (by simp)
    have hm0 : m j0 = 0 := by
      rw [hw] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (cd.weights_ne_zero_of_le j0 le_rfl)
      · exact h
    funext j
    by_cases hj : j = j0
    · rw [hj, hm0]; rfl
    · rw [hrest j hj]; rfl
  · funext j
    have h2 := j.isLt
    rw [hzero j (by omega)]
    rfl

private theorem unit_monomial_coe_add {n : ℕ} (g : Fin n → Lˣ) (a b : Fin n → ℤ) :
    (generatorMonomial g (a + b) : L) = (generatorMonomial g a : L) * generatorMonomial g b := by
  simp only [unit_monomial_coe, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (g i).ne_zero _ _

theorem unit_monomial_not_isUnit {m : Fin cd.numCoords → ℤ} (hm : m ∈ positiveExponents cd) {j : Fin cd.numCoords} (hj : (j : ℕ) < cd.numNonunitCoords) (hmj : 0 < m j) :
    ¬ _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (generatorMonomial cd.coordGenerators m : L) := by
  intro hu
  have hm' : m - Pi.single j 1 ∈ positiveExponents cd := by
    intro i hi
    by_cases hij : i = j
    · subst hij
      simp only [Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp only [Pi.sub_apply, Pi.single_apply, hij, if_false, sub_zero]
      exact hm i hi
  have hsplit := unit_monomial_coe_add cd.coordGenerators (Pi.single j 1) (m - Pi.single j 1)
  have e : Pi.single j 1 + (m - Pi.single j 1) = m := by abel
  rw [e, unit_monomial_single] at hsplit
  refine cd.not_isUnitIn_coordGenerators j hj ⟨cd.coordGenerators_mem j, (cd.coordGenerators j).ne_zero, ?_⟩
  have hmem := unit_monomial_mem cd _ hm'
  have hinv : ((cd.coordGenerators j : L))⁻¹ =
      (generatorMonomial cd.coordGenerators m : L)⁻¹ * (generatorMonomial cd.coordGenerators (m - Pi.single j 1) : L) := by
    rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one]
  rw [hinv]
  exact Subalgebra.mul_mem _ hu.2.2 hmem

theorem chart_smoothAt : cd.chart.IsSmoothAt R0 := by
  classical
  have hb := base_field_axioms k
  have hG := gradingProperties_of_subalgebraSpectrumProperties k hb
  obtain ⟨⟨s, -, -, hs, hW⟩, -⟩ := Wd.isVariety_space
  have hR0 : R0 ∈ Wd.space := mem_walls o
  rw [hW, Set.mem_iUnion₂] at hR0
  obtain ⟨A0, hA0s, hR0A0⟩ := hR0
  have hmono : ∀ m : Fin cd.numCoords → ℤ, chartWeight cd m = 0 →
      F.embedding (cd.chart.monomial m) = (generatorMonomial cd.coordGenerators m : L) := by
    intro m hm
    have h := embedding_monomial_eq cd m
    rwa [hm, zpow_zero, mul_one] at h
  have hmemR0 : ∀ m ∈ cd.chart.exponentCone, cd.chart.weight m = 0 → cd.chart.monomial m ∈ R0 := by
    intro m hm hw
    apply mem_of_embedding_mem o
    rw [hmono m hw]
    exact unit_monomial_mem cd m hm
  obtain ⟨m1, -, hw1⟩ := exists_positive_exponent_of_weight cd 1
  have hdim : 1 ≤ cd.numCoords := by
    by_contra h
    have h0 : chartWeight cd m1 = 0 := by
      unfold chartWeight
      exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
    rw [hw1] at h0
    exact one_ne_zero h0
  refine smoothnessCriterion k cd.chart R0 A0 cd.numResidueCoords cd.residueCoords (hs A0 hA0s) hR0A0 hmemR0
    (fun j => (cd.residueCoords_mem_nonunits j).1) ?_ ?_ ⟨m1, hw1⟩ ?_
  · apply Set.Subset.antisymm
    · intro x hx
      have hX : F.embedding x ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra :=
        embedding_mem_nonunits o hx
      rw [cd.nonunits_eq_span] at hX
      have hhom : ∀ f ∈ ({f | ∃ j : Fin cd.numCoords, (j : ℕ) < cd.numNonunitCoords ∧ f = (cd.coordGenerators j : L)} ∪
          Set.range fun j => F.embedding (cd.residueCoords j)), IsMuHomogeneous F.embedding F.gradingElement f := by
        rintro f (⟨j, -, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨_, cd.hasWeight_coordGenerators j⟩
        · exact ⟨0, cd.residueCoords j, by simp⟩
      have hx0 : HasMuWeight F.embedding F.gradingElement 0 (F.embedding x) := ⟨x, by simp⟩
      have h1 := mem_span_weightZeroSubalgebra_of_mem_span hb hG F.transcendental F.adjoin_eq_top
        o.chartAlgebra_invariant o.localAlgebra_mem_spec hhom hx0 hX
      have h2 := (Submodule.span_le (p := Submodule.span (weightZeroSubalgebra F.embedding o.localAlgebra)
        (F.embedding '' ({f | ∃ m ∈ cd.chart.exponentCone, cd.chart.weight m = 0 ∧ m ≠ 0 ∧ f = cd.chart.monomial m} ∪
          Set.range cd.residueCoords)))).mpr ?_ h1
      · obtain ⟨g, hg, hxg⟩ := exists_mem_span_of_mem_span o (l := 0) (by
          rintro _ ⟨y, hy, rfl⟩
          exact ⟨y, hy, by simp⟩) h2
        have hxg' : x = g := embedding_cancel F (l := 0) (by simpa using hxg)
        rw [hxg']
        exact hg
      · rintro z ⟨s, hs, a, ha, -, ⟨gz, hgz⟩, rfl⟩
        rcases hs with ⟨j, hj, rfl⟩ | ⟨i, rfl⟩
        · obtain ⟨h, hh⟩ := cd.hasWeight_coordGenerators j
          have haw : a ∈ weightSubmodule F.embedding F.gradingElement o.localAlgebra (-cd.weights j) := by
            refine ⟨ha, gz * h⁻¹, ?_⟩
            have hag : a = (a * (cd.coordGenerators j : L)) * (cd.coordGenerators j : L)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), mul_one]
            rw [hag, hgz, hh, map_mul, map_inv₀, zpow_zero, mul_one, zpow_neg, mul_inv]
            ring
          have hspan := weight_space_le_chartSpan cd (-cd.weights j) haw
          unfold chartSpanAtWeight at hspan
          clear haw hgz ha
          induction hspan using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨m, hm, hmw, rfl⟩ := hy
            have hmj : 0 ≤ m j := hm j hj
            obtain ⟨m', hm'⟩ : ∃ m' : Fin cd.numCoords → ℤ, m' = m + Pi.single j 1 := ⟨_, rfl⟩
            have hcone : m' ∈ positiveExponents cd := by
              intro i hi
              have := hm i hi
              rw [hm']
              simp only [Pi.add_apply, Pi.single_apply]
              split_ifs <;> omega
            have hw0 : chartWeight cd m' = 0 := by
              rw [hm', chartWeight_add, chartWeight_single, hmw, neg_add_cancel]
            have hne : m' ≠ 0 := by
              intro h0
              have := congrFun h0 j
              rw [hm'] at this
              simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at this
              omega
            have heq : (generatorMonomial cd.coordGenerators m : L) * (cd.coordGenerators j : L) =
                F.embedding (cd.chart.monomial m') := by
              rw [hmono m' hw0, hm', unit_monomial_coe_add, unit_monomial_single]
            rw [heq]
            exact Submodule.subset_span ⟨_, Or.inl ⟨m', hcone, hw0, hne, rfl⟩, rfl⟩
          | zero => rw [zero_mul]; exact Submodule.zero_mem _
          | add y y' _ _ hy hy' => rw [add_mul]; exact Submodule.add_mem _ hy hy'
          | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy
        · beta_reduce
          by_cases hv : cd.residueCoords i = 0
          · rw [hv, map_zero, mul_zero]
            exact Submodule.zero_mem _
          · have haW : a ∈ weightZeroSubalgebra F.embedding o.localAlgebra := by
              refine mem_invariants_of_weight_zero o ha ⟨gz * (cd.residueCoords i)⁻¹, ?_⟩
              have hEv : F.embedding (cd.residueCoords i) ≠ 0 := (map_ne_zero F.embedding).mpr hv
              have hag : a = (a * F.embedding (cd.residueCoords i)) * (F.embedding (cd.residueCoords i))⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hEv, mul_one]
              rw [hag, hgz, map_mul, map_inv₀]
              simp
            have hmem : F.embedding (cd.residueCoords i) ∈ Submodule.span (weightZeroSubalgebra F.embedding o.localAlgebra)
                (F.embedding '' ({f | ∃ m ∈ cd.chart.exponentCone, cd.chart.weight m = 0 ∧ m ≠ 0 ∧ f = cd.chart.monomial m} ∪
                  Set.range cd.residueCoords)) :=
              Submodule.subset_span ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩
            exact Submodule.smul_mem _ (⟨a, haW⟩ : weightZeroSubalgebra F.embedding o.localAlgebra) hmem
    · intro x hx
      have key : ∀ y ∈ Submodule.span R0 ({f | ∃ m ∈ cd.chart.exponentCone, cd.chart.weight m = 0 ∧ m ≠ 0 ∧ f = cd.chart.monomial m} ∪
          Set.range cd.residueCoords), y ∈ R0 ∧ F.embedding y ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨m, hm, hw, hne, rfl⟩ | ⟨i, rfl⟩
          · refine ⟨hmemR0 m hm hw, ?_, ?_⟩
            · rw [hmono m hw]
              exact unit_monomial_mem cd m hm
            · rw [hmono m hw]
              obtain ⟨j, hj, hmj⟩ := exists_positive_variable cd hm hw hne
              exact unit_monomial_not_isUnit cd hm hj hmj
          · exact ⟨(cd.residueCoords_mem_nonunits i).1, embedding_mem_nonunits o (cd.residueCoords_mem_nonunits i)⟩
        | zero =>
          refine ⟨Subalgebra.zero_mem _, ?_⟩
          rw [map_zero]
          exact zero_mem_nonUnits _
        | add y y' _ _ hy hy' =>
          refine ⟨Subalgebra.add_mem _ hy.1 hy'.1, ?_⟩
          rw [map_add]
          exact add_mem_nonUnits hb (isLocal o) hy.2 hy'.2
        | smul c y _ hy =>
          refine ⟨?_, ?_⟩
          · rw [Subalgebra.smul_def, smul_eq_mul]
            exact Subalgebra.mul_mem _ c.2 hy.1
          · rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
            exact Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.mul_mem_nonUnits hb (isLocal o)
              (embedding_mem o c.2) hy.2
      obtain ⟨hxR, hxN⟩ := key x hx
      exact ⟨hxR, fun hu => hxN.2 (isUnit_embedding o hu)⟩
  · choose mm hmm hwm using fun i : Fin cd.numCoords => exists_positive_exponent_of_weight cd (-cd.weights i)
    have hsumw : ∀ f : Fin cd.numCoords → Fin cd.numCoords → ℤ, chartWeight cd (∑ i, f i) = ∑ i, chartWeight cd (f i) := by
      intro f
      unfold chartWeight
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have hsingle : ∀ i j : Fin cd.numCoords, 0 ≤ (Pi.single i (1 : ℤ) : Fin cd.numCoords → ℤ) j := by
      intro i j
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    show ∃ a ∈ positiveExponents cd, chartWeight cd a = 0 ∧ ∀ i : Fin cd.numCoords, (i : ℕ) < cd.numNonunitCoords → 0 < a i
    refine ⟨∑ i, (Pi.single i 1 + mm i), ?_, ?_, ?_⟩
    · intro j hj
      simp only [Finset.sum_apply, Pi.add_apply]
      exact Finset.sum_nonneg fun i _ => add_nonneg (hsingle i j) (hmm i j hj)
    · rw [hsumw]
      exact Finset.sum_eq_zero fun i _ => by rw [chartWeight_add, chartWeight_single, hwm i, add_neg_cancel]
    · intro j hj
      simp only [Finset.sum_apply, Pi.add_apply]
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin cd.numCoords)), 0 ≤ (Pi.single i (1 : ℤ) : Fin cd.numCoords → ℤ) j + mm i j :=
        fun i _ => add_nonneg (hsingle i j) (hmm i j hj)
      calc (0 : ℤ) < (Pi.single j (1 : ℤ) : Fin cd.numCoords → ℤ) j + mm j j := by
            rw [Pi.single_eq_same]
            linarith [hmm j j hj]
        _ ≤ ∑ i, ((Pi.single i (1 : ℤ) : Fin cd.numCoords → ℤ) j + mm i j) := Finset.single_le_sum hnn (Finset.mem_univ j)
  · intro d W h1 h2
    have h := cd.trdeg_add_one_eq d W h1 h2
    have e : cd.numCoords + cd.numResidueCoords + d = (cd.numCoords - 1 + cd.numResidueCoords + d) + 1 := by omega
    rw [e, Nat.cast_add, Nat.cast_one] at h
    exact (Cardinal.add_right_inj_of_lt_aleph0 Cardinal.one_lt_aleph0).mp h

end Desingularization.WeakFactorization.WallCharts.FromData
