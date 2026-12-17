import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.NormalizeMonotone
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_dominated_of_mem_normalizedBlowup (hB : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}
    {R' : Subalgebra k K} (h : R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J) : ∃ R ∈ W, Desingularization.LogRegularModels.Dominates R' R ∧ BirationalAlgebra.IsLocalSubalgebra R' ∧ ∃ j ∈ J R, j ≠ 0 := by
  obtain ⟨R, hR, j, hj, hj0, A, -, hA, hd⟩ := h
  exact ⟨R, hR, hd, (hB.spec_iff.mp hA).1, j, hj, hj0⟩

lemma spanIn_pull {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.pullback W J R) = Desingularization.LogRegularModels.pullback W J R := by
  unfold Desingularization.LogRegularModels.pullback
  exact spanIn_spanIn_of_le le_rfl

lemma spanIn_union_eq_right_of_subset {R : Subalgebra k K} {X Y : Set K} (hY : Desingularization.LogRegularModels.spanIn R Y = Y) (hX : X ⊆ Y) :
    Desingularization.LogRegularModels.spanIn R (X ∪ Y) = Y := by
  apply Set.Subset.antisymm
  · have hYs : Y ⊆ Desingularization.LogRegularModels.spanIn R Y := subset_spanIn
    have h := spanIn_union_subset (R := R) (U := Y) (hX.trans hYs) hYs
    rw [hY] at h
    exact h
  · exact fun y hy => spanIn_mono Set.subset_union_right (subset_spanIn hy)

lemma spanIn_union_eq_left_of_subset {R : Subalgebra k K} {X Y : Set K} (hY : Desingularization.LogRegularModels.spanIn R Y = Y) (hX : X ⊆ Y) :
    Desingularization.LogRegularModels.spanIn R (Y ∪ X) = Y := by
  rw [Set.union_comm]
  exact spanIn_union_eq_right_of_subset hY hX

lemma spanIn_mulSet_eq_span_mul {R : Subalgebra k K} {I J : Set K} :
    Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b} =
      ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K) := by
  rw [Submodule.span_mul_span]
  unfold Desingularization.LogRegularModels.spanIn
  congr 2
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

lemma exists_spanIn_eq_singleton_of_mul_principal (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {I J : Set K} {g : K} (hg : g ≠ 0)
    (h : Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b} = Desingularization.LogRegularModels.spanIn R {g}) :
    ∃ a, a ≠ 0 ∧ Desingularization.LogRegularModels.spanIn R I = Desingularization.LogRegularModels.spanIn R {a} := by
  rw [spanIn_mulSet_eq_span_mul] at h
  have h' : (Submodule.span R I * Submodule.span R J : Submodule R K) = Submodule.span R {g} :=
    SetLike.coe_set_eq.mp h
  obtain ⟨a, ha, hI⟩ := hB.princ_factor hR hg h'
  exact ⟨a, ha, by unfold Desingularization.LogRegularModels.spanIn; rw [hI]⟩
end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma exists_pull_eq_spanIn_singleton_of_mem_wallQuotientOpen (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) {A : LocalizedFrame k} {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hs : Desingularization.LogRegularModels.IsCoherentIdeal A.space (wallQuotientIdeal A N M a b)) {R₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ wallQuotientOpen A N M a b) :
    ∃ f₀ g₀ : A.K, f₀ ≠ 0 ∧ g₀ ≠ 0 ∧ Desingularization.LogRegularModels.pullback A.space a R₀ = Desingularization.LogRegularModels.spanIn R₀ {f₀} ∧ Desingularization.LogRegularModels.pullback A.space b R₀ = Desingularization.LogRegularModels.spanIn R₀ {g₀} := by
  obtain ⟨hnbl, hab, hπ⟩ := hR₀
  obtain ⟨R, hR, hd, hl, j, hj, hj0⟩ := exists_dominated_of_mem_normalizedBlowup hB hnbl
  obtain ⟨-, -, hpr, -⟩ := hN.var A.F.var hs
  obtain ⟨t, ht⟩ := hpr R₀ hnbl
  have hex : ∃ R ∈ A.space, Desingularization.LogRegularModels.Dominates R₀ R := ⟨R, hR, hd⟩
  have hjp : j ∈ Desingularization.LogRegularModels.pullback A.space (wallQuotientIdeal A N M a b) R₀ := subset_spanIn ⟨R, hR, hd, hj⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [ht] at hjp
    obtain ⟨r, -, hr⟩ := mem_spanIn_singleton.mp hjp
    exact hj0 (by rw [hr, mul_zero])
  have e1 := (hI.pull_ops (I := addIdeal a b) (J := addIdeal a (mulIdeal (powIdeal A.uniformizerIdeal (N * M)) b)) A.F.var hl hex).1
  have e2 := (hI.pull_ops (I := a) (J := b) A.F.var hl hex).2.1
  have e3 := (hI.pull_ops (I := a) (J := mulIdeal (powIdeal A.uniformizerIdeal (N * M)) b) A.F.var hl hex).2.1
  have e4 := (hI.pull_ops (I := powIdeal A.uniformizerIdeal (N * M)) (J := b) A.F.var hl hex).1
  have e5 := (hI.pull_ops (I := A.uniformizerIdeal) (J := b) A.F.var hl hex).2.2 (N * M)
  have e6 : Desingularization.LogRegularModels.pullback A.space A.uniformizerIdeal R₀ = A.uniformizerIdeal R₀ :=
    hI.pull_pull A.F.var A.F.var (fun R' hR' => ⟨R', hR', dominates_refl R'⟩) hl hex
  have hP1 : Desingularization.LogRegularModels.pullback A.space (addIdeal a b) R₀ = Desingularization.LogRegularModels.pullback A.space b R₀ := by
    rw [e2]
    unfold addIdeal
    exact spanIn_union_eq_right_of_subset spanIn_pull hab
  have hmul : Desingularization.LogRegularModels.pullback A.space (mulIdeal (powIdeal A.uniformizerIdeal (N * M)) b) R₀ = mulIdeal (powIdeal A.uniformizerIdeal (N * M)) (Desingularization.LogRegularModels.pullback A.space b) R₀ := by
    rw [e4]
    unfold mulIdeal
    rw [e5]
    unfold powIdeal
    rw [e6]
  have hP2 : Desingularization.LogRegularModels.pullback A.space (addIdeal a (mulIdeal (powIdeal A.uniformizerIdeal (N * M)) b)) R₀ = Desingularization.LogRegularModels.pullback A.space a R₀ := by
    rw [e3]
    unfold addIdeal
    rw [hmul]
    exact spanIn_union_eq_left_of_subset spanIn_pull hπ
  have hs0 : Desingularization.LogRegularModels.pullback A.space (wallQuotientIdeal A N M a b) R₀ =
      Desingularization.LogRegularModels.spanIn R₀ {f | ∃ x ∈ Desingularization.LogRegularModels.pullback A.space b R₀, ∃ y ∈ Desingularization.LogRegularModels.pullback A.space a R₀, f = x * y} := by
    unfold wallQuotientIdeal
    rw [e1]
    change Desingularization.LogRegularModels.spanIn R₀ {f | ∃ x ∈ Desingularization.LogRegularModels.pullback A.space (addIdeal a b) R₀,
      ∃ y ∈ Desingularization.LogRegularModels.pullback A.space (addIdeal a (mulIdeal (powIdeal A.uniformizerIdeal (N * M)) b)) R₀, f = x * y} = _
    rw [hP1, hP2]
  rw [hs0] at ht
  obtain ⟨g₀, hg0, hgb⟩ := exists_spanIn_eq_singleton_of_mul_principal hB hl ht0 ht
  have ht' : Desingularization.LogRegularModels.spanIn R₀ {f | ∃ x ∈ Desingularization.LogRegularModels.pullback A.space a R₀, ∃ y ∈ Desingularization.LogRegularModels.pullback A.space b R₀, f = x * y} = Desingularization.LogRegularModels.spanIn R₀ {t} := by
    rw [← ht]
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨y, hy, x, hx, mul_comm x y⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨y, hy, x, hx, mul_comm x y⟩
  obtain ⟨f₀, hf0, hfa⟩ := exists_spanIn_eq_singleton_of_mul_principal hB hl ht0 ht'
  refine ⟨f₀, g₀, hf0, hg0, ?_, ?_⟩
  · rw [← hfa]
    exact spanIn_pull.symm
  · rw [← hgb]
    exact spanIn_pull.symm
end
end Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
