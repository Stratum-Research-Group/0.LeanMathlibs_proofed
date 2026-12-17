import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizationMonotone
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma exists_of_mem_normalizedBlowup (hB : SpecLocalizationProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K}
    {R' : Subalgebra vk.integer K} (h : R' ∈ normalizedBlowup W J) : ∃ R ∈ W, Dominates R' R ∧ CommutativeAlgebra.IsLocalSubalgebra R' ∧ ∃ j ∈ J R, j ≠ 0 := by
  obtain ⟨R, hR, j, hj, hj0, A, -, hA, hd⟩ := h
  exact ⟨R, hR, hd, (hB.spec_iff.mp hA).1, j, hj, hj0⟩

lemma span_pullback {W : ModelSpace vk K} {J : IdealSheaf vk K} {R : Subalgebra vk.integer K} : span R (pullback W J R) = pullback W J R := by
  unfold pullback
  exact span_span_of_le le_rfl

lemma span_union_eq_right_of_subset {R : Subalgebra vk.integer K} {X Y : Set K} (hY : span R Y = Y) (hX : X ⊆ Y) :
    span R (X ∪ Y) = Y := by
  apply Set.Subset.antisymm
  · have hYs : Y ⊆ span R Y := subset_span
    have h := span_union_subset (R := R) (U := Y) (hX.trans hYs) hYs
    rw [hY] at h
    exact h
  · exact fun y hy => span_mono Set.subset_union_right (subset_span hy)

lemma span_union_eq_left_of_subset {R : Subalgebra vk.integer K} {X Y : Set K} (hY : span R Y = Y) (hX : X ⊆ Y) :
    span R (Y ∪ X) = Y := by
  rw [Set.union_comm]
  exact span_union_eq_right_of_subset hY hX

lemma span_products_eq_span_mul {R : Subalgebra vk.integer K} {I J : Set K} :
    span R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b} =
      ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K) := by
  rw [Submodule.span_mul_span]
  unfold span
  congr 2
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

lemma exists_span_eq_singleton_of_span_products_eq (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {I J : Set K} {g : K} (hg : g ≠ 0)
    (h : span R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b} = span R {g}) :
    ∃ a, a ≠ 0 ∧ span R I = span R {a} := by
  rw [span_products_eq_span_mul] at h
  have h' : (Submodule.span R I * Submodule.span R J : Submodule R K) = Submodule.span R {g} :=
    SetLike.coe_set_eq.mp h
  obtain ⟨a, ha, hI⟩ := hB.princ_factor hR hg h'
  exact ⟨a, ha, by unfold span; rw [hI]⟩
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma exists_pullback_eq_span_singleton_of_mem_wallQuotientOpen (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) {A : LocalizedFrame vk} {N M : ℕ} {a b : IdealSheaf vk A.K}
    (hs : IsCoherentIdealSheaf A.variety (wallQuotientIdeal A N M a b)) {R₀ : Subalgebra vk.integer A.K} (hR₀ : R₀ ∈ wallQuotientOpen A N M a b) :
    ∃ f₀ g₀ : A.K, f₀ ≠ 0 ∧ g₀ ≠ 0 ∧ pullback A.variety a R₀ = span R₀ {f₀} ∧ pullback A.variety b R₀ = span R₀ {g₀} := by
  obtain ⟨hnbl, hab, hπ⟩ := hR₀
  obtain ⟨R, hR, hd, hl, j, hj, hj0⟩ := exists_of_mem_normalizedBlowup hB hnbl
  obtain ⟨-, -, hpr, -⟩ := hN.var A.F.var hs
  obtain ⟨t, ht⟩ := hpr R₀ hnbl
  have hex : ∃ R ∈ A.variety, Dominates R₀ R := ⟨R, hR, hd⟩
  have hjp : j ∈ pullback A.variety (wallQuotientIdeal A N M a b) R₀ := subset_span ⟨R, hR, hd, hj⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [ht] at hjp
    obtain ⟨r, -, hr⟩ := mem_span_singleton.mp hjp
    exact hj0 (by rw [hr, mul_zero])
  have e1 := (hI.pull_ops (I := idealAdd a b) (J := idealAdd a (idealMul (idealPow A.boundaryIdeal (N * M)) b)) A.F.var hl hex).1
  have e2 := (hI.pull_ops (I := a) (J := b) A.F.var hl hex).2.1
  have e3 := (hI.pull_ops (I := a) (J := idealMul (idealPow A.boundaryIdeal (N * M)) b) A.F.var hl hex).2.1
  have e4 := (hI.pull_ops (I := idealPow A.boundaryIdeal (N * M)) (J := b) A.F.var hl hex).1
  have e5 := (hI.pull_ops (I := A.boundaryIdeal) (J := b) A.F.var hl hex).2.2 (N * M)
  have e6 : pullback A.variety A.boundaryIdeal R₀ = A.boundaryIdeal R₀ :=
    hI.pull_pull A.F.var A.F.var (fun R' hR' => ⟨R', hR', dominates_refl R'⟩) hl hex
  have hP1 : pullback A.variety (idealAdd a b) R₀ = pullback A.variety b R₀ := by
    rw [e2]
    unfold idealAdd
    exact span_union_eq_right_of_subset span_pullback hab
  have hmul : pullback A.variety (idealMul (idealPow A.boundaryIdeal (N * M)) b) R₀ = idealMul (idealPow A.boundaryIdeal (N * M)) (pullback A.variety b) R₀ := by
    rw [e4]
    unfold idealMul
    rw [e5]
    unfold idealPow
    rw [e6]
  have hP2 : pullback A.variety (idealAdd a (idealMul (idealPow A.boundaryIdeal (N * M)) b)) R₀ = pullback A.variety a R₀ := by
    rw [e3]
    unfold idealAdd
    rw [hmul]
    exact span_union_eq_left_of_subset span_pullback hπ
  have hs0 : pullback A.variety (wallQuotientIdeal A N M a b) R₀ =
      span R₀ {f | ∃ x ∈ pullback A.variety b R₀, ∃ y ∈ pullback A.variety a R₀, f = x * y} := by
    unfold wallQuotientIdeal
    rw [e1]
    change span R₀ {f | ∃ x ∈ pullback A.variety (idealAdd a b) R₀,
      ∃ y ∈ pullback A.variety (idealAdd a (idealMul (idealPow A.boundaryIdeal (N * M)) b)) R₀, f = x * y} = _
    rw [hP1, hP2]
  rw [hs0] at ht
  obtain ⟨g₀, hg0, hgb⟩ := exists_span_eq_singleton_of_span_products_eq hB hl ht0 ht
  have ht' : span R₀ {f | ∃ x ∈ pullback A.variety a R₀, ∃ y ∈ pullback A.variety b R₀, f = x * y} = span R₀ {t} := by
    rw [← ht]
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨y, hy, x, hx, mul_comm x y⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨y, hy, x, hx, mul_comm x y⟩
  obtain ⟨f₀, hf0, hfa⟩ := exists_span_eq_singleton_of_span_products_eq hB hl ht0 ht'
  refine ⟨f₀, g₀, hf0, hg0, ?_, ?_⟩
  · rw [← hfa]
    exact span_pullback.symm
  · rw [← hgb]
    exact span_pullback.symm
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
