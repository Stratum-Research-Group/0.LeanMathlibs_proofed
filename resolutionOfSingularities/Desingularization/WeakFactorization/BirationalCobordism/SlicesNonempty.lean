import Desingularization.WeakFactorization.BirationalCobordism.UnitOffBoundary
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies

universe u

variable {k : Type u} [Field k]

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

private lemma top_mem_spec_of_isAffineChart {E : Type u} [Field E] [Algebra k E] {A : Subalgebra k E}
    (hA : _root_.Desingularization.LogRegularModels.IsAffineChart A) : (⊤ : Subalgebra k E) ∈ _root_.Desingularization.LogRegularModels.spec A := by
  refine ⟨⊥, Ideal.isPrime_bot, ?_⟩
  symm
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  rw [div_eq_mul_inv]
  refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ha)) (Algebra.subset_adjoin (Or.inr ⟨⟨b, hb⟩, ?_, rfl⟩))
  rw [Ideal.mem_bot]
  intro h
  exact hb0 (congrArg Subtype.val h)

private lemma top_mem_of_isNormalVariety {E : Type u} [Field E] [Algebra k E] {W : _root_.Desingularization.LogRegularModels.Model k E}
    (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) : (⊤ : Subalgebra k E) ∈ W := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, hs, hWs⟩, -⟩ := hW
  rw [hWs]
  exact Set.mem_biUnion hA (top_mem_spec_of_isAffineChart (hs A hA))

private lemma spanIn_top_eq_univ {E : Type u} [Field E] [Algebra k E] {S : Set E} {x : E} (hx : x ∈ S) (hx0 : x ≠ 0) :
    _root_.Desingularization.LogRegularModels.spanIn (⊤ : Subalgebra k E) S = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  unfold _root_.Desingularization.LogRegularModels.spanIn
  have h := Submodule.smul_mem (Submodule.span (⊤ : Subalgebra k E) S)
    (⟨y * x⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k E)) (Submodule.subset_span hx)
  rw [Subalgebra.smul_def] at h
  have e : y = ((⟨y * x⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k E)) : E) * x := by
    simp [hx0]
  rw [e]
  exact h

theorem top_liesOver_top (i : K →ₐ[k] L) : LiesOver i (⊤ : Subalgebra k L) (⊤ : Subalgebra k K) := by
  refine ⟨le_top, ?_⟩
  rintro x ⟨hx, hnu⟩
  refine ⟨Algebra.mem_top, fun hu => hnu ⟨hx, hu.2.1, ?_⟩⟩
  obtain ⟨y, -, rfl⟩ := Subalgebra.mem_map.1 hx
  exact Subalgebra.mem_map.2 ⟨y⁻¹, Algebra.mem_top, map_inv₀ i y⟩

theorem one_mem_ideal_top {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y J) : (1 : K) ∈ J ⊤ := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, hs, hWs⟩, -⟩ := hY
  have hsub : _root_.Desingularization.LogRegularModels.spec A ⊆ Y := by
    rw [hWs]
    exact Set.subset_biUnion_of_mem hA
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hJS⟩ := hJ A (hs A hA) hsub
  rw [hJS ⊤ (top_mem_spec_of_isAffineChart (hs A hA)), spanIn_top_eq_univ hfS hf0]
  trivial

theorem slicesNonempty : SlicesNonempty k F Y I a₀ b₀ J0 Jinf D := by
  intro hH a ha0 han
  have hz : F.gradingElement ≠ 0 := by
    intro h
    apply F.3
    rw [h]
    exact isAlgebraic_zero
  have key : ∀ c, c ≤ a₀ + b₀ + 1 →
      c ∈ weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) ⊤ := by
    intro c hc
    have h1 : (1 : K) ∈ interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c ⊤ :=
      ⟨one_mem_ideal_top Y hH.is_variety (hH.ideal_at_zero c), one_mem_ideal_top Y hH.is_variety (hH.ideal_at_infinity _)⟩
    refine ⟨hc, ⊤, top_mem_of_isNormalVariety hH.is_variety, top_liesOver_top F.embedding, 1, h1, one_ne_zero, ?_⟩
    rw [map_one, one_mul]
    unfold extendedIdeal
    rw [spanIn_top_eq_univ (x := F.gradingElement ^ c) ?_ (pow_ne_zero _ hz),
      spanIn_top_eq_univ (Set.mem_singleton _) (pow_ne_zero _ hz)]
    exact ⟨c, hc, ⊤, top_mem_of_isNormalVariety hH.is_variety, top_liesOver_top F.embedding, 1, h1, by simp⟩
  refine ⟨⊤, top_mem_of_isNormalVariety hH.is_variety_blowup, 0, key 0 (Nat.zero_le _), a₀ + b₀ + 1, key _ le_rfl, ?_, ?_⟩
  · simpa using ha0.le
  · push_cast
    exact han.le

end

end Desingularization.WeakFactorization.BirationalCobordism
