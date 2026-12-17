import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.StalkSubalgebraLocalization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

namespace SectionsSubalgebra
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨V, hV, hxV⟩

def IsFinitelyGeneratedOnAffines (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop := ∀ {U : S.Opens} (_ : IsAffineOpen U) (hη : genericPoint S ∈ U),
  ∃ T : Set K, T.Finite ∧ T ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη ∧ (∃ f ∈ T, f ≠ 0) ∧ ∀ x ∈ U, J (M.stalkSubalgebra x) = Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) T

theorem exists_finite_generators_of_isFinitelyGeneratedOnAffines (J : Desingularization.LogRegularModels.IdealSheaf k K) (hJ : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsFinitelyGeneratedOnAffines M J) {U : S.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint S ∈ U) : ∃ T : Set K, T.Finite ∧ T ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη ∧ (∃ f ∈ T, f ≠ 0) ∧
      ∀ x ∈ U, J (M.stalkSubalgebra x) = Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) T := hJ hU hη

theorem mem_span_preimage_of_mem_span {U : S.Opens} (hη : genericPoint S ∈ U) {T : Set K} (hT : T ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) {a : Γ(S, U)}
    (h : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη a ∈ Submodule.span (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) T) : a ∈ Ideal.span (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη ⁻¹' T) := by
  have key : ∀ w ∈ Submodule.span (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) T,
      ∃ b ∈ Ideal.span (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη ⁻¹' T), Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη b = w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨b, hb⟩ := hT ht
      exact ⟨b, Ideal.subset_span (show Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη b ∈ T from hb ▸ ht), hb⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add w₁ w₂ _ _ h₁ h₂ =>
      obtain ⟨b₁, m₁, e₁⟩ := h₁
      obtain ⟨b₂, m₂, e₂⟩ := h₂
      exact ⟨b₁ + b₂, add_mem m₁ m₂, by rw [map_add, e₁, e₂]⟩
    | smul r w _ ih =>
      obtain ⟨b, m, e⟩ := ih
      obtain ⟨c, hc⟩ := r.2
      exact ⟨c * b, Ideal.mul_mem_left _ _ m, by rw [map_mul, hc, e, Subalgebra.smul_def, smul_eq_mul]⟩
  obtain ⟨b, hb, e⟩ := key _ h
  rwa [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_injective M U hη e] at hb

variable (J : Desingularization.LogRegularModels.IdealSheaf k K)

def IsSpanAtPoints : Prop := ∀ x : S, ∃ T : Set K, J (M.stalkSubalgebra x) = Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) T

theorem mul_mem_of_isSpanAtPoints {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsSpanAtPoints M J) (x : S) {r w : K} (hr : r ∈ M.stalkSubalgebra x) (hw : w ∈ J (M.stalkSubalgebra x)) :
    r * w ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT] at hw ⊢
  have := (Submodule.span (M.stalkSubalgebra x) T).smul_mem (⟨r, hr⟩ : M.stalkSubalgebra x) hw
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem add_mem_of_isSpanAtPoints {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsSpanAtPoints M J) (x : S) {r w : K} (hr : r ∈ J (M.stalkSubalgebra x)) (hw : w ∈ J (M.stalkSubalgebra x)) :
    r + w ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT] at hr hw ⊢
  exact (Submodule.span (M.stalkSubalgebra x) T).add_mem hr hw

theorem zero_mem_of_isSpanAtPoints {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsSpanAtPoints M J) (x : S) : (0 : K) ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT]
  exact (Submodule.span (M.stalkSubalgebra x) T).zero_mem

def sectionsIdeal {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsSpanAtPoints M J) (U : S.Opens) : Ideal Γ(S, U) where
  carrier := {a | ∀ x (hx : x ∈ U), Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M x ((S.presheaf.germ U x hx).hom a) ∈ J (M.stalkSubalgebra x)}
  add_mem' := fun {a b} ha hb x hx => by rw [map_add, map_add]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.add_mem_of_isSpanAtPoints M hJ x (ha x hx) (hb x hx)
  zero_mem' := fun x hx => by rw [map_zero, map_zero]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.zero_mem_of_isSpanAtPoints M hJ x
  smul_mem' := fun a b hb x hx => by
    rw [smul_eq_mul, map_mul, map_mul]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mul_mem_of_isSpanAtPoints M hJ x ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_iff M).2 ⟨_, rfl⟩) (hb x hx)

theorem sectionsIdeal_eq_span_preimage {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsSpanAtPoints M J) {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U)
    {T : Set K} (hT : T ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) (hJEqSpan : ∀ x ∈ U, J (M.stalkSubalgebra x) = Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) T) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsIdeal M hJ U = Ideal.span (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη ⁻¹' T) := by
  apply le_antisymm
  · intro a ha
    apply Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_span_preimage_of_mem_span M hη hT
    apply Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_span_of_forall_mem_spanIn M hU hη
    intro x hx
    have := ha x hx
    rwa [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ, hJEqSpan x hx] at this
  · rw [Ideal.span_le]
    intro a ha x hx
    show Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M x _ ∈ _
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ, hJEqSpan x hx]
    exact Submodule.subset_span ha

end SectionsSubalgebra
end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
