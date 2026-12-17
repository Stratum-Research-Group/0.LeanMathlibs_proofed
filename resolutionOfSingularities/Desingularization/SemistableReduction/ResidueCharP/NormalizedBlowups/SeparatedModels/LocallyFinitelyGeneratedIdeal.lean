import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.StalkSubalgebraLocalization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

namespace SectionsImage
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨V, hV, hxV⟩

def IsLocallyFinitelyGenerated (J : IdealSheaf vk K) : Prop := ∀ {U : S.Opens} (_ : IsAffineOpen U) (hη : genericPoint S ∈ U),
  ∃ T : Set K, T.Finite ∧ T ⊆ sectionsImage M U hη ∧ (∃ f ∈ T, f ≠ 0) ∧ ∀ x ∈ U, J (M.stalkSubalgebra x) = span (M.stalkSubalgebra x) T

theorem exists_finite_generators (J : IdealSheaf vk K) (hJ : IsLocallyFinitelyGenerated M J) {U : S.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint S ∈ U) : ∃ T : Set K, T.Finite ∧ T ⊆ sectionsImage M U hη ∧ (∃ f ∈ T, f ≠ 0) ∧
      ∀ x ∈ U, J (M.stalkSubalgebra x) = span (M.stalkSubalgebra x) T := hJ hU hη

theorem mem_ideal_span_preimage_of_mem_span {U : S.Opens} (hη : genericPoint S ∈ U) {T : Set K} (hT : T ⊆ sectionsImage M U hη) {a : Γ(S, U)}
    (h : sectionsToField M U hη a ∈ Submodule.span (sectionsImage M U hη) T) : a ∈ Ideal.span (sectionsToField M U hη ⁻¹' T) := by
  have key : ∀ w ∈ Submodule.span (sectionsImage M U hη) T, ∃ b ∈ Ideal.span (sectionsToField M U hη ⁻¹' T), sectionsToField M U hη b = w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨b, hb⟩ := hT ht
      exact ⟨b, Ideal.subset_span (show sectionsToField M U hη b ∈ T from hb ▸ ht), hb⟩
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
  rwa [sectionsToField_injective M U hη e] at hb

variable (J : IdealSheaf vk K)

def IsPointwiseSpan : Prop := ∀ x : S, ∃ T : Set K, J (M.stalkSubalgebra x) = span (M.stalkSubalgebra x) T

theorem mul_mem_of_isPointwiseSpan {J : IdealSheaf vk K} (hJ : IsPointwiseSpan M J) (x : S) {r w : K} (hr : r ∈ M.stalkSubalgebra x) (hw : w ∈ J (M.stalkSubalgebra x)) :
    r * w ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT] at hw ⊢
  have := (Submodule.span (M.stalkSubalgebra x) T).smul_mem (⟨r, hr⟩ : M.stalkSubalgebra x) hw
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem add_mem_of_isPointwiseSpan {J : IdealSheaf vk K} (hJ : IsPointwiseSpan M J) (x : S) {r w : K} (hr : r ∈ J (M.stalkSubalgebra x)) (hw : w ∈ J (M.stalkSubalgebra x)) :
    r + w ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT] at hr hw ⊢
  exact (Submodule.span (M.stalkSubalgebra x) T).add_mem hr hw

theorem zero_mem_of_isPointwiseSpan {J : IdealSheaf vk K} (hJ : IsPointwiseSpan M J) (x : S) : (0 : K) ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT]
  exact (Submodule.span (M.stalkSubalgebra x) T).zero_mem

def sectionsIdeal {J : IdealSheaf vk K} (hJ : IsPointwiseSpan M J) (U : S.Opens) : Ideal Γ(S, U) where
  carrier := {a | ∀ x (hx : x ∈ U), stalkToField M x ((S.presheaf.germ U x hx).hom a) ∈ J (M.stalkSubalgebra x)}
  add_mem' := fun {a b} ha hb x hx => by rw [map_add, map_add]; exact add_mem_of_isPointwiseSpan M hJ x (ha x hx) (hb x hx)
  zero_mem' := fun x hx => by rw [map_zero, map_zero]; exact zero_mem_of_isPointwiseSpan M hJ x
  smul_mem' := fun a b hb x hx => by
    rw [smul_eq_mul, map_mul, map_mul]
    exact mul_mem_of_isPointwiseSpan M hJ x ((mem_stalkSubalgebra_iff M).2 ⟨_, rfl⟩) (hb x hx)

theorem sectionsIdeal_eq_span_preimage {J : IdealSheaf vk K} (hJ : IsPointwiseSpan M J) {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U)
    {T : Set K} (hT : T ⊆ sectionsImage M U hη) (hTJ : ∀ x ∈ U, J (M.stalkSubalgebra x) = span (M.stalkSubalgebra x) T) :
    sectionsIdeal M hJ U = Ideal.span (sectionsToField M U hη ⁻¹' T) := by
  apply le_antisymm
  · intro a ha
    apply mem_ideal_span_preimage_of_mem_span M hη hT
    apply mem_span_sectionsImage_of_forall M hU hη
    intro x hx
    have := ha x hx
    rwa [stalkToField_germ, hTJ x hx] at this
  · rw [Ideal.span_le]
    intro a ha x hx
    show stalkToField M x _ ∈ _
    rw [stalkToField_germ, hTJ x hx]
    exact Submodule.subset_span ha

end SectionsImage
end Desingularization.SemistableReduction.BlowupModels
