import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.StalkSubalgebraLocalization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem mem_stalkSubalgebra_of_isIntegral (hV : IsNormalSeparatedVariety M.space) (x : S) (z : K) (hz : IsIntegral (M.stalkSubalgebra x) z) : z ∈ M.stalkSubalgebra x := by
  obtain ⟨⟨s, -, -, hs, hW⟩, -⟩ := hV
  have hx : M.stalkSubalgebra x ∈ M.space := ⟨x, rfl⟩
  rw [hW] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨B, hB, P, hP, e⟩ := hx
  rw [e] at hz ⊢
  exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_localizationAt_of_isIntegral hP (hs B hB).2.2 z hz

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨V, hV, hxV⟩

theorem exists_finite_generators_sectionsSubalgebra (J : IdealSheaf k K) (hV : IsNormalSeparatedVariety M.space) (hJ : IsCoherentIdeal M.space J) {U : S.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint S ∈ U) : ∃ T : Set K, T.Finite ∧ T ⊆ sectionsSubalgebra M U hη ∧ (∃ f ∈ T, f ≠ 0) ∧
      ∀ x ∈ U, J (M.stalkSubalgebra x) = spanIn (M.stalkSubalgebra x) T := by
  obtain ⟨T, hTf, hTA, hT0, hTSpansJ⟩ := hJ (sectionsSubalgebra M U hη) (isAffineChart_sectionsSubalgebra M hU hη (mem_stalkSubalgebra_of_isIntegral M hV))
    (fun R hR => by
      obtain ⟨x, -, e⟩ := exists_stalkSubalgebra_eq_of_mem_spec M hU hη hR
      exact ⟨x, e⟩)
  exact ⟨T, hTf, hTA, hT0, fun x hx => hTSpansJ _ (stalkSubalgebra_mem_spec M hU hx)⟩

theorem mem_span_preimage_of_mem_span {U : S.Opens} (hη : genericPoint S ∈ U) {T : Set K} (hT : T ⊆ sectionsSubalgebra M U hη) {a : Γ(S, U)}
    (h : sectionsToField M U hη a ∈ Submodule.span (sectionsSubalgebra M U hη) T) : a ∈ Ideal.span (sectionsToField M U hη ⁻¹' T) := by
  have key : ∀ w ∈ Submodule.span (sectionsSubalgebra M U hη) T, ∃ b ∈ Ideal.span (sectionsToField M U hη ⁻¹' T), sectionsToField M U hη b = w := by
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

variable (J : IdealSheaf k K)

def IsSpanAtEveryPoint : Prop := ∀ x : S, ∃ T : Set K, J (M.stalkSubalgebra x) = spanIn (M.stalkSubalgebra x) T

theorem mul_mem_of_isSpanAtEveryPoint {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) (x : S) {r w : K} (hr : r ∈ M.stalkSubalgebra x) (hw : w ∈ J (M.stalkSubalgebra x)) :
    r * w ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT] at hw ⊢
  have h := (Submodule.span (M.stalkSubalgebra x) T).smul_mem (⟨r, hr⟩ : M.stalkSubalgebra x) hw
  rwa [Subalgebra.smul_def, smul_eq_mul] at h

theorem add_mem_of_isSpanAtEveryPoint {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) (x : S) {r w : K} (hr : r ∈ J (M.stalkSubalgebra x)) (hw : w ∈ J (M.stalkSubalgebra x)) :
    r + w ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT] at hr hw ⊢
  exact (Submodule.span (M.stalkSubalgebra x) T).add_mem hr hw

theorem zero_mem_of_isSpanAtEveryPoint {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) (x : S) : (0 : K) ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT]
  exact (Submodule.span (M.stalkSubalgebra x) T).zero_mem

def sectionIdeal {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) (U : S.Opens) : Ideal Γ(S, U) where
  carrier := {a | ∀ x (hx : x ∈ U), stalkToField M x ((S.presheaf.germ U x hx).hom a) ∈ J (M.stalkSubalgebra x)}
  add_mem' := fun {a b} ha hb x hx => by rw [map_add, map_add]; exact add_mem_of_isSpanAtEveryPoint M hJ x (ha x hx) (hb x hx)
  zero_mem' := fun x hx => by rw [map_zero, map_zero]; exact zero_mem_of_isSpanAtEveryPoint M hJ x
  smul_mem' := fun a b hb x hx => by
    rw [smul_eq_mul, map_mul, map_mul]
    exact mul_mem_of_isSpanAtEveryPoint M hJ x ((mem_stalkSubalgebra M).2 ⟨_, rfl⟩) (hb x hx)

theorem sectionIdeal_eq_span {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U)
    {T : Set K} (hT : T ⊆ sectionsSubalgebra M U hη) (hTSpansJ : ∀ x ∈ U, J (M.stalkSubalgebra x) = spanIn (M.stalkSubalgebra x) T) :
    sectionIdeal M hJ U = Ideal.span (sectionsToField M U hη ⁻¹' T) := by
  apply le_antisymm
  · intro a ha
    apply mem_span_preimage_of_mem_span M hη hT
    apply mem_span_sectionsSubalgebra_of_forall_mem_spanIn M hU hη
    intro x hx
    have h := ha x hx
    rwa [stalkToField_germ, hTSpansJ x hx] at h
  · rw [Ideal.span_le]
    intro a ha x hx
    show stalkToField M x _ ∈ _
    rw [stalkToField_germ, hTSpansJ x hx]
    exact Submodule.subset_span ha

end SectionSubalgebras
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
