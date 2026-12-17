import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.AffineChartLocalization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves
universe u

namespace IdealOfSections
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem mem_point_of_isIntegral (hV : IsNormalVariety M.pointSpace) (x : S) (z : K) (hz : IsIntegral (M.point x) z) : z ∈ M.point x := by
  obtain ⟨⟨s, -, -, hs, hW⟩, -⟩ := hV
  have hx : M.point x ∈ M.pointSpace := ⟨x, rfl⟩
  rw [hW] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨B, hB, P, hP, e⟩ := hx
  rw [e] at hz ⊢
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_localizationAt_of_isIntegral hP (hs B hB).2.2 z hz

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨V, hV, hxV⟩

theorem exists_finite_generators_of_isCoherentIdeal (J : IdealSheaf k K) (hV : IsNormalVariety M.pointSpace) (hJ : IsCoherentIdeal M.pointSpace J) {U : S.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint S ∈ U) : ∃ T : Set K, T.Finite ∧ T ⊆ sectionImageSubalgebra M U hη ∧ (∃ f ∈ T, f ≠ 0) ∧
      ∀ x ∈ U, J (M.point x) = spanIn (M.point x) T := by
  obtain ⟨T, hTf, hTA, hT0, hJEqSpan⟩ := hJ (sectionImageSubalgebra M U hη) (isNormalAffineChart_sectionImageSubalgebra M hU hη (mem_point_of_isIntegral M hV))
    (fun R hR => by obtain ⟨x, -, e⟩ := exists_point_eq_of_mem_spec M hU hη hR; exact ⟨x, e⟩)
  exact ⟨T, hTf, hTA, hT0, fun x hx => hJEqSpan _ (point_mem_spec_sectionImageSubalgebra M hU hx)⟩

theorem mem_span_preimage_of_mem_span {U : S.Opens} (hη : genericPoint S ∈ U) {T : Set K} (hT : T ⊆ sectionImageSubalgebra M U hη) {a : Γ(S, U)}
    (h : sectionsToField M U hη a ∈ Submodule.span (sectionImageSubalgebra M U hη) T) : a ∈ Ideal.span (sectionsToField M U hη ⁻¹' T) := by
  have key : ∀ w ∈ Submodule.span (sectionImageSubalgebra M U hη) T, ∃ b ∈ Ideal.span (sectionsToField M U hη ⁻¹' T), sectionsToField M U hη b = w := by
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

def IsSpanAtEveryPoint : Prop := ∀ x : S, ∃ T : Set K, J (M.point x) = spanIn (M.point x) T

theorem mul_mem_of_isSpanAtEveryPoint {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) (x : S) {r w : K} (hr : r ∈ M.point x) (hw : w ∈ J (M.point x)) :
    r * w ∈ J (M.point x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT] at hw ⊢
  have := (Submodule.span (M.point x) T).smul_mem (⟨r, hr⟩ : M.point x) hw
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem add_mem_of_isSpanAtEveryPoint {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) (x : S) {r w : K} (hr : r ∈ J (M.point x)) (hw : w ∈ J (M.point x)) :
    r + w ∈ J (M.point x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT] at hr hw ⊢
  exact (Submodule.span (M.point x) T).add_mem hr hw

theorem zero_mem_of_isSpanAtEveryPoint {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) (x : S) : (0 : K) ∈ J (M.point x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT]
  exact (Submodule.span (M.point x) T).zero_mem

def idealOfSections {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) (U : S.Opens) : Ideal Γ(S, U) where
  carrier := {a | ∀ x (hx : x ∈ U), stalkToField M x ((S.presheaf.germ U x hx).hom a) ∈ J (M.point x)}
  add_mem' := fun {a b} ha hb x hx => by rw [map_add, map_add]; exact add_mem_of_isSpanAtEveryPoint M hJ x (ha x hx) (hb x hx)
  zero_mem' := fun x hx => by rw [map_zero, map_zero]; exact zero_mem_of_isSpanAtEveryPoint M hJ x
  smul_mem' := fun a b hb x hx => by
    rw [smul_eq_mul, map_mul, map_mul]
    exact mul_mem_of_isSpanAtEveryPoint M hJ x ((mem_point_iff M).2 ⟨_, rfl⟩) (hb x hx)

theorem idealOfSections_eq_span {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U)
    {T : Set K} (hT : T ⊆ sectionImageSubalgebra M U hη) (hJEqSpan : ∀ x ∈ U, J (M.point x) = spanIn (M.point x) T) :
    idealOfSections M hJ U = Ideal.span (sectionsToField M U hη ⁻¹' T) := by
  apply le_antisymm
  · intro a ha
    apply mem_span_preimage_of_mem_span M hη hT
    apply mem_span_of_forall_mem_spanIn M hU hη
    intro x hx
    have := ha x hx
    rwa [stalkToField_germ, hJEqSpan x hx] at this
  · rw [Ideal.span_le]
    intro a ha x hx
    show stalkToField M x _ ∈ _
    rw [stalkToField_germ, hJEqSpan x hx]
    exact Submodule.subset_span ha

end IdealOfSections
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
