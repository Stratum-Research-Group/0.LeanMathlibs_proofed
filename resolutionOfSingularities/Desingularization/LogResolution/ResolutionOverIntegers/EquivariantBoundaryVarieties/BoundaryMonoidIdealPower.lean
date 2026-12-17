import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryMonoidSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BoundaryMonoidPushforward
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
open scoped Pointwise
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup (hB : ChartAxioms k) {V : PointSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup V J) :
    IsLocalSubalgebra R' ∧ ∃ R₁ ∈ V, Dominates R' R₁ := by
  obtain ⟨R₁, hR₁, -, -, -, A, -, hR'A, hdom⟩ := h
  exact ⟨(hB.spec_iff.mp hR'A).1, R₁, hR₁, hdom⟩

theorem isLocalSubalgebra_of_isNormalVariety (hB : ChartAxioms k) (hVar : VarietyProperties k) {V : PointSpace k K} (hV : IsNormalVariety V) {R : Subalgebra k K} (hR : R ∈ V) :
    IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hVar.pt hV hR
  exact (hB.spec_iff.mp hRA).1

theorem ideal_subset_of_isCoherentIdeal (hB : ChartAxioms k) (hVar : VarietyProperties k) {X : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π₀)
    {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X) : π₀ R₀ ⊆ R₀ := by
  obtain ⟨A, hA, hRA, hAX⟩ := hVar.pt hX hR₀
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R₀ hRA]
  exact spanIn_subset (fun x hx => (hB.spec_iff.mp hRA).2.1 (hSA hx))

theorem boundaryMonoid_subset_of_dominates (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) {X : PointSpace k K} {π₀ : IdealSheaf k K} {V : PointSpace k K}
    (hGS : IsGoodOverBase X π₀ V) {R₁ S : Subalgebra k K} (hR₁ : R₁ ∈ V) (hS : IsLocalSubalgebra S) (hd : Dominates S R₁) :
    boundaryMonoid (pullback X π₀) R₁ ⊆ boundaryMonoid (pullback X π₀) S ∧ pullback X π₀ S ⊆ S := by
  obtain ⟨hX, hπ, hV, hOv, -⟩ := hGS
  obtain ⟨R₀, hR₀, h0⟩ := hOv R₁ hR₁
  have hl1 := isLocalSubalgebra_of_isNormalVariety hB hVar hV hR₁
  have e1 : pullback X π₀ R₁ = spanIn R₁ (π₀ R₀) := hI.pull_at hX hR₀ hl1 h0
  have e2 : pullback X π₀ S = spanIn S (π₀ R₀) := hI.pull_at hX hR₀ hS (dominates_trans hd h0)
  have hsub := ideal_subset_of_isCoherentIdeal hB hVar hX hπ hR₀
  refine ⟨fun m hm => ⟨hd.1 hm.1, hm.2.1, ?_⟩, ?_⟩
  · rw [e2]
    apply spanIn_subset_radicalIn (hd.1 hm.1)
    intro g hg
    have hg1 : g ∈ pullback X π₀ R₁ := by rw [e1]; exact Submodule.subset_span hg
    obtain ⟨hgR, n, hn⟩ := hm.2.2 hg1
    exact ⟨hd.1 hgR, n, spanIn_subset_spanIn_of_le hd.1 hn⟩
  · rw [e2]
    exact spanIn_subset (fun x hx => hd.1 (h0.1 (hsub hx)))

theorem idealMul_eq_spanIn_mul {A B : IdealSheaf k K} {R : Subalgebra k K} {MA MB : Set K} (hA : A R = spanIn R MA)
    (hB : B R = spanIn R MB) : idealMul A B R = spanIn R (MA * MB) := by
  unfold idealMul
  rw [hA, hB]
  apply le_antisymm (α := Set K)
  · intro x hx
    rw [mem_spanIn_iff] at hx ⊢
    refine (Submodule.span_le.2 ?_) hx
    rintro f ⟨a, ha, b, hb, rfl⟩
    have : a * b ∈ Submodule.span R MA * Submodule.span R MB := Submodule.mul_mem_mul ha hb
    rwa [Submodule.span_mul_span] at this
  · apply Submodule.span_mono
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx
    exact ⟨a, Submodule.subset_span ha, b, Submodule.subset_span hb, rfl⟩

theorem exists_idealMul_idealPow_eq_spanIn_boundaryMonoid (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) {X : PointSpace k K} {π₀ : IdealSheaf k K} {V : PointSpace k K}
    {J J' : IdealSheaf k K} (d : ℕ) (hGS : IsGoodOverBase X π₀ V) (hJm : ∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R)
    (hJ'm : ∀ R ∈ normalizedBlowup V J, IsMonomialIdealAt (pullback X π₀) J' R) {R' : Subalgebra k K} (hR' : R' ∈ normalizedBlowup V J) :
    ∃ M' ⊆ boundaryMonoid (pullback X π₀) R', idealMul (idealPow (pullback V J) d) J' R' = spanIn R' M' := by
  obtain ⟨hloc, R₁, hR₁, hdom⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR'
  obtain ⟨hmono, hsub⟩ := boundaryMonoid_subset_of_dominates hB hVar hI hGS hR₁ hloc hdom
  set MJ := J R₁ ∩ boundaryMonoid (pullback X π₀) R₁
  have hMJ : MJ ⊆ boundaryMonoid (pullback X π₀) R' := fun x hx => hmono hx.2
  have e1 : pullback V J R' = spanIn R' MJ := by
    rw [hI.pull_at hGS.2.2.1 hR₁ hloc hdom, hJm R₁ hR₁, spanIn_spanIn_of_le hdom.1]
  have e2 : idealPow (pullback V J) d R' = spanIn R' (MJ ^ d) := by
    unfold idealPow
    rw [e1]
    simp only [spanIn, Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self, Submodule.span_pow]
  refine ⟨MJ ^ d * (J' R' ∩ boundaryMonoid (pullback X π₀) R'), ?_, idealMul_eq_spanIn_mul e2 (hJ'm R' hR')⟩
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx
  exact mul_mem_boundaryMonoid (pow_subset_boundaryMonoid hsub hMJ d ha) hb.2

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BoundaryMonoidPushforward
