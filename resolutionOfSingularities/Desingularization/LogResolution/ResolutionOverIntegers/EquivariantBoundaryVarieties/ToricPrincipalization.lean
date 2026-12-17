import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealMulSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

def listProdIdeal (Js : List (IdealSheaf k K)) : IdealSheaf k K := Js.foldr idealMul unitIdeal

theorem isCoherentIdeal_listProdIdeal (hI : IdealSheafProperties k) {V : PointSpace k K} :
    ∀ Js : List (IdealSheaf k K), (∀ J ∈ Js, IsCoherentIdeal V J) → IsCoherentIdeal V (listProdIdeal Js)
  | [], _ => isCoherentIdeal_unitIdeal V
  | J :: Js, h => (hI.ops (h J (List.mem_cons.2 (Or.inl rfl)))
      (isCoherentIdeal_listProdIdeal hI Js (fun J' hJ' => h J' (List.mem_cons.2 (Or.inr hJ'))))).1

theorem isMonomialIdealAt_listProdIdeal {X : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π₀) {R : Subalgebra k K} :
    ∀ Js : List (IdealSheaf k K), (∀ J ∈ Js, IsMonomialIdealAt (pullback X π₀) J R) → IsMonomialIdealAt (pullback X π₀) (listProdIdeal Js) R
  | [], _ => isMonomialIdealAt_unitIdeal hX hπ R
  | J :: Js, h => isMonomialIdealAt_idealMul (h J (List.mem_cons.2 (Or.inl rfl)))
      (isMonomialIdealAt_listProdIdeal hX hπ Js (fun J' hJ' => h J' (List.mem_cons.2 (Or.inr hJ'))))

theorem isPrincipalAt_listProdIdeal {R : Subalgebra k K} :
    ∀ Js : List (IdealSheaf k K), (∀ J ∈ Js, IsPrincipalAt J R) → IsPrincipalAt (listProdIdeal Js) R
  | [], _ => ⟨1, (spanIn_singleton_one R).symm⟩
  | J :: Js, h => by
    obtain ⟨a, ha⟩ := h J (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨b, hb⟩ := isPrincipalAt_listProdIdeal Js (fun J' hJ' => h J' (List.mem_cons.2 (Or.inr hJ')))
    exact ⟨a * b, idealMul_eq_spanIn_mul_of_eq_spanIn ha hb⟩

theorem isPrincipalAt_pullback_of_listProdIdeal (hI : IdealSheafProperties k) (hB : ChartAxioms k) {V : PointSpace k K} (hV : IsNormalVariety V) {S : Subalgebra k K}
    (hS : IsLocalSubalgebra S) (hdom : ∃ R ∈ V, Dominates S R) :
    ∀ Js : List (IdealSheaf k K), ∀ g : K, g ≠ 0 → pullback V (listProdIdeal Js) S = spanIn S {g} →
      ∀ J ∈ Js, IsPrincipalAt (pullback V J) S
  | [], _, _, _, J, hJ => by simp at hJ
  | J :: Js, g, hg, h, J', hJ' => by
    have e := (hI.pull_ops (I := J) (J := listProdIdeal Js) hV hS hdom).1
    rw [show listProdIdeal (J :: Js) = idealMul J (listProdIdeal Js) from rfl, e, idealMul_eq_span_mul] at h
    obtain ⟨⟨a, _, ha⟩, ⟨b, hb, hbe⟩⟩ := exists_spanIn_singleton_of_span_mul_eq_spanIn hB hS (span_spanIn S _) (span_spanIn S _) hg h
    rcases List.mem_cons.1 hJ' with rfl | hmem
    · exact ⟨a, ha⟩
    · exact isPrincipalAt_pullback_of_listProdIdeal hI hB hV hS hdom Js b hb hbe J' hmem

theorem ne_zero_of_pullback_eq_spanIn {V : PointSpace k K} {J : IdealSheaf k K} (hV : IsNormalVariety V) (hJ : IsCoherentIdeal V J) {S R : Subalgebra k K}
    (hR : R ∈ V) (hdom : Dominates S R) {g : K} (h : pullback V J S = spanIn S {g}) : g ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_mem_spec_subset hV hR
  obtain ⟨T, -, -, ⟨f, hfT, hf0⟩, hT⟩ := hJ A hA hAW
  have hfJ : f ∈ J R := by rw [hT R hRA]; exact Submodule.subset_span hfT
  have hfp : f ∈ pullback V J S := Submodule.subset_span ⟨R, hR, hdom, hfJ⟩
  rw [h] at hfp
  exact hf0 (eq_zero_of_mem_spanIn_zero hfp)

theorem spanIn_spanIn_of_le {R₁ R' : Subalgebra k K} (h : R₁ ≤ R') (S : Set K) :
    spanIn R' (spanIn R₁ S) = spanIn R' S := by
  apply Set.Subset.antisymm
  · have hsub : spanIn R₁ S ⊆ spanIn R' S := by
      intro x hx
      unfold spanIn at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact (Submodule.span R' S).zero_mem
      | add x y _ _ hx hy => exact (Submodule.span R' S).add_mem hx hy
      | smul a x _ hx =>
        have e : a • x = (⟨(a:K), h a.2⟩ : R') • x := by
          rw [Subalgebra.smul_def, Subalgebra.smul_def]
        rw [e]
        exact (Submodule.span R' S).smul_mem _ hx
    unfold spanIn at hsub ⊢
    exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr hsub)
  · unfold spanIn
    exact SetLike.coe_subset_coe.mpr (Submodule.span_mono Submodule.subset_span)

theorem isPrincipalAt_pullback_of_dominates (hI : IdealSheafProperties k) {V V₁ : PointSpace k K} (hV : IsNormalVariety V) (hV₁ : IsNormalVariety V₁) (hO : LiesOver V₁ V)
    {J : IdealSheaf k K} {R₁ R' : Subalgebra k K} (hR₁ : R₁ ∈ V₁) (hloc : IsLocalSubalgebra R') (hdom : Dominates R' R₁)
    (hp : IsPrincipalAt (pullback V J) R₁) : IsPrincipalAt (pullback V J) R' := by
  obtain ⟨a, ha⟩ := hp
  refine ⟨a, ?_⟩
  rw [← hI.pull_pull (J := J) hV hV₁ hO hloc ⟨R₁, hR₁, hdom⟩, hI.pull_at (J := pullback V J) hV₁ hR₁ hloc hdom, ha,
    spanIn_spanIn_of_le hdom.1]

theorem liesOver_trans {W W' W'' : PointSpace k K} (h1 : LiesOver W'' W') (h2 : LiesOver W' W) : LiesOver W'' W := by
  intro R'' h
  obtain ⟨R', hR', d1⟩ := h1 R'' h
  obtain ⟨R, hR, d2⟩ := h2 R' hR'
  exact ⟨R, hR, d2.1.trans d1.1, fun x hx => d1.2 (d2.2 hx)⟩

theorem isMonomialIdealAt_pullback_of_dominates (hI : IdealSheafProperties k) {X V : PointSpace k K} {π₀ J : IdealSheaf k K} (hX : IsNormalVariety X) (hV : IsNormalVariety V)
    (hVX : LiesOver V X) (hJm : ∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R) {R R' : Subalgebra k K} (hR : R ∈ V)
    (hloc : IsLocalSubalgebra R') (hdom : Dominates R' R) : IsMonomialIdealAt (pullback X π₀) (pullback V J) R' := by
  have e1 : pullback V J R' = spanIn R' (J R) := hI.pull_at hV hR hloc hdom
  have eπ : pullback X π₀ R' = spanIn R' (pullback X π₀ R) := by
    rw [← hI.pull_pull hX hV hVX hloc ⟨R, hR, hdom⟩, hI.pull_at hV hR hloc hdom]
  have hmono : boundaryMonoid (pullback X π₀) R ⊆ boundaryMonoid (pullback X π₀) R' := StarShape.boundaryMonoid_subset_of_eq_spanIn hdom.1 eπ
  unfold IsMonomialIdealAt
  apply Set.Subset.antisymm
  · intro x hx
    rw [e1, hJm R hR, spanIn_spanIn_of_le hdom.1] at hx
    have hsub : J R ∩ boundaryMonoid (pullback X π₀) R ⊆ pullback V J R' ∩ boundaryMonoid (pullback X π₀) R' :=
      fun y hy => ⟨Submodule.subset_span ⟨R, hR, hdom, hy.1⟩, hmono hy.2⟩
    exact Submodule.span_mono hsub hx
  · intro x hx
    have hsub : pullback V J R' ∩ boundaryMonoid (pullback X π₀) R' ⊆ pullback V J R' := Set.inter_subset_left
    have h : x ∈ spanIn R' (pullback V J R') := Submodule.span_mono hsub hx
    rwa [e1, spanIn_spanIn_of_le (le_refl R'), ← e1] at h

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction
