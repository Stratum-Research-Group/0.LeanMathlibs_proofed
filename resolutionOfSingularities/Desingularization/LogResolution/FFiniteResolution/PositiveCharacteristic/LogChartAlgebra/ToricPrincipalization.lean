import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ProductMonomialIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem toricResolution_of_starSubdivision (hL : LocalToricProperties k) (hP1 : StarSubdivisionShrinksMinNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k) : ToricResolution k := by
  intro K _ _ X π₀ V hG
  obtain ⟨V₁, hb₁, hG₁, he, hs₁⟩ := exists_isLogBlowup_minimalNonSimplicialStrata_eq_empty hL hP1 hC hN hB _ V rfl hG
  have hst := isSimplicial_of_minimalNonSimplicialStrata_eq_empty (hL.strata K X π₀ V₁ hG₁) he
  obtain ⟨V', hb, hs, hp⟩ :=
    exists_isLogBlowup_isSimpleNormalCrossingsAt hP2 hC hN hB _ V₁ rfl hG₁ (fun R hR => isSimplicial_of_forall_strata hL hG₁ hst hR)
  exact ⟨V', hC K X π₀ V V₁ V' hG hb₁ hb, hs, fun R hR hsR => hp R (hs₁ R hR hsR) hsR⟩

def listProdIdeal (Js : List (IdealSheaf k K)) : IdealSheaf k K := Js.foldr mulIdeal unitIdeal

theorem isCoherentIdeal_listProdIdeal (hI : IdealSheafProperties k) {V : BirationalSpace k K} :
    ∀ Js : List (IdealSheaf k K), (∀ J ∈ Js, IsCoherentIdeal V J) → IsCoherentIdeal V (listProdIdeal Js)
  | [], _ => isCoherentIdeal_unitIdeal V
  | J :: Js, h => (hI.ops (h J (List.mem_cons.2 (Or.inl rfl)))
      (isCoherentIdeal_listProdIdeal hI Js (fun J' hJ' => h J' (List.mem_cons.2 (Or.inr hJ'))))).1

theorem isMonomialIdeal_listProdIdeal {X : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hπ : IsCoherentIdeal X π₀) {R : Subalgebra k K} :
    ∀ Js : List (IdealSheaf k K), (∀ J ∈ Js, IsMonomialIdeal (pullback X π₀) J R) → IsMonomialIdeal (pullback X π₀) (listProdIdeal Js) R
  | [], _ => isMonomialIdeal_unitIdeal hX hπ R
  | J :: Js, h => isMonomialIdeal_mulIdeal (h J (List.mem_cons.2 (Or.inl rfl)))
      (isMonomialIdeal_listProdIdeal hX hπ Js (fun J' hJ' => h J' (List.mem_cons.2 (Or.inr hJ'))))

theorem isPrincipalAt_listProdIdeal {R : Subalgebra k K} :
    ∀ Js : List (IdealSheaf k K), (∀ J ∈ Js, IsPrincipalAt J R) → IsPrincipalAt (listProdIdeal Js) R
  | [], _ => ⟨1, (spanIn_singleton_one R).symm⟩
  | J :: Js, h => by
    obtain ⟨a, ha⟩ := h J (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨b, hb⟩ := isPrincipalAt_listProdIdeal Js (fun J' hJ' => h J' (List.mem_cons.2 (Or.inr hJ')))
    exact ⟨a * b, mulIdeal_eq_spanIn_mul ha hb⟩

theorem isPrincipalAt_pullback_of_listProdIdeal (hI : IdealSheafProperties k) (hB : SubalgebraSpecProperties k) {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) {S : Subalgebra k K}
    (hS : IsLocalSubalgebra S) (hdom : ∃ R ∈ V, Dominates S R) :
    ∀ Js : List (IdealSheaf k K), ∀ g : K, g ≠ 0 → pullback V (listProdIdeal Js) S = spanIn S {g} →
      ∀ J ∈ Js, IsPrincipalAt (pullback V J) S
  | [], _, _, _, J, hJ => by simp at hJ
  | J :: Js, g, hg, h, J', hJ' => by
    have e := (hI.pull_ops (I := J) (J := listProdIdeal Js) hV hS hdom).1
    rw [show listProdIdeal (J :: Js) = mulIdeal J (listProdIdeal Js) from rfl, e, mulIdeal_eq_span_mul] at h
    obtain ⟨⟨a, _, ha⟩, ⟨b, hb, hbe⟩⟩ :=
      exists_eq_spanIn_singleton_of_span_mul_eq hB hS (coe_span_spanIn S _) (coe_span_spanIn S _) hg h
    rcases List.mem_cons.1 hJ' with rfl | hmem
    · exact ⟨a, ha⟩
    · exact isPrincipalAt_pullback_of_listProdIdeal hI hB hV hS hdom Js b hb hbe J' hmem

theorem ne_zero_of_pullback_eq_spanIn {V : BirationalSpace k K} {J : IdealSheaf k K} (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {S R : Subalgebra k K}
    (hR : R ∈ V) (hdom : Dominates S R) {g : K} (h : pullback V J S = spanIn S {g}) : g ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isAffineChart_mem_spec hV hR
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

theorem isPrincipalAt_pullback_of_dominates (hI : IdealSheafProperties k) {V V₁ : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) (hV₁ : IsNormalSeparatedVariety V₁) (hO : LiesOver V₁ V)
    {J : IdealSheaf k K} {R₁ R' : Subalgebra k K} (hR₁ : R₁ ∈ V₁) (hloc : IsLocalSubalgebra R') (hdom : Dominates R' R₁)
    (hp : IsPrincipalAt (pullback V J) R₁) : IsPrincipalAt (pullback V J) R' := by
  obtain ⟨a, ha⟩ := hp
  refine ⟨a, ?_⟩
  rw [← hI.pull_pull (J := J) hV hV₁ hO hloc ⟨R₁, hR₁, hdom⟩,
    hI.pull_at (J := pullback V J) hV₁ hR₁ hloc hdom, ha, spanIn_spanIn_of_le hdom.1]

theorem toricResolutionPrincipalizing_of_toricResolution (hT : ToricResolution k) (hL : LocalToricProperties k) (hC : LogBlowupTransitive k) (hN : NormalizedBlowupProperties k) (hB : SubalgebraSpecProperties k)
    (hI : IdealSheafProperties k) : ToricResolutionPrincipalizing k := by
  intro K _ _ X π₀ V Js hG hJs
  have hX : IsNormalSeparatedVariety X := hG.1
  have hπ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalSeparatedVariety V := hG.2.2.1
  have hJ₀ : IsCoherentIdeal V (listProdIdeal Js) := isCoherentIdeal_listProdIdeal hI Js (fun J hJ => (hJs J hJ).1)
  have hJ₀m : ∀ R ∈ V, IsMonomialIdeal (pullback X π₀) (listProdIdeal Js) R :=
    fun R hR => isMonomialIdeal_listProdIdeal hX hπ Js (fun J hJ => (hJs J hJ).2 R hR)
  have hG₁ : IsGoodOver X π₀ (normalizedBlowup V (listProdIdeal Js)) := hL.isGoodOver_normalizedBlowup K X π₀ V (listProdIdeal Js) hG hJ₀ hJ₀m
  have hV₁ : IsNormalSeparatedVariety (normalizedBlowup V (listProdIdeal Js)) := hG₁.2.2.1
  have hO : LiesOver (normalizedBlowup V (listProdIdeal Js)) V := fun R' h => exists_dominates_of_mem_normalizedBlowup h
  have hpr₁ : ∀ R₁ ∈ normalizedBlowup V (listProdIdeal Js), ∀ J ∈ Js, IsPrincipalAt (pullback V J) R₁ := by
    intro R₁ hR₁
    obtain ⟨R₀, hR₀, hdom⟩ := exists_dominates_of_mem_normalizedBlowup hR₁
    obtain ⟨g, hg⟩ := (hN.var hV hJ₀).2.2.1 R₁ hR₁
    exact isPrincipalAt_pullback_of_listProdIdeal hI hB hV (isLocalSubalgebra_of_mem_normalizedBlowup hB hR₁) ⟨R₀, hR₀, hdom⟩ Js g
      (ne_zero_of_pullback_eq_spanIn hV hJ₀ hR₀ hdom hg) hg
  obtain ⟨V', ⟨m, hm, hmm, rfl⟩, hs, hp⟩ := hT K X π₀ (normalizedBlowup V (listProdIdeal Js)) hG₁
  refine ⟨normalizedBlowup (normalizedBlowup V (listProdIdeal Js)) m,
    hC K X π₀ V _ _ hG ⟨listProdIdeal Js, hJ₀, hJ₀m, rfl⟩ ⟨m, hm, hmm, rfl⟩,
    fun R' hR' => ⟨hs R' hR', fun J hJ => ?_⟩, fun R hR hsR hpR => hp R ?_ hsR⟩
  · obtain ⟨R₁, hR₁, hdom⟩ := exists_dominates_of_mem_normalizedBlowup hR'
    exact isPrincipalAt_pullback_of_dominates hI hV hV₁ hO hR₁ (isLocalSubalgebra_of_mem_normalizedBlowup hB hR') hdom (hpr₁ R₁ hR₁ J hJ)
  · exact (hN.of_princ hV hJ₀ hR).mpr (isPrincipalAt_listProdIdeal Js (fun J hJ => hpR J hJ))

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups
