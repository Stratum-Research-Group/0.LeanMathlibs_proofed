import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ProductOfClosureIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isPoint_of_mem (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hR
  exact ⟨A, hA, hRA⟩

lemma eq_spanIn_one_of_one_mem {J : IdealSheaf k K} {R : Subalgebra k K} (hsub : J R ⊆ R) (hspan : spanIn R (J R) = J R)
    (h1 : (1 : K) ∈ J R) : J R = spanIn R {1} := by
  rw [spanIn_one]
  refine Set.Subset.antisymm hsub fun x hx => ?_
  rw [← hspan]
  have h := Submodule.smul_mem (Submodule.span R (J R)) (⟨x, hx⟩ : R) (Submodule.subset_span h1)
  have e : (⟨x, hx⟩ : R) • (1 : K) = x := by show x * 1 = x; rw [mul_one]
  rw [e] at h
  exact h

lemma spanIn_pullback (W : BirationalSpace k K) (J : IdealSheaf k K) (R : Subalgebra k K) : spanIn R (pullback W J R) = pullback W J R :=
  spanIn_spanIn _

lemma one_mem_addIdeal_right {I J : IdealSheaf k K} {R : Subalgebra k K} (h : (1 : K) ∈ J R) : (1 : K) ∈ addIdeal I J R :=
  subset_spanIn _ (Or.inr h)

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

structure PartialPrincipalization (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (l : List (Subalgebra k A.K)) (ξ : Subalgebra k A.K) (I₂ : IdealSheaf k A.K)
    (F₂ : TorusVarietyWithBoundary k A.K A.j) (c₂ : PresentationChain F₂ F₂.X) (pp₂ : BoundaryIdealPrincipal F₂) : Prop where
  st : A.IsStable I₂
  X_eq : F₂.X = normalizedBlowup A.space I₂
  loc : BallAppending.IsLocalization A.F F₂ A.c c₂ I₂
  iso : IsIsoOffLocus A φ I₂
  usnc : IsSncWhereRadiusIsUnit (withFrame A F₂ c₂ pp₂)
  split : ∀ R ∈ F₂.X, pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R ∨ pullback A.space (prodClosureIdeals l) R ⊆ pullback A.space φ R
  sncOfPullbackProper : ∀ R ∈ F₂.X, (1 : A.K) ∉ pullback A.space (prodClosureIdeals l) R → IsSimpleNormalCrossingsAt A.boundaryIdeal R
  pullbackNotSubsetProdClosure : ∀ R ∈ F₂.X, ∀ ξ' ∈ l, R ≤ ξ' → ¬ pullback A.space φ R ⊆ pullback A.space (prodClosureIdeals l) R
  xi : ξ ∈ F₂.X ∧ pullback A.space φ ξ ⊆ pullback A.space (prodClosureIdeals l) ξ
  princ : ∀ R ∈ F₂.X, IsPrincipalAt (addIdeal (pullback A.space (prodClosureIdeals l)) (pullback A.space φ)) R

def DeeperStrataConditions (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (l : List (Subalgebra k A.K)) : Prop :=
  ∀ ξ' ∈ l, ξ' ∈ A.space ∧ (1 : A.K) ∈ φ ξ' ∧ A.IsStable (closureIdeal ξ') ∧
    (∀ R ∈ A.space, IsSimpleNormalCrossingsAt A.F.π R → IsMonomialIdeal A.F.π (closureIdeal ξ') R) ∧ ∀ R ∈ A.space, R ≤ ξ' → IsSimpleNormalCrossingsAt A.F.π R

lemma isSimpleNormalCrossingsAt_of_one_mem {A : LocalizedFrame k} {φ : IdealSheaf k A.K} {N : ℕ} {E : Fin N → IdealSheaf k A.K} (h : IsBoundaryComponentIdeals A φ E)
    {R : Subalgebra k A.K} (hR : R ∈ A.space) (h1 : (1 : A.K) ∈ φ R) : IsSimpleNormalCrossingsAt A.F.π R := by
  obtain ⟨C, -, hC, -⟩ := h.loc R hR h1
  exact ⟨C, hC⟩

lemma boundaryIdeal_eq_frame_boundaryIdeal (hI : IdealSheafProperties k) (A : LocalizedFrame k) {R : Subalgebra k A.K} (hR : R ∈ A.space) : A.boundaryIdeal R = A.F.π R :=
  hI.pull_self A.F.var A.F.idl hR

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_partialPrincipalization (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hSO : StableUnderIdealOps k)
    (hMonomialIdealProperties : MonomialIdealProperties k) (hLR : LogResolutionOfLogRegularLocus k) (hLE : ExistsLocalization k) (hUS : SncWhereRadiusIsUnitPreserved k) (hLK : LocalizationPreservesProperties k)
    (A : LocalizedFrame k) (φ : IdealSheaf k A.K) {N : ℕ} (E : Fin N → IdealSheaf k A.K) (l : List (Subalgebra k A.K)) (ξ : Subalgebra k A.K)
    (hset : IsPrincipalBoundaryComponentIdeals A φ E) (hl : DeeperStrataConditions A φ l) (hξ : ξ ∈ A.space) (hξφ : (1 : A.K) ∈ φ ξ) (hξl : ∀ ξ' ∈ l, ¬ ξ ≤ ξ') :
    ∃ (I₂ : IdealSheaf k A.K) (F₂ : TorusVarietyWithBoundary k A.K A.j) (c₂ : PresentationChain F₂ F₂.X) (pp₂ : BoundaryIdealPrincipal F₂), PartialPrincipalization A φ l ξ I₂ F₂ c₂ pp₂ := by
  have hX := A.F.var
  have hσ : A.IsStable (prodClosureIdeals l) := isStable_prodClosureIdeals hSO A l fun ξ' h => (hl ξ' h).2.2.1
  have hφ : A.IsStable φ := hset.1.phi
  have hmm : A.IsStable (addIdeal (prodClosureIdeals l) φ) := ((hSO A.K A.j A.F A.c).2 _ _ hσ hφ).1
  have hmmI : IsCoherentIdeal A.space (addIdeal (prodClosureIdeals l) φ) := hmm.1.1
  obtain ⟨I₂, hI₂, hover, hres, hkeep, -⟩ := hLR A _ hmm
  have hv1 := hN.var hX hmmI
  have hv2 := hN.var hX hI₂.1.1
  have hW2 : IsNormalSeparatedVariety (normalizedBlowup A.space I₂) := hv2.1
  have iso : IsIsoOffLocus A φ I₂ := by
    intro R hR h1
    have hsub : addIdeal (prodClosureIdeals l) φ R ⊆ R := subset_of_isCoherentIdeal hI hV hX hmmI hR
    have hR1 : R ∈ normalizedBlowup A.space (addIdeal (prodClosureIdeals l) φ) := (hN.of_princ hX hmmI hR).2
      ⟨1, eq_spanIn_one_of_one_mem hsub (spanIn_eq_of_isCoherentIdeal hI hV hX hmmI hR) (one_mem_addIdeal_right h1)⟩
    exact hkeep R hR1 (isSimpleNormalCrossingsAt_congr (boundaryIdeal_eq_frame_boundaryIdeal hI A hR) (isSimpleNormalCrossingsAt_of_one_mem hset.1 hR h1))
  have hinv : A.F.G.IsCoveredByGradedCharts (normalizedBlowup A.space I₂) := hv2.2.2.2 A.F.G A.F.inv hI₂.1.2.1
  obtain ⟨F₂, c₂, hX₂, hloc, pp₂⟩ := hLE A I₂ (normalizedBlowup A.space I₂) hI₂ (isOpenIn_self hV hW2) ⟨ξ, iso ξ hξ hξφ⟩ hinv
  have hoverX : BirationalSubalgebras.LiesOver (normalizedBlowup A.space I₂) A.space := liesOver_trans hover hv1.2.1.1
  have hkp := hLK A I₂ F₂ c₂ pp₂ hloc
  have hσ2 : IsCoherentIdeal F₂.X (pullback A.space (prodClosureIdeals l)) := (hkp.2.1 _ hσ).1.1
  have hφ2 : IsCoherentIdeal F₂.X (pullback A.space φ) := (hkp.2.1 _ hφ).1.1
  rw [hX₂] at hσ2 hφ2
  have hprinc : ∀ R ∈ normalizedBlowup A.space I₂, IsPrincipalAt (addIdeal (pullback A.space (prodClosureIdeals l)) (pullback A.space φ)) R := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hoverX R hR
    have hRl : BirationalSubalgebras.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hW2 hR
    obtain ⟨g, hg⟩ := ((hN2.over_iff hX hmmI (fun R' h => isPoint_of_mem hV hW2 h) hoverX).2 hover) R hR
    exact ⟨g, by rw [← (hI.pull_ops hX hRl ⟨R₀, hR₀, hd⟩).2.1]; exact hg⟩
  refine ⟨I₂, F₂, c₂, pp₂, ⟨hI₂, hX₂, hloc, iso, hUS.1 A _ I₂ F₂ c₂ pp₂ hmm hloc hover hres, ?_, ?_, ?_, ?_,
    fun R hR => hprinc R (by rw [← hX₂]; exact hR)⟩⟩
  · intro R hR
    rw [hX₂] at hR
    obtain ⟨R₀, hR₀, hd⟩ := hoverX R hR
    have hRl : BirationalSubalgebras.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hW2 hR
    obtain ⟨g, hg⟩ := hprinc R hR
    obtain ⟨f, hf, hf0⟩ := exists_ne_zero_mem_of_isCoherentIdeal hI hV hX hφ.1.1 hR₀
    have hfR : f ∈ pullback A.space φ R := by
      rw [hI.pull_at hX hR₀ hRl hd]; exact subset_spanIn _ hf
    have hg0 : g ≠ 0 := by
      rintro rfl
      have : f ∈ spanIn R ({0} : Set A.K) := by rw [← hg]; exact subset_spanIn _ (Or.inr hfR)
      unfold spanIn at this
      rw [Submodule.span_singleton_eq_bot.2 rfl] at this
      exact hf0 this
    obtain ⟨t, ht, -, he⟩ := hB.gen_of_princ hRl hg0 hg
    rcases ht with ht | ht
    · left
      calc pullback A.space φ R ⊆ addIdeal (pullback A.space (prodClosureIdeals l)) (pullback A.space φ) R := fun x hx => subset_spanIn _ (Or.inr hx)
        _ = spanIn R {t} := he
        _ ⊆ pullback A.space (prodClosureIdeals l) R := spanIn_subset_of_spanIn_eq (Set.singleton_subset_iff.2 ht) (spanIn_pullback _ _ _)
    · right
      calc pullback A.space (prodClosureIdeals l) R ⊆ addIdeal (pullback A.space (prodClosureIdeals l)) (pullback A.space φ) R := fun x hx => subset_spanIn _ (Or.inl hx)
        _ = spanIn R {t} := he
        _ ⊆ pullback A.space φ R := spanIn_subset_of_spanIn_eq (Set.singleton_subset_iff.2 ht) (spanIn_pullback _ _ _)
  · intro R hR h1
    rw [hX₂] at hR
    obtain ⟨R₁, hR₁, hd₁⟩ := hover R hR
    obtain ⟨R₀, hR₀, hd₀⟩ := hv1.2.1.1 R₁ hR₁
    have hRl : BirationalSubalgebras.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hW2 hR
    have h0 : (1 : A.K) ∉ prodClosureIdeals l R₀ := by
      intro h; apply h1
      rw [hI.pull_at hX hR₀ hRl (dominates_trans hd₁ hd₀)]; exact subset_spanIn _ h
    obtain ⟨ξ', hξ', hle⟩ := exists_le_of_one_not_mem_prodClosureIdeals l h0
    have hsnc : IsSimpleNormalCrossingsAt A.F.π R₀ := (hl ξ' hξ').2.2.2.2 R₀ hR₀ hle
    obtain ⟨-, -, c3, c4, c5, -⟩ := hMonomialIdealProperties A
    have hmono : IsMonomialIdeal A.F.π (addIdeal (prodClosureIdeals l) φ) R₀ :=
      (c4 R₀ hR₀ _ _ (isMonomialIdeal_prodClosureIdeals hSO hMonomialIdealProperties A l hR₀ fun ξ'' h => (hl ξ'' h).2.2.2.1 R₀ hR₀ hsnc)
        (c5 φ hφ.1 R₀ hR₀ (hset.2 R₀ hR₀).1)).2.1
    have hgood := (c3 _ hmm.1 R₀ hR₀ (isLogRegular_of_isSimpleNormalCrossingsAt hsnc) hmono).2 R₁ hR₁ hd₀
    exact hres R hR R₁ hR₁ hd₁ hgood
  · intro R hR ξ' hξ' hle hsub
    rw [hX₂] at hR
    obtain ⟨hξ'X, hξ'φ, -⟩ := hl ξ' hξ'
    have hξ'2 : ξ' ∈ normalizedBlowup A.space I₂ := iso ξ' hξ'X hξ'φ
    have e1 := hI.gen hW2 hφ2 hR hξ'2 hle
    have e2 := hI.gen hW2 hσ2 hR hξ'2 hle
    have h1 : (1 : A.K) ∈ pullback A.space (prodClosureIdeals l) ξ' := by
      rw [e2]; refine spanIn_mono hsub ?_
      rw [← e1, hI.pull_self hX hφ.1.1 hξ'X]; exact hξ'φ
    rw [hI.pull_self hX hσ.1.1 hξ'X] at h1
    exact one_not_mem_nonUnitsIn ξ' (prodClosureIdeals_subset_nonUnitsIn hB l hξ' (isLocalSubalgebra_of_mem hB hV hX hξ'X) h1)
  · refine ⟨by rw [hX₂]; exact iso ξ hξ hξφ, ?_⟩
    rw [hI.pull_self hX hφ.1.1 hξ, hI.pull_self hX hσ.1.1 hξ]
    have h1 := one_mem_prodClosureIdeals l (R := ξ) hξl
    intro x hx
    have hx' : x ∈ (ξ : Set A.K) := subset_of_isCoherentIdeal hI hV hX hφ.1.1 hξ hx
    rw [eq_spanIn_one_of_one_mem (prodClosureIdeals_subset l ξ) (spanIn_eq_of_isCoherentIdeal hI hV hX hσ.1.1 hξ) h1, spanIn_one]
    exact hx'

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrataInduction
