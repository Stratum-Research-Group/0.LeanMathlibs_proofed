import Desingularization.SemistableReduction.LogChartAlgebra.MonomialIdealProduct
import Desingularization.SemistableReduction.LogChartAlgebra.SimplicialToSnc
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem toricResolution_of_starSubdivisionSteps (hL : LocalToricStructure k) (hP1 : StarSubdivisionRemovesMinimalNonSimplicial k) (hP2 : StarSubdivisionLowersMultiplicity k) (hC : LogBlowupTransitive k)
    (hN : NormalizedBlowupChartDescription k) (hB : SubalgebraSpectrumProperties k) : ToricResolution k := by
  intro K _ _ X π₀ V hG
  obtain ⟨V₁, hb₁, hG₁, he, hs₁⟩ := exists_logBlowup_minimalNonSimplicialStrata_empty hL hP1 hC hN hB _ V rfl hG
  have hst := strata_isSimplicial_of_minimalNonSimplicialStrata_empty (hL.strata K X π₀ V₁ hG₁) he
  obtain ⟨V', hb, hs, hp⟩ := exists_logBlowup_snc_of_isSimplicial hP2 hC hN hB _ V₁ rfl hG₁ (fun R hR => isSimplicial_of_strata hL hG₁ hst hR)
  exact ⟨V', hC K X π₀ V V₁ V' hG hb₁ hb, hs, fun R hR hsR => hp R (hs₁ R hR hsR) hsR⟩

def prodIdeals (Js : List (Desingularization.LogRegularModels.IdealSheaf k K)) : Desingularization.LogRegularModels.IdealSheaf k K := Js.foldr mulIdeal oneIdeal

theorem isIdealSheaf_prodIdeals (hI : CoherentIdealProperties k) {V : Desingularization.LogRegularModels.Model k K} :
    ∀ Js : List (Desingularization.LogRegularModels.IdealSheaf k K), (∀ J ∈ Js, Desingularization.LogRegularModels.IsCoherentIdeal V J) → Desingularization.LogRegularModels.IsCoherentIdeal V (prodIdeals Js)
  | [], _ => isIdeal_oneIdeal V
  | J :: Js, h => (hI.ops (h J (List.mem_cons.2 (Or.inl rfl)))
      (isIdealSheaf_prodIdeals hI Js (fun J' hJ' => h J' (List.mem_cons.2 (Or.inr hJ'))))).1

theorem isMonomialIdeal_prodIdeals {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀) {R : Subalgebra k K} :
    ∀ Js : List (Desingularization.LogRegularModels.IdealSheaf k K), (∀ J ∈ Js, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback X π₀) J R) → Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback X π₀) (prodIdeals Js) R
  | [], _ => isMonomialIdeal_oneIdeal hX hπ R
  | J :: Js, h => isMonomialIdeal_mulIdeal (h J (List.mem_cons.2 (Or.inl rfl)))
      (isMonomialIdeal_prodIdeals hX hπ Js (fun J' hJ' => h J' (List.mem_cons.2 (Or.inr hJ'))))

theorem isPrincipalAt_prodIdeals {R : Subalgebra k K} :
    ∀ Js : List (Desingularization.LogRegularModels.IdealSheaf k K), (∀ J ∈ Js, IsPrincipalAt J R) → IsPrincipalAt (prodIdeals Js) R
  | [], _ => ⟨1, (spanIn_one R).symm⟩
  | J :: Js, h => by
    obtain ⟨a, ha⟩ := h J (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨b, hb⟩ := isPrincipalAt_prodIdeals Js (fun J' hJ' => h J' (List.mem_cons.2 (Or.inr hJ')))
    exact ⟨a * b, mulIdeal_spanIn_singleton ha hb⟩

theorem isPrincipalAt_of_pull_prodIdeals_eq_spanIn (hI : CoherentIdealProperties k) (hB : SubalgebraSpectrumProperties k) {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) {S : Subalgebra k K}
    (hS : IsLocalSubalgebra S) (hdom : ∃ R ∈ V, Desingularization.LogRegularModels.Dominates S R) :
    ∀ Js : List (Desingularization.LogRegularModels.IdealSheaf k K), ∀ g : K, g ≠ 0 → Desingularization.LogRegularModels.pullback V (prodIdeals Js) S = Desingularization.LogRegularModels.spanIn S {g} →
      ∀ J ∈ Js, IsPrincipalAt (Desingularization.LogRegularModels.pullback V J) S
  | [], _, _, _, J, hJ => by simp at hJ
  | J :: Js, g, hg, h, J', hJ' => by
    have e := (hI.pull_ops (I := J) (J := prodIdeals Js) hV hS hdom).1
    rw [show prodIdeals (J :: Js) = mulIdeal J (prodIdeals Js) from rfl, e, mulIdeal_eq] at h
    obtain ⟨⟨a, _, ha⟩, ⟨b, hb, hbe⟩⟩ := exists_principal_of_mul_principal hB hS (span_spanIn S _) (span_spanIn S _) hg h
    rcases List.mem_cons.1 hJ' with rfl | hmem
    · exact ⟨a, ha⟩
    · exact isPrincipalAt_of_pull_prodIdeals_eq_spanIn hI hB hV hS hdom Js b hb hbe J' hmem

theorem ne_zero_of_pull_eq_spanIn_singleton {V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) {S R : Subalgebra k K}
    (hR : R ∈ V) (hdom : Desingularization.LogRegularModels.Dominates S R) {g : K} (h : Desingularization.LogRegularModels.pullback V J S = Desingularization.LogRegularModels.spanIn S {g}) : g ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA, hRA, hAW⟩ := exists_chart_of_mem hV hR
  obtain ⟨T, -, -, ⟨f, hfT, hf0⟩, hT⟩ := hJ A hA hAW
  have hfJ : f ∈ J R := by rw [hT R hRA]; exact Submodule.subset_span hfT
  have hfp : f ∈ Desingularization.LogRegularModels.pullback V J S := Submodule.subset_span ⟨R, hR, hdom, hfJ⟩
  rw [h] at hfp
  exact hf0 (eq_zero_of_mem_spanIn_zero hfp)

theorem spanIn_spanIn_of_le {R₁ R' : Subalgebra k K} (h : R₁ ≤ R') (S : Set K) :
    Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R₁ S) = Desingularization.LogRegularModels.spanIn R' S := by
  apply Set.Subset.antisymm
  · have hsub : Desingularization.LogRegularModels.spanIn R₁ S ⊆ Desingularization.LogRegularModels.spanIn R' S := by
      intro x hx
      unfold Desingularization.LogRegularModels.spanIn at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact (Submodule.span R' S).zero_mem
      | add x y _ _ hx hy => exact (Submodule.span R' S).add_mem hx hy
      | smul a x _ hx =>
        have e : a • x = (⟨(a:K), h a.2⟩ : R') • x := by
          rw [Subalgebra.smul_def, Subalgebra.smul_def]
        rw [e]
        exact (Submodule.span R' S).smul_mem _ hx
    unfold Desingularization.LogRegularModels.spanIn at hsub ⊢
    exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr hsub)
  · unfold Desingularization.LogRegularModels.spanIn
    exact SetLike.coe_subset_coe.mpr (Submodule.span_mono Submodule.subset_span)

theorem isPrincipalAt_of_dominates (hI : CoherentIdealProperties k) {V V₁ : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hV₁ : Desingularization.LogRegularModels.IsNormalVariety V₁) (hO : LiesOver V₁ V)
    {J : Desingularization.LogRegularModels.IdealSheaf k K} {R₁ R' : Subalgebra k K} (hR₁ : R₁ ∈ V₁) (hloc : IsLocalSubalgebra R') (hdom : Desingularization.LogRegularModels.Dominates R' R₁)
    (hp : IsPrincipalAt (Desingularization.LogRegularModels.pullback V J) R₁) : IsPrincipalAt (Desingularization.LogRegularModels.pullback V J) R' := by
  obtain ⟨a, ha⟩ := hp
  refine ⟨a, ?_⟩
  rw [← hI.pull_pull (J := J) hV hV₁ hO hloc ⟨R₁, hR₁, hdom⟩, hI.pull_at (J := Desingularization.LogRegularModels.pullback V J) hV₁ hR₁ hloc hdom, ha,
    spanIn_spanIn_of_le hdom.1]

theorem toricResolutionPrincipalizing_of_toricResolution (hT : ToricResolution k) (hL : LocalToricStructure k) (hC : LogBlowupTransitive k) (hN : NormalizedBlowupChartDescription k) (hB : SubalgebraSpectrumProperties k)
    (hI : CoherentIdealProperties k) : ToricResolutionPrincipalizing k := by
  intro K _ _ X π₀ V Js hG hJs
  have hX : Desingularization.LogRegularModels.IsNormalVariety X := hG.1
  have hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀ := hG.2.1
  have hV : Desingularization.LogRegularModels.IsNormalVariety V := hG.2.2.1
  have hJ₀ : Desingularization.LogRegularModels.IsCoherentIdeal V (prodIdeals Js) := isIdealSheaf_prodIdeals hI Js (fun J hJ => (hJs J hJ).1)
  have hJ₀m : ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback X π₀) (prodIdeals Js) R :=
    fun R hR => isMonomialIdeal_prodIdeals hX hπ Js (fun J hJ => (hJs J hJ).2 R hR)
  have hG₁ : IsGoodModelOver X π₀ (Desingularization.LogRegularModels.normalizedBlowup V (prodIdeals Js)) := hL.isGoodModelOver_normalizedBlowup K X π₀ V (prodIdeals Js) hG hJ₀ hJ₀m
  have hV₁ : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup V (prodIdeals Js)) := hG₁.2.2.1
  have hO : LiesOver (Desingularization.LogRegularModels.normalizedBlowup V (prodIdeals Js)) V := fun R' h => exists_dominates_of_mem_normalizedBlowup h
  have hpr₁ : ∀ R₁ ∈ Desingularization.LogRegularModels.normalizedBlowup V (prodIdeals Js), ∀ J ∈ Js, IsPrincipalAt (Desingularization.LogRegularModels.pullback V J) R₁ := by
    intro R₁ hR₁
    obtain ⟨R₀, hR₀, hdom⟩ := exists_dominates_of_mem_normalizedBlowup hR₁
    obtain ⟨g, hg⟩ := (hN.var hV hJ₀).2.2.1 R₁ hR₁
    exact isPrincipalAt_of_pull_prodIdeals_eq_spanIn hI hB hV (isLocalSubalgebra_of_mem_normalizedBlowup hB hR₁) ⟨R₀, hR₀, hdom⟩ Js g (ne_zero_of_pull_eq_spanIn_singleton hV hJ₀ hR₀ hdom hg) hg
  obtain ⟨V', ⟨m, hm, hmm, rfl⟩, hs, hp⟩ := hT K X π₀ (Desingularization.LogRegularModels.normalizedBlowup V (prodIdeals Js)) hG₁
  refine ⟨Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup V (prodIdeals Js)) m, hC K X π₀ V _ _ hG ⟨prodIdeals Js, hJ₀, hJ₀m, rfl⟩ ⟨m, hm, hmm, rfl⟩,
    fun R' hR' => ⟨hs R' hR', fun J hJ => ?_⟩, fun R hR hsR hpR => hp R ?_ hsR⟩
  · obtain ⟨R₁, hR₁, hdom⟩ := exists_dominates_of_mem_normalizedBlowup hR'
    exact isPrincipalAt_of_dominates hI hV hV₁ hO hR₁ (isLocalSubalgebra_of_mem_normalizedBlowup hB hR') hdom (hpr₁ R₁ hR₁ J hJ)
  · exact (hN.of_princ hV hJ₀ hR).mpr (isPrincipalAt_prodIdeals Js (fun J hJ => hpR J hJ))

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals
