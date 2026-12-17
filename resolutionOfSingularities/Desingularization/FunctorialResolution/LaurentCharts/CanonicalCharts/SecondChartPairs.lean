import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.PrimeLocalMembership
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartPieces
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SmoothPairIndependence.AgreementAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartPairs
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.secondChart_agreement_one_direction [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)
    {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (hOK : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C)
    (hH : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain C)
    (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) [IsDomain Γ(Y.variety.X, ⊤)] (P : Ideal Γ(Y.variety.X, ⊤)) [P.IsPrime]
    (b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (hφ₁ : ∀ x, φ₁ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₁.morphism.appTop.hom x))
    (hφ₂ : ∀ x, φ₂ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₂.morphism.appTop.hom x))
    (hNn : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C P (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₁.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ hφ₁))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₂.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ hφ₂)))
    (O₂ O₂' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (L L' : List (FractionRing Γ(W.variety.X, ⊤)))
    (hP : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList R W G C O₂ L) (hP' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList R W G C O₂' L') :
    ∀ a ∈ φ₁ '' {g | g ∈ L}, ∃ b : Γ(Y.variety.X, ⊤), b ∉ P ∧ b • a ∈ Submodule.span
      (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
        φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₂ '' {g | g ∈ L'}) := by
  classical
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨n, fq, bq, Oq, lq, hP⟩ := hP
  obtain ⟨n', fq', bq', Oq', lq', hP'⟩ := hP'
  have hm₁ : ∀ x ∈ O₂, φ₁ x ∈ Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤)))) := fun x hx => Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
  have hm₂ : ∀ x ∈ O₂', φ₂ x ∈ Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤)))) := fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  have hres := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_smul_mem_of_forall_prime (P := P) (Algebra.adjoin Γ(Y.variety.X, ⊤)
      ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤)))))
    (Submodule.span _ (φ₂ '' {g | g ∈ L'})) (φ₁ g) (fun Q hQ hQP => by
      have hex : ∃ q, (⟨φ₁ (fq q), hm₁ _ (hP.1 q).1⟩ : Algebra.adjoin Γ(Y.variety.X, ⊤)
          ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) ∉ Q := by
        by_contra hall
        push Not at hall
        apply hQ.ne_top
        rw [Ideal.eq_top_iff_one]
        have h1 : (1 : Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
            φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) =
            ∑ q, (⟨φ₁ (bq q), hm₁ _ (hP.1 q).2⟩ : Algebra.adjoin Γ(Y.variety.X, ⊤)
              ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) *
              ⟨φ₁ (fq q), hm₁ _ (hP.1 q).1⟩ := by
          apply Subtype.ext
          simp only [OneMemClass.coe_one, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
          rw [← RingHom.map_one φ₁, ← hP.2.1, _root_.map_sum φ₁]
          simp only [RingHom.map_mul]
        rw [h1]
        exact Ideal.sum_mem _ fun q _ => Q.mul_mem_left _ (hall q)
      have hex' : ∃ q, (⟨φ₂ (fq' q), hm₂ _ (hP'.1 q).1⟩ : Algebra.adjoin Γ(Y.variety.X, ⊤)
          ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) ∉ Q := by
        by_contra hall
        push Not at hall
        apply hQ.ne_top
        rw [Ideal.eq_top_iff_one]
        have h1 : (1 : Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
            φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) =
            ∑ q, (⟨φ₂ (bq' q), hm₂ _ (hP'.1 q).2⟩ : Algebra.adjoin Γ(Y.variety.X, ⊤)
              ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) *
              ⟨φ₂ (fq' q), hm₂ _ (hP'.1 q).1⟩ := by
          apply Subtype.ext
          simp only [OneMemClass.coe_one, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
          rw [← RingHom.map_one φ₂, ← hP'.2.1, _root_.map_sum φ₂]
          simp only [RingHom.map_mul]
        rw [h1]
        exact Ideal.sum_mem _ fun q _ => Q.mul_mem_left _ (hall q)
      obtain ⟨q, hq⟩ := hex
      obtain ⟨q', hq'⟩ := hex'
      have hh : φ₁ (fq q) * φ₂ (fq' q') ∈ Algebra.adjoin Γ(Y.variety.X, ⊤)
          ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤)))) :=
        Subalgebra.mul_mem _ (hm₁ _ (hP.1 q).1) (hm₂ _ (hP'.1 q').1)
      have hhQ : (⟨_, hh⟩ : Algebra.adjoin Γ(Y.variety.X, ⊤)
          ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) ∉ Q := by
        intro hm
        have : (⟨_, hh⟩ : Algebra.adjoin Γ(Y.variety.X, ⊤)
            ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) =
            ⟨φ₁ (fq q), hm₁ _ (hP.1 q).1⟩ * ⟨φ₂ (fq' q'), hm₂ _ (hP'.1 q').1⟩ := rfl
        rw [this] at hm
        rcases hQ.mem_or_mem hm with hm | hm
        · exact hq hm
        · exact hq' hm
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.secondChart_spans_agree_at_piece p R W G C hOK hH Y hY P b₁ b₂ φ₁ φ₂ hφ₁ hφ₂ hNn O₂ O₂' L L' (Oq q) (Oq' q') (lq q) (lq' q')
        (fq q) (fq' q') (hP.1 q).1 (hP'.1 q').1 (hP.2.2.1 q) (hP'.2.2.1 q') (hP.2.2.2.1 q) (hP'.2.2.2.1 q')
        (hP.2.2.2.2 q) (hP'.2.2.2.2 q') Q hQP hh hhQ g hg)
  obtain ⟨b, hb, hbm⟩ := hres
  exact ⟨b, hb, (Submodule.restrictScalars_mem _ _ _).1 hbm⟩

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.canonicalPair_of_pinnedSecondChartLists [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)
    (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (hC : _root_.Desingularization.FunctorialResolution.LaurentCharts.HasChainSetting R W G C) :
    ∀ (O₂ O₂' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (L L' : List (FractionRing Γ(W.variety.X, ⊤))),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList R W G C O₂ L → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList R W G C O₂' L' → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCanonicalPair R W w O₂ O₂' L L' := by
  intro O₂ O₂' L L' hP hP'
  obtain ⟨La, Ls, Lb, Le, Nn, ee, hS⟩ := hC
  obtain ⟨⟨hOK, -⟩, -, hCan, hH, -⟩ := hS
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCanonicalPair
  intro K ι Y hY hYd y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂
  haveI := hYd
  have hφ₁' : ∀ x, φ₁ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₁.morphism.appTop.hom x) := hφ₁
  have hφ₂' : ∀ x, φ₂ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₂.morphism.appTop.hom x) := hφ₂
  have hNn₁₂ := (hCan Y hY y hgen b₁ b₂ hb₁ hb₂ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_comp _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ hφ₁'))
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_comp _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ hφ₂'))).1
  have hNn₂₁ := (hCan Y hY y hgen b₂ b₁ hb₂ hb₁ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_comp _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ hφ₂'))
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_comp _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ hφ₁'))).1
  have hT : Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) =
      Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
        φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤)))) := by rw [Set.union_comm]
  have h₂₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.secondChart_agreement_one_direction p R W G C hOK hH Y hY _ b₂ b₁ φ₂ φ₁ hφ₂' hφ₁' hNn₂₁ O₂' O₂ L' L hP' hP
  rw [hT] at h₂₁
  exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.agreeNear_of_forall (L.finite_toSet.image _) (L'.finite_toSet.image _)
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.secondChart_agreement_one_direction p R W G C hOK hH Y hY _ b₁ b₂ φ₁ φ₂ hφ₁' hφ₂' hNn₁₂ O₂ O₂' L L' hP hP') h₂₁

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartPairs
