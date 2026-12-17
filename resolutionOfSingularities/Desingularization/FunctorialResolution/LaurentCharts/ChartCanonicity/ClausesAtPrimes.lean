import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.PrimeLocalMembership
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.ThirdChartReduction
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SmoothPairIndependence.AgreementAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.ClausesAtPrimes
universe u

section

open AlgebraicGeometry

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.NormalizedClauseAtPrimes : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)), _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain C →
    ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) [IsDomain Γ(Y.variety.X, ⊤)] (P : Ideal Γ(Y.variety.X, ⊤)) [P.IsPrime]
      (b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
      (hφ₁ : ∀ x, φ₁ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₁.morphism.appTop.hom x))
      (hφ₂ : ∀ x, φ₂ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₂.morphism.appTop.hom x)),
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C P (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₁.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ hφ₁))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₂.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ hφ₂)) →
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeNear C P (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₁.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ hφ₁))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₂.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ hφ₂)) →
      ∀ (C3 C3' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (L L' : List (FractionRing Γ(W.variety.X, ⊤)))
        (O O' : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l l' : Fin G.rank → FractionRing Γ(W.variety.X, ⊤))
        (Gn Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) (cn cn' : FractionRing Γ(W.variety.X, ⊤))
        (nn nn' : Fin G.rank → ℤ), _root_.Desingularization.FunctorialResolution.LaurentCharts.IsThirdChartDatum R W G C C3 O l Gn cn nn → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsThirdChartDatum R W G C C3' O' l' Gn' cn' nn' →
      ∀ (h h' : FractionRing Γ(W.variety.X, ⊤)), h ∈ C3 → h' ∈ C3' →
        (Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {h⁻¹}))
          {g | g ∈ L} : Set (FractionRing Γ(W.variety.X, ⊤))) =
          _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) h) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) h)) →
        (Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((C3' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {h'⁻¹}))
          {g | g ∈ L'} : Set (FractionRing Γ(W.variety.X, ⊤))) =
          _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') h') (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') h')) →
      ∀ (Q : Ideal (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
          φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤)))))) [Q.IsPrime],
        Q.comap (algebraMap Γ(Y.variety.X, ⊤) _) ≤ P →
      ∀ (hhT : φ₁ h * φ₂ h' ∈ Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
          φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤))))),
        (⟨_, hhT⟩ : Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
          φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤))))) ∉ Q →
      ∀ g ∈ L, ∃ m : Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
          φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤)))), m ∉ Q ∧
        m • φ₁ g ∈ Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
          φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₂ '' {g | g ∈ L'})

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.exists_not_mem_of_sum_mul_eq_one {B L : Type u} [CommRing B] [Field L] [Algebra B L] (T : Subalgebra B L)
    (Q : Ideal T) [hQ : Q.IsPrime] {n : ℕ} (f b : Fin n → L) (hf : ∀ q, f q ∈ T) (hb : ∀ q, b q ∈ T)
    (h1 : ∑ q, b q * f q = 1) : ∃ q, (⟨f q, hf q⟩ : T) ∉ Q := by
  by_contra hall
  push Not at hall
  apply hQ.ne_top
  rw [Ideal.eq_top_iff_one]
  have e : (1 : T) = ∑ q, (⟨b q, hb q⟩ : T) * ⟨f q, hf q⟩ := by
    apply Subtype.ext
    simp only [OneMemClass.coe_one, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
    exact h1.symm
  rw [e]
  exact Ideal.sum_mem _ fun q _ => Q.mul_mem_left _ (hall q)

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.canonical_pair_one_direction (hAt : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.NormalizedClauseAtPrimes.{u}) [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (hOK : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C)
    (hH : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain C)
    (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) [IsDomain Γ(Y.variety.X, ⊤)] (P : Ideal Γ(Y.variety.X, ⊤)) [P.IsPrime]
    (b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (hφ₁ : ∀ x, φ₁ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₁.morphism.appTop.hom x))
    (hφ₂ : ∀ x, φ₂ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₂.morphism.appTop.hom x))
    (hNn : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C P (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₁.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ hφ₁))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₂.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ hφ₂)))
    (hJJ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeNear C P (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₁.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ hφ₁))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₂.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ hφ₂)))
    (C3 C3' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (L L' : List (FractionRing Γ(W.variety.X, ⊤)))
    (hP : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList R W G C C3 L) (hP' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList R W G C C3' L') :
    ∀ a ∈ φ₁ '' {g | g ∈ L}, ∃ b : Γ(Y.variety.X, ⊤), b ∉ P ∧ b • a ∈ Submodule.span
      (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
        φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₂ '' {g | g ∈ L'}) := by
  classical
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨O, l, Gn, cn, nn, hD, n, hq, bq, hP⟩ := hP
  obtain ⟨O', l', Gn', cn', nn', hD', n', hq', bq', hP'⟩ := hP'
  have hm₁ : ∀ x ∈ C3, φ₁ x ∈ Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤)))) := fun x hx => Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
  have hm₂ : ∀ x ∈ C3', φ₂ x ∈ Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤)))) := fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  have hres := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_smul_mem_of_forall_prime (P := P) (Algebra.adjoin Γ(Y.variety.X, ⊤)
      ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤)))))
    (Submodule.span _ (φ₂ '' {g | g ∈ L'})) (φ₁ g) (fun Q hQ hQP => by
      obtain ⟨q, hqQ⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.exists_not_mem_of_sum_mul_eq_one _ Q (fun q => φ₁ (hq q)) (fun q => φ₁ (bq q))
        (fun q => hm₁ _ (hP.1 q).1) (fun q => hm₁ _ (hP.1 q).2)
        (by rw [← RingHom.map_one φ₁, ← hP.2.1, _root_.map_sum φ₁]; simp only [RingHom.map_mul])
      obtain ⟨q', hqQ'⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.exists_not_mem_of_sum_mul_eq_one _ Q (fun q => φ₂ (hq' q)) (fun q => φ₂ (bq' q))
        (fun q => hm₂ _ (hP'.1 q).1) (fun q => hm₂ _ (hP'.1 q).2)
        (by rw [← RingHom.map_one φ₂, ← hP'.2.1, _root_.map_sum φ₂]; simp only [RingHom.map_mul])
      have hh : φ₁ (hq q) * φ₂ (hq' q') ∈ Algebra.adjoin Γ(Y.variety.X, ⊤)
          ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤)))) :=
        Subalgebra.mul_mem _ (hm₁ _ (hP.1 q).1) (hm₂ _ (hP'.1 q').1)
      have hhQ : (⟨_, hh⟩ : Algebra.adjoin Γ(Y.variety.X, ⊤)
          ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤))))) ∉ Q := by
        intro hm
        have : (⟨_, hh⟩ : Algebra.adjoin Γ(Y.variety.X, ⊤)
            ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤))))) =
            ⟨φ₁ (hq q), hm₁ _ (hP.1 q).1⟩ * ⟨φ₂ (hq' q'), hm₂ _ (hP'.1 q').1⟩ := rfl
        rw [this] at hm
        rcases hQ.mem_or_mem hm with hm | hm
        · exact hqQ hm
        · exact hqQ' hm
      exact hAt k p s j R W w G C hOK hH Y hY P b₁ b₂ φ₁ φ₂ hφ₁ hφ₂ hNn hJJ C3 C3' L L' O O' l l' Gn Gn' cn cn'
        nn nn' hD hD' (hq q) (hq' q') (hP.1 q).1 (hP'.1 q').1 (hP.2.2 q) (hP'.2.2 q') Q hQP hh hhQ g hg)
  obtain ⟨b, hb, hbm⟩ := hres
  exact ⟨b, hb, (Submodule.restrictScalars_mem _ _ _).1 hbm⟩

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.canonical_pair_of_normalizedClauseAtPrimes (hAt : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.NormalizedClauseAtPrimes.{u}) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.ThirdChartPairsCanonical.{u} := by
  intro k _ _ p _ _ s j R W w G
  let _ := G.isDomain
  intro C hC C3 C3' L L' hP hP'
  obtain ⟨La, Ls, Lb, Le, Nn, ee, hS⟩ := hC
  obtain ⟨⟨hOK, -⟩, -, hCan, hH, -⟩ := hS
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCanonicalPair
  intro K ι Y hY hYd y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂
  haveI := hYd
  have hφ₁' : ∀ x, φ₁ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₁.morphism.appTop.hom x) := hφ₁
  have hφ₂' : ∀ x, φ₂ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₂.morphism.appTop.hom x) := hφ₂
  have h₁₂ := hCan Y hY y hgen b₁ b₂ hb₁ hb₂ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_comp _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ hφ₁'))
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_comp _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ hφ₂'))
  have h₂₁ := hCan Y hY y hgen b₂ b₁ hb₂ hb₁ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_comp _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ hφ₂'))
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_comp _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ hφ₁'))
  have hT : Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) =
      Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
        φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤)))) := by rw [Set.union_comm]
  have d₂₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.canonical_pair_one_direction hAt p R W G C hOK hH Y hY _ b₂ b₁ φ₂ φ₁ hφ₂' hφ₁' h₂₁.1 h₂₁.2 C3' C3 L' L hP' hP
  rw [hT] at d₂₁
  exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.agreeNear_of_forall (L.finite_toSet.image _) (L'.finite_toSet.image _)
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.canonical_pair_one_direction hAt p R W G C hOK hH Y hY _ b₁ b₂ φ₁ φ₂ hφ₁' hφ₂' h₁₂.1 h₁₂.2 C3 C3' L L' hP hP') d₂₁

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.ClausesAtPrimes
