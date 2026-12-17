import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AdmissibleCovers
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AwayFromMonomials
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.PrimeLocalMembership
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartDescent
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorTransfer
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.ChartSandwich
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfIntegralClosure
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartPieces
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

section

variable {B L : Type u} [CommRing B] [Field L] [Algebra B L] {k' : Type u} [Field k'] [Algebra k' L]

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_smul_mem_span_of_localized_power (T : Subalgebra B L) (P : Ideal B) (Q : Ideal T) [hQ : Q.IsPrime]
    (hQP : Q.comap (algebraMap B T) ≤ P) (sY : B) (hsP : sY ∉ P) {hv : L} (hh : hv ∈ T) (hhQ : (⟨hv, hh⟩ : T) ∉ Q)
    (hv0 : hv ≠ 0) (e : L) (he : e ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv T hv)
    (hei : e⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv T hv) (he0 : e ≠ 0) (z : L) (S : Set L)
    (O2 : Subalgebra k' L) (hO2 : ∀ x ∈ O2, x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv T hv) (N : ℕ)
    (hw : e ^ N * ((algebraMap B L sY) ^ 2 * z) ∈ Submodule.span O2 S) :
    ∃ m : T, m ∉ Q ∧ m • z ∈ Submodule.span T S := by
  have hw2 : e ^ N * ((algebraMap B L sY) ^ 2 * z) ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv T hv) S := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_forall_mem hO2 hw
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_adjoinInverse hh hv0 hw2
  obtain ⟨t1, ht1, a1, hea⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hh hv0).1 he
  obtain ⟨t2, ht2, a2, hea2⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hh hv0).1 hei
  have ht1e : t1 = e * hv ^ a1 := by
    rw [hea, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hv0), mul_one]
  have ht2e : t2 = e⁻¹ * hv ^ a2 := by
    rw [hea2, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hv0), mul_one]
  refine ⟨(⟨hv, hh⟩ : T) ^ M * (⟨t1, ht1⟩ : T) ^ N * (algebraMap B T sY) ^ 2, ?_, ?_⟩
  · have hsQ : algebraMap B T sY ∉ Q := fun hm => hsP (hQP hm)
    have ht1Q : (⟨t1, ht1⟩ : T) ∉ Q := by
      intro hm
      have hmul : (⟨t1, ht1⟩ : T) * ⟨t2, ht2⟩ = (⟨hv, hh⟩ : T) ^ (a1 + a2) := by
        apply Subtype.ext
        show t1 * t2 = hv ^ (a1 + a2)
        rw [ht1e, ht2e, pow_add]
        field_simp
      have hm' := Q.mul_mem_right (⟨t2, ht2⟩ : T) hm
      rw [hmul] at hm'
      exact hhQ (hQ.mem_of_pow_mem _ hm')
    intro hm
    rcases hQ.mem_or_mem hm with hm | hm
    · rcases hQ.mem_or_mem hm with hm | hm
      · exact hhQ (hQ.mem_of_pow_mem _ hm)
      · exact ht1Q (hQ.mem_of_pow_mem _ hm)
    · exact hsQ (hQ.mem_of_pow_mem _ hm)
  · have e3 : ((⟨hv, hh⟩ : T) ^ M * (⟨t1, ht1⟩ : T) ^ N * (algebraMap B T sY) ^ 2) • z =
        hv ^ (a1 * N) * (hv ^ M * (e ^ N * ((algebraMap B L sY) ^ 2 * z))) := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      show (hv ^ M * t1 ^ N * (algebraMap B L sY) ^ 2) * z = _
      rw [ht1e, mul_pow, ← pow_mul]
      ring
    rw [e3]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (T.pow_mem hh _) hM

end

variable {k : Type u} [Field k] {s j : ℕ}

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.secondChart_spans_agree_at_piece [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)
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
    (O O' : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l l' : Fin G.rank → FractionRing Γ(W.variety.X, ⊤))
    (f f' : FractionRing Γ(W.variety.X, ⊤)) (hf : f ∈ O₂) (hf' : f' ∈ O₂')
    (hOe : O = Algebra.adjoin k ((O₂ : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {f⁻¹}))
    (hOe' : O' = Algebra.adjoin k ((O₂' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {f'⁻¹}))
    (hA : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l) (hA' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O' l')
    (hsp : (Submodule.span O {g | g ∈ L} : Set (FractionRing Γ(W.variety.X, ⊤))) = _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)))
    (hsp' : (Submodule.span O' {g | g ∈ L'} : Set (FractionRing Γ(W.variety.X, ⊤))) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')))
    (Q : Ideal (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤)))))) [hQ : Q.IsPrime]
    (hQP : Q.comap (algebraMap Γ(Y.variety.X, ⊤) _) ≤ P)
    (hh : φ₁ f * φ₂ f' ∈ Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤)))))
    (hhQ : (⟨_, hh⟩ : Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) ∉ Q)
    (g : FractionRing Γ(W.variety.X, ⊤)) (hg : g ∈ L) :
    ∃ m : Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤)))), m ∉ Q ∧
      m • φ₁ g ∈ Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
        φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₂ '' {g | g ∈ L'}) := by
  classical
  haveI : IsAffine W.variety.X := G.isAffine
  haveI : IsAffine Y.variety.X := hY
  have hb₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ hφ₁
  have hb₂ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ hφ₂
  obtain ⟨hcc, hunit, hnn, -, -, -, -, hov, -⟩ := hOK
  obtain ⟨sY, hsP, hsY⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_common_denominator_of_secondGenerators C _ _ hNn
  obtain ⟨hAO, G₁, a₁, hG₁0, -, ha₁, hy₁, hs₁⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_chart_cover_of_admissible R W G C hcc O l hA
  obtain ⟨hAO', G₂, a₂, hG₂0, hG₂h, ha₂, hy₂, hs₂⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_chart_cover_of_admissible R W G C hcc O' l' hA'
  have hB₁ : ∀ a : Γ(W.variety.X, ⊤), (single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ G.rank) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
    fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart O l (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hAO a, rfl⟩))))
  have hB₂ : ∀ a : Γ(W.variety.X, ⊤), (single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ G.rank) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l' :=
    fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart O' l' (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hAO' a, rfl⟩))))
  obtain ⟨e, he0, heInt, heT, heiT, hφO, hrat⟩ :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.chart_sandwich_perfect_field p R W G Y hY b₁ b₂ φ₁ φ₂ hφ₁ hφ₂ O O' l l' hA hA'
  have hl0 : ∀ D, l D ≠ 0 := by
    have hA2 := hA
    obtain ⟨-, hl, -⟩ := hA2
    exact hl
  have hl0' : ∀ D, l' D ≠ 0 := by
    have hA2 := hA'
    obtain ⟨-, hl, -⟩ := hA2
    exact hl
  have hφl : ∀ D, φ₁ (l D) ≠ 0 := fun D => (map_ne_zero φ₁).2 (hl0 D)
  have hφl' : ∀ D, φ₂ (l' D) ≠ 0 := fun D => (map_ne_zero φ₂).2 (hl0' D)
  have hO'O2 : ∀ o ∈ O', φ₂ o ∈ Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
      (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
        {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹})) :=
    fun o ho => Algebra.subset_adjoin (Or.inl ⟨o, ho, rfl⟩)
  obtain ⟨heY2, hŶc, hO2Ŷ, h₁, h₂⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_common_localized_chart φ₁ φ₂ O O' l l' _ _
    (Algebra.adjoin_mono (Set.union_subset_union_right _ Set.subset_union_left)) hO'O2 e he0 heInt hφO
    (fun D => (hrat D).2.2.1) (fun D => (hrat D).2.2.2) hφl hφl'
  have hBŶ : ∀ b : Γ(Y.variety.X, ⊤), (single 0 (algebraMap _ (FractionRing Γ(Y.variety.X, ⊤)) b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ G.rank) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
        (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
          {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}))) (fun D => φ₂ (l' D))) e 0 :=
    fun b => hO2Ŷ _ (Algebra.subset_adjoin (Or.inr (Or.inl ⟨b, rfl⟩)))
  have hNnT := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.secondGenerators_transfer C (fun i l => (hnn i l).1) hov (fun i => (hunit i).ne_zero) b₁.morphism.appTop.hom
    b₂.morphism.appTop.hom hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ sY (fun i i' => (hsY i i').1) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') hB₁ hB₂
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_integrallyClosedIn O' l') G₁ a₁ hG₁0 ha₁ hy₁ hs₁ G₂ a₂ hG₂0 ha₂ hy₂ hs₂ _ hŶc hBŶ h₁ h₂
  have hgs : (single 0 g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
      (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l))) := by
    have : g ∈ (Submodule.span O {g | g ∈ L} : Set (FractionRing Γ(W.variety.X, ⊤))) := Submodule.subset_span hg
    rw [hsp] at this
    exact this
  have hsq := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_map_mem_span_image_of_forall (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) _ h₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l'))
    (single 0 (algebraMap _ (FractionRing Γ(Y.variety.X, ⊤)) sY)) hNnT _ hgs
  have e1 : (single 0 (algebraMap _ (FractionRing Γ(Y.variety.X, ⊤)) sY) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank) ^ 2 *
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₁ (single 0 g) = single 0 ((algebraMap _ (FractionRing Γ(Y.variety.X, ⊤)) sY) ^ 2 * φ₁ g) := by
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap, AddMonoidAlgebra.mapRingHom_single, single_pow, single_mul_single, smul_zero, add_zero]
  rw [e1] at hsq
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_awayFromMonomial he0 heY2 hsq
  have e2 : (single 0 e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank) ^ N *
      single 0 ((algebraMap _ (FractionRing Γ(Y.variety.X, ⊤)) sY) ^ 2 * φ₁ g) =
      single 0 (e ^ N * ((algebraMap _ (FractionRing Γ(Y.variety.X, ⊤)) sY) ^ 2 * φ₁ g)) := by
    rw [single_pow, single_mul_single, smul_zero, add_zero]
  rw [e2] at hN
  have hbc : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
      {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
        (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
          {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}))) (fun D => φ₂ (l' D)) := by
    have hIcl := _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_integralClosure_laurentChart k s W Y b₂ φ₂ hφ₂ 1 one_ne_zero G.rank (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O' l')
      (fun x => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hAO' x, rfl⟩))))
    exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_normalizedLaurentChart φ₂ _ (fun c => Or.inl ⟨_, (hφ₂ _).symm⟩) O' l' hIcl
  have hstep := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.descend_secondChart_span C hH (fun i l => (hnn i l).1) O' l' hB₂ G₂ a₂ hG₂0 hG₂h ha₂ hy₂ hs₂ L' hsp' φ₂ _ _
    (fun z hz => Algebra.subset_adjoin (Or.inr hz)) hO'O2 _ (by rw [hbc]; exact hN)
  have hv0 : φ₁ f * φ₂ f' ≠ 0 := by
    intro h0
    apply hhQ
    have : (⟨_, hh⟩ : Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) = 0 := Subtype.ext h0
    rw [this]; exact Q.zero_mem
  have hT1 : ∀ x ∈ O₂, φ₁ x ∈ Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤)))) := fun x hx => Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
  have hT2 : ∀ x ∈ O₂', φ₂ x ∈ Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤)))) := fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  have hloc := fun z hz => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv (Algebra.adjoin Γ(Y.variety.X, ⊤)
    ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₁ f * φ₂ f')
    (x := z) hz
  have hinv₁ : (φ₁ f)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv
      (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₁ f * φ₂ f') := by
    have : (φ₁ f)⁻¹ = φ₂ f' * (φ₁ f * φ₂ f')⁻¹ := by
      have h2 : φ₂ f' ≠ 0 := right_ne_zero_of_mul hv0
      field_simp
    rw [this]
    exact Subalgebra.mul_mem _ (hloc _ (hT2 _ hf')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)
  have hinv₂ : (φ₂ f')⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv
      (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₁ f * φ₂ f') := by
    have : (φ₂ f')⁻¹ = φ₁ f * (φ₁ f * φ₂ f')⁻¹ := by
      have h1 : φ₁ f ≠ 0 := left_ne_zero_of_mul hv0
      field_simp
    rw [this]
    exact Subalgebra.mul_mem _ (hloc _ (hT1 _ hf)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)
  have hside : ∀ (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
      (O₀ : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (f₀ : FractionRing Γ(W.variety.X, ⊤)),
      (∀ x ∈ O₀, φ x ∈ Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
        φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) →
      (φ f₀)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv
        (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
        φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₁ f * φ₂ f') →
      ∀ z ∈ Algebra.adjoin k ((O₀ : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {f₀⁻¹}),
        φ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv
          (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
          φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₁ f * φ₂ f') := by
    intro φ O₀ f₀ hO₀ hinv z hz
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact hloc _ (hO₀ y hy)
      · rw [Set.mem_singleton_iff.1 hy, map_inv₀]; exact hinv
    | algebraMap c =>
      have hc : algebraMap k (FractionRing Γ(W.variety.X, ⊤)) c ∈ O₀ := O₀.algebraMap_mem _
      exact hloc _ (hO₀ _ hc)
    | add a b _ _ ha hb => rw [RingHom.map_add]; exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => rw [RingHom.map_mul]; exact Subalgebra.mul_mem _ ha hb
  have hO2T : ∀ z ∈ Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
      (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
        {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹})),
      z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv
        (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
        φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₁ f * φ₂ f') := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨o, ho, rfl⟩ | hy
      · rw [hOe'] at ho
        exact hside φ₂ O₂' f' hT2 hinv₂ o ho
      · rcases hy with ⟨b, rfl⟩ | hy
        · exact hloc _ (Subalgebra.algebraMap_mem _ b)
        · rw [Set.mem_singleton_iff.1 hy, map_one, inv_one]; exact Subalgebra.one_mem _
    | algebraMap c => exact hloc _ (Subalgebra.algebraMap_mem _ _)
    | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
  have hT12 : ∀ z ∈ Algebra.adjoin k (φ₁ '' (O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
      φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)))),
      z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv
        (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (O₂ : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
        φ₂ '' (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₁ f * φ₂ f') := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with (⟨o, ho, rfl⟩ | ⟨o, ho, rfl⟩) | ⟨b, rfl⟩
      · rw [hOe] at ho
        exact hside φ₁ O₂ f hT1 hinv₁ o ho
      · rw [hOe'] at ho
        exact hside φ₂ O₂' f' hT2 hinv₂ o ho
      · exact hloc _ (Subalgebra.algebraMap_mem _ b)
    | algebraMap c => exact hloc _ (Subalgebra.algebraMap_mem _ _)
    | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_smul_mem_span_of_localized_power _ P Q hQP sY hsP hh hhQ hv0 e (hT12 e heT) (hT12 e⁻¹ heiT) he0 (φ₁ g) _ _ hO2T N hstep

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartPieces
