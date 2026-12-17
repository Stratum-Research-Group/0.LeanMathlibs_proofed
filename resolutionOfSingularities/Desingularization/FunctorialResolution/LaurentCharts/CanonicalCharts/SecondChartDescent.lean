import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AdmissibleCovers
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AwayFromMonomials
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.SecondGeneratorComponents
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.GoodGenerators.SpanDescent
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.PrimeLocalMembership
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorTransfer
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfIntegralClosure
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
import Desingularization.FunctorialResolution.LaurentIntegralClosure.FlatBaseChangeOfCoefficients
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.AgreementAtPrimes
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartDescent
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K' : Type u} [Field K'] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.isIntegral_single_zero (O : Subalgebra k K') (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r))
    (hS : ∀ z ∈ O, (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ S) {x : K'} (hx : IsIntegral O x) :
    IsIntegral S (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : O →+* S := ((AddMonoidAlgebra.singleZeroRingHom : K' →+* AddMonoidAlgebra K' (Fin r → ℤ)).comp
    (algebraMap O K')).codRestrict S (fun z => hS z z.2)
  refine ⟨p.map f, hp.map f, ?_⟩
  rw [Polynomial.eval₂_map]
  have hc : (algebraMap S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)).comp f =
      (AddMonoidAlgebra.singleZeroRingHom : K' →+* AddMonoidAlgebra K' (Fin r → ℤ)).comp (algebraMap O K') := rfl
  rw [hc, show (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
    (AddMonoidAlgebra.singleZeroRingHom : K' →+* AddMonoidAlgebra K' (Fin r → ℤ)) x from rfl,
    ← Polynomial.hom_eval₂, hpx, map_zero]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.isIntegral_of_le {O O' : Subalgebra k K'} (h : O ≤ O') {x : K'} (hx : IsIntegral O x) :
    IsIntegral O' x :=
  hx.map_of_comp_eq (Subalgebra.inclusion h : O →+* O') (RingHom.id K') rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_forall_mem {B L : Type u} [CommRing B] [CommRing L] [Algebra k L] [Algebra B L]
    {R : Subalgebra k L} {R' : Subalgebra B L} (h : ∀ x ∈ R, x ∈ R') {S : Set L} :
    (Submodule.span R S : Set L) ⊆ Submodule.span R' S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have e : (c • a : L) = (⟨c, h c c.2⟩ : R') • a := rfl
    rw [e]
    exact Submodule.smul_mem _ _ ha

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_map_mem_span_image_of_forall {K : Type u} [Field K] [Algebra k K] (Λ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)
    (Y₁ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Ŷ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) (hY : ∀ y ∈ Y₁, Λ y ∈ Ŷ)
    (N₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (N₂ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)
    (h : ∀ x ∈ N₁, c * Λ x ∈ Submodule.span Ŷ N₂) :
    ∀ z ∈ Submodule.span Y₁ (Set.image2 (· * ·) N₁ N₁),
      c ^ 2 * Λ z ∈ Submodule.span Ŷ (Set.image2 (· * ·) N₂ N₂) := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hw
    have e : c ^ 2 * Λ (x * y) = (c * Λ x) * (c * Λ y) := by rw [map_mul]; ring
    rw [e]
    have hm := Submodule.mul_mem_mul (h x hx) (h y hy)
    rw [Submodule.span_mul_span] at hm
    simpa [Set.image2_mul] using hm
  | zero => rw [map_zero, mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add, mul_add]; exact Submodule.add_mem _ ha hb
  | smul y a _ ha =>
    have e : c ^ 2 * Λ (y • a) = Λ y * (c ^ 2 * Λ a) := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; ring
    rw [e]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem (hY y y.2) ha

end

section

variable {k K KB : Type u} [Field k] [Field K] [Field KB] [Algebra k K] [Algebra k KB] {r : ℕ}

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_common_localized_chart (φ₁ φ₂ : K →+* KB) (O O' : Subalgebra k K) (l l' : Fin r → K) (O2s O2 : Subalgebra k KB)
    (hO2s : O2s ≤ O2) (hO'O2 : ∀ o ∈ O', φ₂ o ∈ O2) (e : KB) (he0 : e ≠ 0) (heInt : IsIntegral O2s e)
    (hφO : ∀ x ∈ O, IsIntegral (Algebra.adjoin k ((O2s : Set KB) ∪ {e⁻¹})) (φ₁ x))
    (hr₁ : ∀ D, IsIntegral (Algebra.adjoin k ((O2s : Set KB) ∪ {e⁻¹})) (φ₁ (l D) / φ₂ (l' D)))
    (hr₂ : ∀ D, IsIntegral (Algebra.adjoin k ((O2s : Set KB) ∪ {e⁻¹})) (φ₂ (l' D) / φ₁ (l D)))
    (hl0 : ∀ D, φ₁ (l D) ≠ 0) (hl0' : ∀ D, φ₂ (l' D) ≠ 0) :
    (single 0 e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D)) ∧
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D))) e 0) ∧
    (∀ z ∈ O2, (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D))) e 0) ∧
    (∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l, AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D))) e 0) ∧
    (∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l', AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ y ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D))) e 0) := by
  have hO2Y2 : ∀ z ∈ O2, (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D)) := fun z hz =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart O2 _ (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨z, hz, rfl⟩))))
  have heY2 : (single 0 e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D)) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_integrallyClosedIn O2 _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.isIntegral_single_zero O2 _ hO2Y2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.isIntegral_of_le hO2s heInt))
  have hY2Ŷ : ∀ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D)), z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D))) e 0 :=
    fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hŶc : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D))) e 0) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_integrallyClosedIn O2 _) he0 heY2
  have hO2eŶ : ∀ z ∈ Algebra.adjoin k ((O2s : Set KB) ∪ {e⁻¹}),
      (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D))) e 0 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact hY2Ŷ _ (hO2Y2 _ (hO2s hy))
      · rw [Set.mem_singleton_iff.1 hy]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_inv_mem_awayFromMonomial _ e
    | algebraMap c => exact hY2Ŷ _ (hO2Y2 _ (O2.algebraMap_mem c))
    | add a b _ _ ha hb => rw [single_add]; exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb =>
      have : (single 0 (a * b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) = single 0 a * single 0 b := by rw [single_mul_single, add_zero]
      rw [this]; exact Subalgebra.mul_mem _ ha hb
  have hgen2 : ∀ D, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D))) e 0 ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (φ₂ (l' D))⁻¹ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D))) e 0 ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (φ₂ (l' D)) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O2 (fun D => φ₂ (l' D))) e 0 := fun D =>
    ⟨hY2Ŷ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart O2 _ (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨D, rfl⟩))))),
     hY2Ŷ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart O2 _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩)))),
     hY2Ŷ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart O2 _ (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩)))⟩
  refine ⟨heY2, hŶc, fun z hz => hY2Ŷ _ (hO2Y2 z hz), ?_, ?_⟩
  · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_normalizedLaurentChart_mem_of_generators φ₁ O l _ hŶc (fun o ho => hŶc _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.isIntegral_single_zero _ _ hO2eŶ (hφO o ho)))
      (fun D => (hgen2 D).1) (fun D => ?_) (fun D => ?_)
    · rw [map_inv₀, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.weightTwoMonomial_inv_eq_mul_ratio D (hl0 D) (hl0' D)]
      exact Subalgebra.mul_mem _ (hŶc _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.isIntegral_single_zero _ _ hO2eŶ (hr₂ D))) (hgen2 D).2.1
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.inverseSquareMonomial_eq_mul_ratio D (hl0' D)]
      exact Subalgebra.mul_mem _ (hŶc _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.isIntegral_single_zero _ _ hO2eŶ (hr₁ D))) (hgen2 D).2.2
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_normalizedLaurentChart_mem_of_generators φ₂ O' l' _ hŶc (fun o ho => hY2Ŷ _ (hO2Y2 _ (hO'O2 o ho)))
      (fun D => (hgen2 D).1) (fun D => by rw [map_inv₀]; exact (hgen2 D).2.1) (fun D => (hgen2 D).2.2)

end

section

variable {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] {k : Type u} [Field k]
  [Algebra k (FractionRing A)] [Algebra k (FractionRing B)] {r : ℕ}

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.descend_secondChart_span (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hH : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain C) (hnnX : ∀ i l, C.centerGenerator i l ∈ C.chartAlgebra i)
    (O' : Subalgebra k (FractionRing A)) (l' : Fin r → FractionRing A)
    (hB₂ : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')
    (G₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (a₂ : Fin C.chartCount → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hG₂0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂ ≠ 0)
    (hG₂h : ∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree G₂ m) (ha₂ : ∀ i, a₂ i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')
    (hy₂ : ∀ i, ∃ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l', _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y = C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂)⁻¹)
    (hs₂ : ∑ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a₂ i) * (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G₂)⁻¹) = 1)
    (L' : List (FractionRing A))
    (hsp' : (Submodule.span O' {g | g ∈ L'} : Set (FractionRing A)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')))
    (φ₂ : FractionRing A →+* FractionRing B) (Bs : Set (FractionRing B)) (O2 : Subalgebra k (FractionRing B))
    (hBs : Bs ⊆ O2) (hO'O2 : ∀ o ∈ O', φ₂ o ∈ O2) (w : FractionRing B)
    (hw : (single 0 w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l'))
      (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')))) :
    w ∈ Submodule.span O2 (φ₂ '' {g | g ∈ L'}) := by
  have himg : Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentMap φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) =
      (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) ''
        Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, by beta_reduce; rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom, map_mul]⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by beta_reduce; rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom, map_mul]⟩
  have hNgr := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.component_mem_secondGeneratorSet C hH hnnX (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_isGraded O' l')
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_integrallyClosedIn O' l') hB₂ G₂ a₂ hG₂0 hG₂h ha₂ hy₂ hs₂
  have hdesc := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_span_adjoin_of_mem_span_baseChange φ₂ Bs (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_isGraded O' l') (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) hNgr w
    (by rw [← himg]; exact hw)
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_le_of_subset_span (Algebra.adjoin_le hBs) ?_ hdesc
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ∈ (Submodule.span O' {g | g ∈ L'} : Set (FractionRing A)) := by rw [hsp']; exact hz
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_span_image (A := k) (B := k) O' O2 φ₂ hO'O2 _ z hz'

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartDescent
