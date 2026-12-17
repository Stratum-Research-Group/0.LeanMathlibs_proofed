import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.DegreeZeroSaturation
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.Saturation
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.ChartSpans
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.GeneratorIdeals
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.HomogeneousDecomposition
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.LinkedProducts
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.LocalizedSpans
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.SquareMembership
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.AssemblyOfSpans
universe u

section

open AddMonoidAlgebra

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

private theorem mul_mem_span_of_mem {R₁ : Type*} [CommSemiring R₁] [Algebra R₁ (FractionRing A)] (B : Subalgebra R₁ (FractionRing A))
    {a w : FractionRing A} (ha : a ∈ B) {s : Set (FractionRing A)} (hw : w ∈ Submodule.span B s) :
    a * w ∈ Submodule.span B s := by
  have e : a * w = (⟨a, ha⟩ : B) • w := by rw [Subalgebra.smul_def, smul_eq_mul]
  rw [e]; exact Submodule.smul_mem _ _ hw

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.exists_chart_cover_of_glued_generators (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (X2 : Subalgebra A (FractionRing A))
    (hk : ∀ c : k, algebraMap k (FractionRing A) c ∈ X2)
    {n : ℕ} (f b : Fin n → FractionRing A) (O : Fin n → Subalgebra k (FractionRing A))
    (l : Fin n → Fin r → FractionRing A) (Gn : Fin n → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hfb : ∀ q, f q ∈ X2 ∧ b q ∈ X2) (hsum : ∑ q, b q * f q = 1)
    (hO : ∀ q, O q = Algebra.adjoin k ((X2 : Set (FractionRing A)) ∪ {(f q)⁻¹}))
    (hl : ∀ q D, l q D ≠ 0) (hlO : ∀ q D, l q D ∈ O q)
    (hic : ∀ q (x : FractionRing A), IsIntegral (O q) x → x ∈ O q) (hfg : ∀ q, (O q).FG)
    (hGfin : ∀ q, (Gn q).Finite) (hGne : ∀ q, (Gn q).Nonempty)
    (hGmon : ∀ q, ∀ g ∈ Gn q, ∃ (m : Fin r → ℤ) (c : FractionRing A), c ≠ 0 ∧ g = single m c)
    (hGY : ∀ q, Gn q ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))
    (hGsp : ∀ q, (Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (Gn q) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)))
    (hGlk : ∀ q (m : Fin r → ℤ) (c : FractionRing A), single m c ∈ Gn q → c ≠ 0 →
      _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (Gn q) c m) (fun D => (l q D)⁻¹))
    (hcomp : ∀ q q' (z : FractionRing A), z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))) →
      ∃ γ : FractionRing A, γ ≠ 0 ∧ γ⁻¹ ∈ O q ∧
        ∃ M : ℕ, γ ^ M * z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q')))) :
    ∃ L : List (FractionRing A), L ≠ [] ∧ (∀ g ∈ L, g ∈ X2 ∧ g ≠ 0) ∧
      (∀ z : FractionRing A, (∀ q, z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)))) →
        z ∈ Submodule.span X2 {g | g ∈ L}) ∧
      (∀ q, (Submodule.span (O q) {g | g ∈ L} : Set (FractionRing A)) =
        _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)))) ∧
      ∀ idx < L.length, ∃ (q : Fin n) (Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (cn : FractionRing A) (nn : Fin r → ℤ),
        Gn'.Finite ∧ (∀ g ∈ Gn', ∃ (m : Fin r → ℤ) (c : FractionRing A), c ≠ 0 ∧ g = single m c) ∧
        Gn' ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q) ∧ cn ≠ 0 ∧ single nn cn ∈ Gn' ∧
        Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) Gn' = Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))
          (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)))) ∧
        (∀ z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (Set.image2 (· * ·) (Gn q) (Gn q)),
          z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) Gn') ∧
        _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) Gn' cn nn) (fun D => (l q D)⁻¹) ∧
        (fun x => single 0 x) '' (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X2 : Set (FractionRing A)) {g | g ∈ L} (L.getD idx 1) :
          Set (FractionRing A)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) Gn' cn nn) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
  classical
  have hJI : ∀ q z, z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))) ↔
      (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
        Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (Set.image2 (· * ·) (Gn q) (Gn q)) :=
    fun q z => _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_degreeZeroSquare_iff C _ (Gn q) (hGsp q) z
  have hXO : ∀ q, ∀ x ∈ X2, x ∈ O q := fun q x hx => by rw [hO q]; exact Algebra.subset_adjoin (Or.inl hx)
  have hfO : ∀ q, (f q)⁻¹ ∈ O q := fun q => by rw [hO q]; exact Algebra.subset_adjoin (Or.inr rfl)
  have hJm : ∀ q (o z : FractionRing A), o ∈ O q → z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))) →
      o * z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))) :=
    fun q o z ho hz => (hJI q _).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.constant_mul_mem_span (O q) (l q) ho ((hJI q z).1 hz))
  have hloc : ∀ q, ∀ y ∈ O q, ∃ M : ℕ, f q ^ M * y ∈ X2 := fun q y hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.exists_pow_mul_mem_of_adjoin_inv X2 hk (hfb q).1 y (hO q ▸ hy)
  have hcf : ∀ q q' (z : FractionRing A), z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))) →
      ∃ M : ℕ, f q ^ M * z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q'))) := by
    intro q q' z hz
    obtain ⟨γ, hγ0, hγi, M, hM⟩ := hcomp q q' z hz
    obtain ⟨N, hN⟩ := hloc q _ hγi
    refine ⟨N * M, ?_⟩
    have e : f q ^ (N * M) * z = (f q ^ N * γ⁻¹) ^ M * (γ ^ M * z) := by
      rw [mul_pow, ← pow_mul, inv_pow]; field_simp
    rw [e]; exact hJm q' _ _ (hXO q' _ (X2.pow_mem hN M)) hM
  have hc0 : ∀ q q' (z : FractionRing A), z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))) → f q = 0 →
      z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q'))) := by
    intro q q' z hz h0
    obtain ⟨γ, hγ0, hγi, M, hM⟩ := hcomp q q' z hz
    have hγX := _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_of_adjoin_inv_zero X2 hk h0 _ (hO q ▸ hγi)
    have e : z = (γ⁻¹) ^ M * (γ ^ M * z) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hγ0), one_mul]
    rw [e]; exact hJm q' _ _ (hXO q' _ (X2.pow_mem hγX M)) hM
  have hmono : ∀ q q' (z : FractionRing A) (M M' : ℕ), M ≤ M' →
      f q ^ M * z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q'))) →
      f q ^ M' * z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q'))) := by
    intro q q' z M M' h hM
    have e : f q ^ M' * z = f q ^ (M' - M) * (f q ^ M * z) := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
    rw [e]; exact hJm q' _ _ (hXO q' _ (X2.pow_mem (hfb q).1 _)) hM
  choose Lq hLne hLprod hLspan using fun q => _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.exists_generators_of_span_mul (O q) (l q) (hl q) (hlO q) (hic q) (hfg q) (Gn q) (hGfin q)
    (hGne q) (hGmon q) (hGY q)
  have hcJ : ∀ q, ∀ c ∈ Lq q, c ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))) := by
    intro q c hc
    obtain ⟨-, na, ny, ca, cy, -, -, hxa, hy, hm⟩ := hLprod q c hc
    exact (hJI q c).2 (hm ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_mem_span_image2_mul hxa hy)
  have hcO : ∀ q, ∀ c ∈ Lq q, c ∈ O q := by
    intro q c hc
    have hspec := _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_properties k (FractionRing A) r (O q) (l q) (hl q) (hlO q)
    have hOicIn : IsIntegrallyClosedIn (O q) (FractionRing A) :=
      isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {x} hx => ⟨⟨x, hic q x hx⟩, rfl⟩⟩
    refine (hspec.2.2 hOicIn c).1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_subalgebra_of_mem_span_of_subset ?_ ((hJI q c).1 (hcJ q c hc)))
    rintro _ ⟨x, hx, y, hy, rfl⟩; exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)).mul_mem (hGY q hx) (hGY q hy)
  obtain ⟨E, hE⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_uniform_bound_of_monotone (fun p : (Σ q : Fin n, Fin (Lq q).length) => fun N =>
      f p.1 ^ N * (Lq p.1).get p.2 ∈ X2 ∧
        ∀ q', f p.1 ^ N * (Lq p.1).get p.2 ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q'))))
    (fun p M N h hM => ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_mono (hfb p.1).1 h hM.1, fun q' => hmono _ _ _ M N h (hM.2 q')⟩)
    (fun p => by
      obtain ⟨M0, hM0⟩ := hloc p.1 _ (hcO p.1 _ (List.get_mem _ _))
      obtain ⟨M1, hM1⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_uniform_bound_of_monotone (fun q' M => f p.1 ^ M * (Lq p.1).get p.2 ∈
          _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q'))))
        (fun q' M N h hM => hmono _ _ _ M N h hM) (fun q' => hcf _ _ _ (hcJ p.1 _ (List.get_mem _ _)))
      exact ⟨max M0 M1, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_mono (hfb p.1).1 (le_max_left _ _) hM0,
        fun q' => hmono _ _ _ M1 _ (le_max_right _ _) (hM1 q')⟩)
  have hEc : ∀ q, ∀ c ∈ Lq q, f q ^ E * c ∈ X2 ∧
      ∀ q', f q ^ E * c ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q'))) := by
    intro q c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc
    exact hE ⟨q, i⟩
  set L : List (FractionRing A) := (List.finRange n).flatMap
    (fun q => if f q = 0 then [] else (Lq q).map (fun c => f q ^ (E + 1) * c)) with hLdef
  have hmemL : ∀ g, g ∈ L ↔ ∃ q, f q ≠ 0 ∧ ∃ c ∈ Lq q, g = f q ^ (E + 1) * c := by
    intro g
    rw [hLdef, List.mem_flatMap]
    constructor
    · rintro ⟨q, -, hq⟩
      by_cases h0 : f q = 0
      · rw [if_pos h0] at hq; exact absurd hq List.not_mem_nil
      · rw [if_neg h0] at hq
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
        exact ⟨q, h0, c, hc, rfl⟩
    · rintro ⟨q, h0, c, hc, rfl⟩
      exact ⟨q, List.mem_finRange q, by rw [if_neg h0]; exact List.mem_map.2 ⟨c, hc, rfl⟩⟩
  have hLJ : ∀ g ∈ L, ∀ q', g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q'))) := by
    intro g hg q'
    obtain ⟨q, -, c, hc, rfl⟩ := (hmemL g).1 hg
    rw [pow_succ, mul_comm (f q ^ E), mul_assoc]
    exact hJm q' _ _ (hXO q' _ (hfb q).1) ((hEc q c hc).2 q')
  have hJL : ∀ q, f q ≠ 0 → ∀ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))),
      z ∈ Submodule.span (O q) {g | g ∈ L} := by
    intro q h0 z hz
    have h1 := hLspan q z ((hJI q z).1 hz)
    refine Submodule.span_le.2 ?_ h1
    intro c hc
    have e : c = (f q)⁻¹ ^ (E + 1) * (f q ^ (E + 1) * c) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
    show c ∈ Submodule.span (O q) {g | g ∈ L}
    rw [e]
    exact mul_mem_span_of_mem (O q) ((O q).pow_mem (hfO q) _) (Submodule.subset_span ((hmemL _).2 ⟨q, h0, c, hc, rfl⟩))
  have hH : ∀ z : FractionRing A, (∀ q, z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)))) →
      z ∈ Submodule.span X2 {g | g ∈ L} := by
    intro z hz
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_span_of_partitions_of_unity X2 _ f b (fun _ : Fin 1 => (1 : FractionRing A)) (fun _ => 1) hfb hsum
      (fun _ => ⟨X2.one_mem, X2.one_mem⟩) (by simp) (fun q _ => ?_)
    by_cases h0 : f q = 0
    · exact ⟨1, by rw [h0, zero_mul, pow_one, zero_mul]; exact Submodule.zero_mem _⟩
    · obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_pow_mul_mem_span_of_mem_span (hfb q).1 (hloc q)
        (fun x hx => ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hx⟩) (hJL q h0 z (hz q))
      exact ⟨N, by rw [mul_one]; exact hN⟩
  have hPin : ∀ q, (Submodule.span (O q) {g | g ∈ L} : Set (FractionRing A)) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))) := by
    intro q
    ext z
    constructor
    · intro hz
      induction hz using Submodule.span_induction with
      | mem x hx => exact hLJ x hx q
      | zero => exact (hJI q 0).2 (by rw [single_zero]; exact Submodule.zero_mem _)
      | add x y _ _ hx hy =>
        exact (hJI q _).2 (by rw [single_add]; exact Submodule.add_mem _ ((hJI q x).1 hx) ((hJI q y).1 hy))
      | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact hJm q _ _ a.2 hx
    · intro hz
      by_cases h0 : f q = 0
      · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_span_of_subalgebra_le (hXO q) (hH z fun q' => hc0 q q' z hz h0)
      · obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_uniform_bound_of_monotone (fun q' M => f q ^ M * z ∈
            _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q') (l q'))))
          (fun q' M N h hM => hmono _ _ _ M N h hM) (fun q' => hcf q q' z hz)
        have hx := _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_span_of_subalgebra_le (hXO q) (hH _ hM)
        have e : z = (f q)⁻¹ ^ M * (f q ^ M * z) := by
          rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
        show z ∈ Submodule.span (O q) {g | g ∈ L}
        rw [e]; exact mul_mem_span_of_mem (O q) ((O q).pow_mem (hfO q) _) hx
  refine ⟨L, ?_, ?_, hH, hPin, ?_⟩
  · obtain ⟨q, hq⟩ : ∃ q, f q ≠ 0 := by
      by_contra hc
      push_neg at hc
      have : ∑ q, b q * f q = 0 := Finset.sum_eq_zero fun q _ => by rw [hc q, mul_zero]
      rw [hsum] at this; exact one_ne_zero this
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (hLne q)
    exact List.ne_nil_of_mem ((hmemL _).2 ⟨q, hq, c, hc, rfl⟩)
  · intro g hg
    obtain ⟨q, h0, c, hc, rfl⟩ := (hmemL g).1 hg
    refine ⟨?_, mul_ne_zero (pow_ne_zero _ h0) (hLprod q c hc).1⟩
    rw [pow_succ, mul_comm (f q ^ E), mul_assoc]
    exact X2.mul_mem (hfb q).1 (hEc q c hc).1
  · intro idx hidx
    obtain ⟨q, hq0, c, hc, hgc⟩ := (hmemL _).1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt L 1 hidx)
    obtain ⟨hcn0, na, ny, ca, cy, hca, hcy, hxa, hy, hm⟩ := hLprod q c hc
    have hmsp : (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
        Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (Set.image2 (· * ·) (Gn q) (Gn q)) := hm ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_mem_span_image2_mul hxa hy
    have h1 : ∀ g ∈ insert (single 0 c) (Set.image2 (· * ·) (Gn q) (Gn q)),
        g ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (Set.image2 (· * ·) (Gn q) (Gn q)) := by
      rintro g (rfl | hg)
      · exact hmsp
      · exact Submodule.subset_span hg
    have h2 : ∀ a ∈ Gn q, ∀ b ∈ Gn q, a * b ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q))
        (insert (single 0 c) (Set.image2 (· * ·) (Gn q) (Gn q))) :=
      fun a ha b hb => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨a, ha, b, hb, rfl⟩)
    have hsq : ∀ z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (Set.image2 (· * ·) (Gn q) (Gn q)),
        z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (insert (single 0 c) (Set.image2 (· * ·) (Gn q) (Gn q))) :=
      fun z hz => Submodule.span_mono (Set.subset_insert _ _) hz
    refine ⟨q, insert (single 0 c) (Set.image2 (· * ·) (Gn q) (Gn q)), c, 0,
      ((hGfin q).image2 _ (hGfin q)).insert _, ?_, ?_, hcn0, Set.mem_insert _ _, ?_, hsq,
      _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.linked_of_monomial_product C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)) (Gn q) _ (fun D => (l q D)⁻¹) (fun D => inv_ne_zero (hl q D))
        hca hcy hcn0 hxa hy hm h1 h2 (hGlk q na ca hxa hca), ?_⟩
    · rintro g (rfl | ⟨x, hx, y, hy, rfl⟩)
      · exact ⟨0, c, hcn0, rfl⟩
      · obtain ⟨m1, c1, hc1, rfl⟩ := hGmon q x hx
        obtain ⟨m2, c2, hc2, rfl⟩ := hGmon q y hy
        exact ⟨m1 + m2, c1 * c2, mul_ne_zero hc1 hc2, single_mul_single _ _ _ _⟩
    · rintro g (rfl | ⟨x, hx, y, hy, rfl⟩)
      · rw [hm]; exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)).mul_mem (hGY q hxa) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_subalgebra_of_mem_span_of_subset (hGY q) hy)
      · exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (O q) (l q)).mul_mem (hGY q hx) (hGY q hy)
    · rw [← hGsp q, _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.span_image2_mul_span]
      exact le_antisymm (Submodule.span_le.2 h1) (Submodule.span_mono (Set.subset_insert _ _))
    · set g0 := L.getD idx 1 with hg0def
      have hX2C3 : ∀ x ∈ X2, x ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X2 : Set (FractionRing A)) {g | g ∈ L} g0 := fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_normalizedChart_of_mem hx
      have hfinv : (f q)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X2 : Set (FractionRing A)) {g | g ∈ L} g0 := by
        have hall : ∀ q', ∃ N : ℕ, f q' ^ N * (f q)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X2 : Set (FractionRing A)) {g | g ∈ L} g0 := by
          intro q'
          obtain ⟨N, hN⟩ : ∃ N : ℕ, f q' ^ N * (f q ^ E * c) ∈ Submodule.span X2 {g | g ∈ L} := by
            by_cases h0' : f q' = 0
            · exact ⟨1, by rw [h0', pow_one, zero_mul]; exact Submodule.zero_mem _⟩
            · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_pow_mul_mem_span_of_mem_span (hfb q').1 (hloc q')
                (fun x hx => ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hx⟩)
                (hJL q' h0' _ ((hEc q c hc).2 q'))
          refine ⟨N, ?_⟩
          have e : f q' ^ N * (f q)⁻¹ = f q' ^ N * (f q ^ E * c) * g0⁻¹ := by rw [hgc]; field_simp; ring
          rw [e]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_inv_mem_normalizedChart_of_mem_span hX2C3 hN
        have hg := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_span_of_partitions_of_unity (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X2 : Set (FractionRing A)) {g | g ∈ L} g0) {1} (x := (f q)⁻¹) f b
          (fun _ : Fin 1 => (1 : FractionRing A)) (fun _ => 1) (fun q' => ⟨hX2C3 _ (hfb q').1, hX2C3 _ (hfb q').2⟩)
          hsum (fun _ => ⟨Subalgebra.one_mem _, Subalgebra.one_mem _⟩) (by simp) (fun q' _ => by
            obtain ⟨N, hN⟩ := hall q'
            refine ⟨N, ?_⟩
            rw [mul_one]
            have e : f q' ^ N * (f q)⁻¹ = f q' ^ N * (f q)⁻¹ * 1 := (mul_one _).symm
            rw [e]; exact mul_mem_span_of_mem _ hN (Submodule.subset_span rfl))
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hg
        rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_one]; exact a.2
      have hOC : ∀ x ∈ O q, x ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X2 : Set (FractionRing A)) {g | g ∈ L} g0 := by
        intro x hx
        rw [hO q] at hx
        refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_of_mem_adjoin (T := _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (X2 : Set (FractionRing A)) {g | g ∈ L} g0) ?_
          (fun c => hX2C3 _ (hk c)) x hx
        rintro z (hz | hz)
        · exact hX2C3 z hz
        · rw [Set.mem_singleton_iff] at hz; rw [hz]; exact hfinv
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.constant_part_mem_normalizedChart (O q) (l q) (hl q) (hlO q) (hic q) (Gn q) (hGfin q) (hGmon q) (hGY q) hcn0 hmsp X2
        {g | g ∈ L} g0 hk (hXO q) hOC ?_ ?_
      · intro z hz
        have hzL := hJL q hq0 z ((hJI q z).2 hz)
        have e : z * c⁻¹ = f q ^ (E + 1) * (z * g0⁻¹) := by rw [hgc]; field_simp
        rw [e]
        exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hX2C3 _ (hfb q).1) _) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_inv_mem_normalizedChart_of_mem_span hOC hzL)
      · intro s hs
        have e : s * g0⁻¹ * c = (f q)⁻¹ ^ (E + 1) * s := by
          rw [hgc, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hcn0, mul_one, inv_pow, mul_comm]
        rw [e]
        exact (hJI q _).1 (hJm q _ _ ((O q).pow_mem (hfO q) _) (hLJ s hs q))

end

end Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.AssemblyOfSpans
