import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ImageSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorSets
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.ChainSetCovers
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.LocalizationCovers
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.PairSpans
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.NormalizingPairCovers
universe u

section

open AddMonoidAlgebra

variable {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.covers_normalizing_pairs (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hnnX : ∀ i l, C.centerGenerator i l ∈ C.chartAlgebra i) (hnn0 : ∀ i l, C.centerGenerator i l ≠ 0)
    (hov : ∀ i i', Submodule.span (Algebra.adjoin A ((C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.chartAlgebra i')) (Set.range (C.centerGenerator i)) =
      Submodule.span (Algebra.adjoin A ((C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ C.chartAlgebra i')) (Set.range (C.centerGenerator i')))
    (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hB : ∀ a : A, (single 0 (algebraMap A _ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y)
    (hcov : _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.IsLocalizationCover (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB) (fun i => (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
    (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (cn : FractionRing A) (nn : Fin r → ℤ) (hcn : cn ≠ 0)
    (hh : (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Gn)
    (hGn2 : Submodule.span Y Gn = Submodule.span Y (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y))) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.IsLocalizationCover (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.algebraMap_mem_normalizedGradedBlowup hB Gn cn nn))
      (fun p : (Σ i, Fin (C.centerCount i)) => (C.secondChartAlgebra p.1 p.2 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) := by
  classical
  obtain ⟨e0, a0, he0R, ha0R, hs0, he00, hX⟩ := hcov
  set R := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB
  set Nc := _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn cn nn
  set RN := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Nc (_root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.algebraMap_mem_normalizedGradedBlowup hB Gn cn nn)
  have hRN : R ≤ RN := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup Y Gn cn nn hy, rfl⟩
  set H := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single nn cn)
  have hH0 : H ≠ 0 := by
    intro h
    apply hcn
    have h' : (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentToMonomialFractionField_injective (h.trans (map_zero _).symm)
    simpa using h'
  have hA : ∀ z ∈ Submodule.span Y Gn, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r z * H⁻¹ ∈ RN := fun z hz =>
    ⟨z * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn, _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.mul_monomialInverse_mem_normalizedGradedBlowup hz, by rw [map_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.embedding_monomialInverse hcn]⟩
  have hBi : ∀ i, ∃ n : ℕ, e0 i ^ n * H ∈ Submodule.span R
      (Set.range fun q : Fin (C.centerCount i) × Fin (C.centerCount i) => C.centerGenerator i q.1 * C.centerGenerator i q.2) := by
    intro i
    have hhY : (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
        Submodule.span Y (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y)) := by
      rw [← hGn2]; exact Submodule.subset_span hh
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.pow_mul_mem_span_pairs C Y hB i (he0R i) (he00 i) (hX i) hhY
  choose nB hnB using hBi
  have hC : ∀ i l, ∃ M : ℕ, ∃ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C Y, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r z = e0 i ^ M * C.centerGenerator i l :=
    fun i l => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_secondGenerator_mem_secondGeneratorSet C hnnX hov Y hB e0 he0R he00 (fun i x hx => hX i hx) i l
  choose M hM using hC
  set Mi : Fin C.chartCount → ℕ := fun i => ∑ l, M i l
  have hg : ∀ i l l' n, M i l + M i l' ≤ n → e0 i ^ n * C.centerGenerator i l * C.centerGenerator i l' * H⁻¹ ∈ RN := by
    intro i l l' n hn
    obtain ⟨z, hz, hze⟩ := hM i l
    obtain ⟨z', hz', hze'⟩ := hM i l'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hzz : z * z' ∈ Submodule.span Y Gn := by
      rw [hGn2]; exact Submodule.subset_span ⟨z, hz, z', hz', rfl⟩
    have e1 : e0 i ^ (M i l + M i l' + d) * C.centerGenerator i l * C.centerGenerator i l' * H⁻¹ =
        e0 i ^ d * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (z * z') * H⁻¹) := by
      rw [map_mul, hze, hze', pow_add, pow_add]; ring
    rw [e1]; exact RN.mul_mem (RN.pow_mem (hRN (he0R i)) _) (hA _ hzz)
  have hMle : ∀ i l, M i l ≤ Mi i :=
    fun i l => Finset.single_le_sum (fun l _ => Nat.zero_le (M i l)) (Finset.mem_univ l)
  have hMM : ∀ i l l', M i l + M i l' ≤ 2 * Mi i + 1 := fun i l l' => by
    have := hMle i l; have := hMle i l'; omega
  set x : ∀ i, Fin (C.centerCount i) × Fin (C.centerCount i) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r :=
    fun i q => e0 i ^ (2 * Mi i + 1) * C.centerGenerator i q.1 * C.centerGenerator i q.2 * H⁻¹ with hx_def
  have hxRN : ∀ i q, x i q ∈ RN := fun i q => hg i q.1 q.2 _ (hMM i q.1 q.2)
  set e : (Σ i, Fin (C.centerCount i)) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := fun p => x p.1 (p.2, p.2) with he_def
  have heRN : ∀ p, e p ∈ RN := fun p => hxRN p.1 (p.2, p.2)
  have he0' : ∀ p, e p ≠ 0 := fun p =>
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (he00 _)) (hnn0 _ _)) (hnn0 _ _)) (inv_ne_zero hH0)
  set e' : (Σ i, Fin (C.centerCount i)) → RN := fun p => ⟨e p, heRN p⟩
  set J := Ideal.span (Set.range e')
  have hxrad : ∀ i q, (⟨x i q, hxRN i q⟩ : RN) ∈ J.radical := by
    intro i q
    refine ⟨2, ?_⟩
    have key : (⟨x i q, hxRN i q⟩ : RN) ^ 2 = e' ⟨i, q.1⟩ * e' ⟨i, q.2⟩ := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul]
      show x i q ^ 2 = x i (q.1, q.1) * x i (q.2, q.2)
      simp only [hx_def]; ring
    rw [key]
    exact J.mul_mem_left _ (Ideal.subset_span ⟨_, rfl⟩)
  have hJ : J = ⊤ := by
    rw [← Ideal.radical_eq_top]
    have hmem : ∀ i, (⟨e0 i, hRN (he0R i)⟩ : RN) ∈ J.radical := by
      intro i
      have hpow : (⟨e0 i, hRN (he0R i)⟩ : RN) ^ (nB i + (2 * Mi i + 1)) ∈ J.radical := by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hnB i)
        have key : (⟨e0 i, hRN (he0R i)⟩ : RN) ^ (nB i + (2 * Mi i + 1)) =
            ∑ q, (⟨c q, hRN (c q).2⟩ : RN) * ⟨x i q, hxRN i q⟩ := by
          apply Subtype.ext
          simp only [SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
          show e0 i ^ (nB i + (2 * Mi i + 1)) = ∑ q, (c q : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * x i q
          calc e0 i ^ (nB i + (2 * Mi i + 1)) = (e0 i ^ nB i * H) * (e0 i ^ (2 * Mi i + 1) * H⁻¹) := by
                rw [mul_mul_mul_comm, mul_inv_cancel₀ hH0, mul_one, ← pow_add]
            _ = (∑ q, c q • (C.centerGenerator i q.1 * C.centerGenerator i q.2)) * (e0 i ^ (2 * Mi i + 1) * H⁻¹) := by rw [hc]
            _ = ∑ q, (c q : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * x i q := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Subalgebra.smul_def, hx_def]; ring
        rw [key]
        exact Ideal.sum_mem _ fun q _ => Ideal.mul_mem_left _ _ (hxrad i q)
      obtain ⟨m, hm⟩ := hpow
      exact ⟨(nB i + (2 * Mi i + 1)) * m, by rw [pow_mul]; exact hm⟩
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : RN) = ∑ i, (⟨a0 i, hRN (ha0R i)⟩ : RN) * ⟨e0 i, hRN (he0R i)⟩ := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, OneMemClass.coe_one]
      exact hs0.symm
    rw [h1]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hmem i)
  have h1J : (1 : RN) ∈ Submodule.span RN (Set.range e') := (Ideal.eq_top_iff_one _).1 hJ
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun RN).1 h1J
  refine ⟨e, fun p => c p, heRN, fun p => (c p).2, ?_, he0', fun p y hy => ?_⟩
  · have h2 := congrArg Subtype.val hc
    simp only [smul_eq_mul, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, OneMemClass.coe_one] at h2
    exact h2
  · obtain ⟨i, l⟩ := p
    set T := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv RN (e ⟨i, l⟩)
    have hTcl : ∀ y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r, IsIntegral T y → y ∈ T :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_imageSubalgebra_of_isIntegral Nc (_root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.algebraMap_mem_normalizedGradedBlowup hB Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_integrallyClosedIn Y Gn cn nn)) (heRN _) (he0' _)
    have hRNT : RN ≤ T := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _
    have hep : e ⟨i, l⟩ = e0 i ^ (2 * Mi i + 1) * C.centerGenerator i l * C.centerGenerator i l * H⁻¹ := rfl
    have hinv0 : (e0 i)⁻¹ ∈ T := by
      have e1 : (e0 i)⁻¹ = (e ⟨i, l⟩)⁻¹ * (e0 i ^ (2 * Mi i) * C.centerGenerator i l * C.centerGenerator i l * H⁻¹) := by
        rw [hep, pow_succ]; field_simp [he00 i, hnn0 i l, hH0]
      rw [e1]
      exact T.mul_mem (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)
        (hRNT (hg i l l _ (by have := hMle i l; omega)))
    have hle : Algebra.adjoin A ((C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        (fun n => n * Ring.inverse (C.centerGenerator i l)) '' Set.range (C.centerGenerator i)) ≤ T := by
      refine Algebra.adjoin_le (Set.union_subset (fun y hy =>
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv_le (hRN.trans hRNT) hinv0 (hX i hy)) ?_)
      rintro _ ⟨_, ⟨l', rfl⟩, rfl⟩
      show C.centerGenerator i l' * Ring.inverse (C.centerGenerator i l) ∈ T
      have e1 : C.centerGenerator i l' * Ring.inverse (C.centerGenerator i l) =
          (e0 i ^ (2 * Mi i + 1) * C.centerGenerator i l' * C.centerGenerator i l * H⁻¹) * (e ⟨i, l⟩)⁻¹ := by
        rw [Ring.inverse_eq_inv', hep]; field_simp [he00 i, hnn0 i l, hH0]
      rw [e1]
      exact T.mul_mem (hRNT (hg i l' l _ (hMM i l' l))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.inv_mem_adjoinInv _ _)
    have hy' : IsIntegral (Algebra.adjoin A ((C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
        (fun n => n * Ring.inverse (C.centerGenerator i l)) '' Set.range (C.centerGenerator i))) y := hy
    exact hTcl y (hy'.map_of_comp_eq (Subalgebra.inclusion hle : _ →+* T) (RingHom.id _) rfl)

end

end Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.NormalizingPairCovers
