import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.Saturation
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.DegreeZeroSaturation
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

section

variable {L : Type*} [CommRing L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_of_mem_adjoin {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂] [Algebra R₁ L] [Algebra R₂ L]
    {s : Set L} {T : Subalgebra R₂ L} (hs : s ⊆ T) (hA : ∀ a : R₁, algebraMap R₁ L a ∈ T) :
    ∀ x ∈ Algebra.adjoin R₁ s, x ∈ T := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs hx
  | algebraMap a => exact hA a
  | add x y _ _ hx hy => exact T.add_mem hx hy
  | mul x y _ _ hx hy => exact T.mul_mem hx hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_span_of_le {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂] [Algebra R₁ L] [Algebra R₂ L]
    {O : Subalgebra R₁ L} {P : Subalgebra R₂ L} (h : ∀ x ∈ O, x ∈ P) {s : Set L} {x : L}
    (hx : x ∈ Submodule.span O s) : x ∈ Submodule.span P s := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a y _ hy =>
    have e : a • y = (⟨(a : L), h _ a.2⟩ : P) • y := by rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]; exact Submodule.smul_mem _ _ hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.ratio_mem_of_le {R₁ R₂ R₃ : Type*} [CommSemiring R₁] [CommSemiring R₂] [CommSemiring R₃] [Algebra R₁ L]
    [Algebra R₂ L] [Algebra R₃ L] {O : Subalgebra R₁ L} {O' : Subalgebra R₂ L} {P : Subalgebra R₃ L}
    (hO : ∀ x ∈ O, x ∈ P) (hO' : ∀ x ∈ O', x ∈ P) {S : Set L} {t t' : L}
    (ht : Submodule.span O S = Submodule.span O {t}) (ht' : Submodule.span O' S = Submodule.span O' {t'}) :
    ∃ p ∈ P, t = p * t' := by
  have h1 : t ∈ Submodule.span P S := by
    have : t ∈ Submodule.span O S := by rw [ht]; exact Submodule.subset_span rfl
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_span_of_le hO this
  have h2 : Submodule.span P S ≤ Submodule.span P {t'} := by
    rw [Submodule.span_le]
    intro y hy
    have : y ∈ Submodule.span O' {t'} := by rw [← ht']; exact Submodule.subset_span hy
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_span_of_le hO' this
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h2 h1)
  exact ⟨a, a.2, by rw [← ha]; rfl⟩

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero (a b : FractionRing A) :
    (single 0 a * single 0 b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 (a * b) := by
  rw [single_mul_single, add_zero]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_pow (a : FractionRing A) (M : ℕ) : (single 0 a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M = single 0 (a ^ M) := by
  induction M with
  | zero => rw [pow_zero, pow_zero, AddMonoidAlgebra.one_def]
  | succ M ih => rw [pow_succ, ih, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero, pow_succ]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_adjoin_image {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {G : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hG : G ∈ R)
    (hR' : ∀ y ∈ R', ∃ M : ℕ, G ^ M * y ∈ R) (X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) :
    ∀ y ∈ Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ X), ∃ M : ℕ, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G ^ M * y ∈
      Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ X) := by
  have hg : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G ∈ Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ X) :=
    Algebra.subset_adjoin (Or.inl ⟨G, hG, rfl⟩)
  intro y hy
  have hle : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ X) ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation _ hg := by
    rw [Algebra.adjoin_le_iff]
    rintro z (⟨w, hw, rfl⟩ | hz)
    · obtain ⟨M, hM⟩ := hR' w hw
      exact ⟨M, by rw [← map_pow, ← map_mul]; exact Algebra.subset_adjoin (Or.inl ⟨_, hM, rfl⟩)⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inr hz)⟩
  exact hle hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizingSet_saturated (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    {G : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hG : G ∈ R) (hR' : ∀ y ∈ R', ∃ M : ℕ, G ^ M * y ∈ R)
    {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C R') : ∃ M : ℕ, G ^ M * x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C R := by
  have hg : ∀ i : Fin C.chartCount, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G ∈
      Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) :=
    fun i => Algebra.subset_adjoin (Or.inl ⟨G, hG, rfl⟩)
  obtain ⟨M₁, hM₁⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_uniform_bound_of_monotone (fun i : Fin C.chartCount => fun M => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G ^ M * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))))
        (Set.range (C.centerGenerator i)))
    (fun i M N h hM => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_span_mono (hg i) h hM)
    (fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_pow_mul_mem_span_of_mem_span (hg i) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_adjoin_image hG hR' _)
      (fun z hz => ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hz⟩) (hx.2 i))
  obtain ⟨M₀, hM₀⟩ := hR' x hx.1
  refine ⟨M₀ + M₁, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_mono hG (Nat.le_add_right _ _) hM₀, fun i => ?_⟩
  rw [map_mul, map_pow]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_span_mono (hg i) (Nat.le_add_left _ _) (hM₁ i)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.transitionSet_saturated (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    {G : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hG : G ∈ R) (hR' : ∀ y ∈ R', ∃ M : ℕ, G ^ M * y ∈ R)
    {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C R') : ∃ M : ℕ, G ^ M * x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C R := by
  have hg : ∀ (i : Fin C.chartCount) (l : Fin (C.centerCount i)), _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G ∈
      Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) :=
    fun i l => Algebra.subset_adjoin (Or.inl ⟨G, hG, rfl⟩)
  obtain ⟨M₁, hM₁⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_uniform_bound_of_monotone (fun p : (i : Fin C.chartCount) × Fin (C.centerCount i) => fun M =>
      _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r G ^ M * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r x ∈
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪
        (C.secondChartAlgebra p.1 p.2 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)))) (Set.range (C.jetGenerator p.1 p.2)))
    (fun p M N h hM => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_span_mono (hg p.1 p.2) h hM)
    (fun p => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_pow_mul_mem_span_of_mem_span (hg p.1 p.2) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_adjoin_image hG hR' _)
      (fun z hz => ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hz⟩) (hx.2 p.1 p.2))
  obtain ⟨M₀, hM₀⟩ := hR' x hx.1
  refine ⟨M₀ + M₁, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_mono hG (Nat.le_add_right _ _) hM₀, fun i l => ?_⟩
  rw [map_mul, map_pow]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.pow_mul_mem_span_mono (hg i l) (Nat.le_add_left _ _) (hM₁ ⟨i, l⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.degree_zero_saturated {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {I I' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    {γ : FractionRing A} (hG : (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ R)
    (hR' : ∀ y ∈ R', ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * y ∈ R)
    (hI' : ∀ y ∈ I', ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * y ∈ I) {z : FractionRing A}
    (hz : z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan R' I') : ∃ M : ℕ, γ ^ M * z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan R I := by
  have hz' : (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Submodule.span R' (Set.image2 (· * ·) I' I') := hz
  have hs : ∀ x ∈ Set.image2 (· * ·) I' I', ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * x ∈
      Submodule.span R (Set.image2 (· * ·) I I) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨Ma, hMa⟩ := hI' a ha
    obtain ⟨Mb, hMb⟩ := hI' b hb
    refine ⟨Ma + Mb, Submodule.subset_span ⟨_, hMa, _, hMb, ?_⟩⟩
    simp only; ring
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_pow_mul_mem_span_of_mem_span hG hR' hs hz'
  refine ⟨M, ?_⟩
  show (single 0 (γ ^ M * z) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Submodule.span R (Set.image2 (· * ·) I I)
  rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_pow]; exact hM

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_localization (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (h : FractionRing A) : S ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S h :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.localization_saturated {S T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {h : FractionRing A} {G : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r}
    (hG : G ∈ T) (hS : ∀ y ∈ S, ∃ M : ℕ, G ^ M * y ∈ T)
    (hh : ∃ M : ℕ, G ^ M * single 0 h⁻¹ ∈ T) : ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S h, ∃ M : ℕ, G ^ M * y ∈ T := by
  intro y hy
  have hle : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant S h ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation T hG := by
    unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | hz)
    · exact hS z hz
    · rw [Set.mem_singleton_iff] at hz; subst hz; exact hh
  exact hle hy

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_normalizedLaurentChart_of_mem_adjoin {O : Subalgebra k K} {l : Fin r → K} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) :
    x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  (isIntegral_algebraMap : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ⟨x, hx⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizedLaurentChart_integrally_closed {O : Subalgebra k K} {l : Fin r → K} {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hz : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) z) :
    z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  isIntegral_trans (R := _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (A := integralClosure (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) z hz

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizedGradedBlowup_integrally_closed {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Gs : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ} {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hz : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R Gs c n) z) : z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R Gs c n :=
  isIntegral_trans (R := Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' Gs))
    (A := integralClosure (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' Gs)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) z hz

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_normalizedGradedBlowup_of_mem_adjoin {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Gs : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hx : x ∈ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' Gs)) : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R Gs c n :=
  (isIntegral_algebraMap : IsIntegral (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' Gs))
    (algebraMap _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (⟨x, hx⟩ : Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' Gs))))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_normalizedGradedBlowup (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Gs : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) : R ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R Gs c n :=
  fun _ hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_normalizedGradedBlowup_of_mem_adjoin (Algebra.subset_adjoin (Or.inl hx))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mul_monomialInverse_mem_normalizedGradedBlowup (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {Gs : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (c : K) (n : Fin r → ℤ) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hx : x ∈ Gs) : x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R Gs c n :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_normalizedGradedBlowup_of_mem_adjoin (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_normalizedLaurentChart {O : Subalgebra k K} (l : Fin r → K) {x : K} (hx : IsIntegral O x) :
    (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := by
  let φ : O →+* _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l :=
    ((singleZeroRingHom : K →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).comp (algebraMap O K)).codRestrict (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l)
      (fun o => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨o, o.2, rfl⟩))))
  have h := hx.map_of_comp_eq φ (singleZeroRingHom : K →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (RingHom.ext fun _ => rfl)
  exact h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.unitMonomial_mem_normalizedLaurentChart (O : Subalgebra k K) (l : Fin r → K) (D : Fin r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate (K := K) D ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨D, rfl⟩))))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.squareMonomial_mem_normalizedLaurentChart (O : Subalgebra k K) (l : Fin r → K) (D : Fin r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.inverseSquareMonomial_mem_normalizedLaurentChart (O : Subalgebra k K) (l : Fin r → K) (D : Fin r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizedLaurentChart_saturated {O O' : Subalgebra k K} {l l' : Fin r → K} {γ : K} (hγ : (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
    (hO' : ∀ z ∈ O', ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M * single 0 z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (hl : ∀ D, l D ≠ 0)
    (hu : ∀ D, ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M * single 0 (l D * (l' D)⁻¹) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
    (hu' : ∀ D, ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M * single 0 (l' D * (l D)⁻¹) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) :
    ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l', ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M * y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := by
  have hle : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O' l' ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) hγ := by
    unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart
    rw [Algebra.adjoin_le_iff]
    rintro z (((⟨o, ho, rfl⟩ | ⟨D, rfl⟩) | ⟨D, rfl⟩) | ⟨D, rfl⟩)
    · exact hO' o ho
    · exact ⟨0, by rw [pow_zero, one_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.unitMonomial_mem_normalizedLaurentChart O l D⟩
    · have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l' D)⁻¹ = (single 0 (l D * (l' D)⁻¹) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹ := by
        unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial; rw [single_mul_single, zero_add]; congr 1; field_simp [hl D]
      show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l' D)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) hγ
      rw [e]
      exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) hγ).mul_mem (hu D) ⟨0, by rw [pow_zero, one_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.squareMonomial_mem_normalizedLaurentChart O l D⟩
    · have e : _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l' D) = (single 0 (l' D * (l D)⁻¹) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D) := by
        unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial; rw [single_mul_single, zero_add]; congr 1; field_simp [hl D]
      show _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l' D) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) hγ
      rw [e]
      exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) hγ).mul_mem (hu' D) ⟨0, by rw [pow_zero, one_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.inverseSquareMonomial_mem_normalizedLaurentChart O l D⟩
  intro y hy
  have hy' : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O' l') y := hy
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_pow_mul_isIntegral hγ (fun t ht => hle ht) hy'
  exact ⟨M, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizedLaurentChart_integrally_closed hM⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizedGradedBlowup_saturated {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Gs : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ} {T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hT : ∀ z, IsIntegral T z → z ∈ T) {G : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hG : G ∈ T) (hR : ∀ y ∈ R, ∃ M : ℕ, G ^ M * y ∈ T)
    (hGs : ∀ g ∈ Gs, ∃ M : ℕ, G ^ M * (g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) ∈ T) :
    ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R Gs c n, ∃ M : ℕ, G ^ M * y ∈ T := by
  have hle : Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' Gs) ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation T hG := by
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | ⟨g, hg, rfl⟩)
    · exact hR z hz
    · exact hGs g hg
  intro y hy
  have hy' : IsIntegral (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' Gs)) y := hy
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_pow_mul_isIntegral hG (fun t ht => hle ht) hy'
  exact ⟨M, hT _ hM⟩

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.DegreeZeroSaturation
