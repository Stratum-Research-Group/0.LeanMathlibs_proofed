import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.DegreeZeroSaturation
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.LaurentRatios
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.Saturation
import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.SecondChartDirection
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.span_direction_of_partition_of_unity {A : Type*} [CommRing A] {K : Type*} [Field K] [Algebra A K] {R₂ : Type*} [CommSemiring R₂]
    [Algebra R₂ K] (B : Subalgebra A K) (L L' : List K) {n n' : ℕ} (f b : Fin n → K) (f' b' : Fin n' → K)
    (hf : ∀ q, f q ∈ B ∧ b q ∈ B) (hsum : ∑ q, b q * f q = 1) (hf' : ∀ q, f' q ∈ B ∧ b' q ∈ B)
    (hsum' : ∑ q, b' q * f' q = 1) (X : Fin n → Subalgebra R₂ K)
    (hX : ∀ q q', ∀ y ∈ X q, ∃ M : ℕ, (f q * f' q') ^ M * y ∈ B)
    (key : ∀ q q', f q ≠ 0 → f' q' ≠ 0 → ∀ x ∈ L', ∃ γ : K, γ ≠ 0 ∧ (∃ N : ℕ, (f q * f' q') ^ N * γ⁻¹ ∈ B) ∧
      ∃ M : ℕ, γ ^ M * x ∈ Submodule.span (X q) {g | g ∈ L}) :
    ∀ x ∈ L', x ∈ Submodule.span B {g | g ∈ L} := by
  intro x hx
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_span_of_partitions_of_unity B _ f b f' b' hf hsum hf' hsum' fun q q' => ?_
  by_cases h0 : f q = 0 ∨ f' q' = 0
  · refine ⟨1, ?_⟩
    have : f q * f' q' = 0 := by rcases h0 with h | h <;> simp [h]
    rw [this, pow_one, zero_mul]; exact Submodule.zero_mem _
  · have h0' := not_or.mp h0
    obtain ⟨γ, hγ0, ⟨N, hN⟩, M, hM⟩ := key q q' h0'.1 h0'.2 x hx
    have hg : f q * f' q' ∈ B := B.mul_mem (hf q).1 (hf' q').1
    obtain ⟨N₁, hN₁⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_pow_mul_mem_span_of_mem_span hg (hX q q')
      (fun z hz => ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hz⟩) hM
    refine ⟨N * M + N₁, ?_⟩
    have e : ∀ g : K, g ^ (N * M + N₁) * x = (g ^ N * γ⁻¹) ^ M * (g ^ N₁ * (γ ^ M * x)) := fun g => by
      have : γ ^ M ≠ 0 := pow_ne_zero _ hγ0
      rw [mul_pow, ← pow_mul, inv_pow, pow_add]
      field_simp
    rw [e]
    exact Submodule.smul_mem _ (⟨_, B.pow_mem hN M⟩ : B) hN₁

variable {k : Type u} [Field k] {s j : ℕ}

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_common_denominator_of_admissible (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    {O O' : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))} {l l' : Fin G.rank → FractionRing Γ(W.variety.X, ⊤)}
    (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l) (h' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O' l') :
    ∃ γ : FractionRing Γ(W.variety.X, ⊤), γ ≠ 0 ∧ (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ∧
      γ⁻¹ ∈ O' ∧
      (∀ z ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O'),
        ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ^ M * single 0 z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) ∧
      (∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l', ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ^ M * y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) ∧
      (∀ D, l D * (l' D)⁻¹ ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O')) ∧
      (∀ D, l' D * (l D)⁻¹ ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O')) ∧
      (∀ a : Γ(W.variety.X, ⊤), algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a ∈ O) := by
  obtain ⟨c, s₁, α, δ, Of, φ, hc, hs, hα, hδ, hcm, hsm, hαm, hδm, hrs, -, -, -, hOeq, -⟩ := h.1
  obtain ⟨c', s₁', α', δ', Of', φ', hc', hs', hα', hδ', hcm', hsm', hαm', hδm', hrs', hint', hφ', hφ'0, hO'eq, -⟩ := h'.1
  have hrsO : _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1) G.baseIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.componentIdeal G.degree 1 c s₁ α δ ⊆ O := fun z hz => by
    rw [hOeq]; exact Algebra.subset_adjoin (Or.inl (hrs hz))
  obtain ⟨γ, hγ0, hΓ, hγinv, hsatO'⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.ratioChart_saturated (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1) G.baseIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.componentIdeal G.degree hc hs hα hδ
    hc' hs' hα' hδ' hcm hsm hαm hδm hcm' hsm' hαm' hδm' hrsO hrs' hint' hφ' hφ'0 l
  rw [← hO'eq] at hγinv hsatO'
  have hAO : ∀ a : Γ(W.variety.X, ⊤), algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a ∈ O :=
    fun a => hrsO (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_mem_ratioSet hc hcm a)
  have hsub : ∀ x ∈ O, x ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O') :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hsub' : ∀ x ∈ O', x ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O') :=
    fun x hx => Algebra.subset_adjoin (Or.inr hx)
  obtain ⟨t, -, ht0, ht, htl⟩ := h.2.2.2.2.2.2
  obtain ⟨t', -, ht'0, ht', ht'l⟩ := h'.2.2.2.2.2.2
  have hP : ∀ z ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O'),
      ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ^ M * single 0 z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_saturated_adjoin hΓ ?_ ?_
    · rintro z (hz | hz)
      · exact ⟨0, by rw [pow_zero, one_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_normalizedLaurentChart l (isIntegral_algebraMap :
          IsIntegral O (algebraMap O (FractionRing Γ(W.variety.X, ⊤)) ⟨z, hz⟩))⟩
      · exact hsatO' z hz
    · intro a
      exact ⟨0, by rw [pow_zero, one_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_normalizedLaurentChart l (isIntegral_algebraMap :
          IsIntegral O (algebraMap O (FractionRing Γ(W.variety.X, ⊤)) ⟨_, hAO a⟩))⟩
  have hu : ∀ D, l D * (l' D)⁻¹ ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O') :=
    fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.laurentRatio_mem hsub hsub' ht0 (h'.2.1 D) ht ht' (htl D).2 (ht'l D).2
  have hu' : ∀ D, l' D * (l D)⁻¹ ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O') :=
    fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.laurentRatio_mem hsub' hsub ht'0 (h.2.1 D) ht' ht (ht'l D).2 (htl D).2
  refine ⟨γ, hγ0, hΓ, hγinv, hP, ?_, hu, hu', hAO⟩
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizedLaurentChart_saturated hΓ hsatO' h.2.1 (fun D => hP _ (hu D)) (fun D => hP _ (hu' D))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.first_chart_pair_overlap (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))
    {O O' : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))} {l l' : Fin G.rank → FractionRing Γ(W.variety.X, ⊤)}
    (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l) (h' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O' l') {L L' : List (FractionRing Γ(W.variety.X, ⊤))}
    (hL : (Submodule.span O {g | g ∈ L} : Set (FractionRing Γ(W.variety.X, ⊤))) = _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)))
    (hL' : (Submodule.span O' {g | g ∈ L'} : Set (FractionRing Γ(W.variety.X, ⊤))) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l'))) :
    ∀ x ∈ L', ∃ γ : FractionRing Γ(W.variety.X, ⊤), γ ≠ 0 ∧ γ⁻¹ ∈ O' ∧
      ∃ M : ℕ, γ ^ M * x ∈ Submodule.span O {g | g ∈ L} := by
  obtain ⟨γ, hγ0, hΓ, hγinv, -, hY, -⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_common_denominator_of_admissible R W G h h'
  intro x hx
  have hx' : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l')) := by
    rw [← hL']; exact Submodule.subset_span hx
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.degree_zero_saturated hΓ hY (fun y hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizingSet_saturated C hΓ hY hy) hx'
  refine ⟨γ, hγ0, hγinv, M, ?_⟩
  have : γ ^ M * x ∈ (Submodule.span O {g | g ∈ L} : Set (FractionRing Γ(W.variety.X, ⊤))) := by rw [hL]; exact hM
  exact this

open CategoryTheory in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_field_mem (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsDomain Γ(W.variety.X, ⊤)] (B : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (c : k) :
    algebraMap k (FractionRing Γ(W.variety.X, ⊤)) c ∈ B :=
  B.algebraMap_mem (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.variety.s.appTop).hom c)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.adjoin_inv_saturated (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsDomain Γ(W.variety.X, ⊤)] {B : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))}
    {O₂ : Set (FractionRing Γ(W.variety.X, ⊤))} (hO₂ : O₂ ⊆ B) {f f' : FractionRing Γ(W.variety.X, ⊤)} (hf : f ∈ B)
    (hf' : f' ∈ B) : ∀ y ∈ Algebra.adjoin k (O₂ ∪ {f⁻¹}), ∃ M : ℕ, (f * f') ^ M * y ∈ B := by
  have hg : f * f' ∈ B := B.mul_mem hf hf'
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_of_mem_adjoin (T := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation B hg) ?_ (fun c => ⟨0, by rw [pow_zero, one_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_field_mem W B c⟩)
  rintro z (hz | hz)
  · exact ⟨0, by rw [pow_zero, one_mul]; exact hO₂ hz⟩
  · rw [Set.mem_singleton_iff] at hz; subst hz
    refine ⟨1, ?_⟩
    by_cases h0 : f = 0
    · rw [h0, inv_zero, mul_zero]; exact B.zero_mem
    · have : (f * f') ^ 1 * f⁻¹ = f' := by field_simp
      rw [this]; exact hf'

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.second_chart_overlap_direction (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) {O₂ O₂' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))}
    {L L' : List (FractionRing Γ(W.variety.X, ⊤))} (hP : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList R W G C O₂ L) (hP' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList R W G C O₂' L') :
    ∀ x ∈ L', x ∈ Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((O₂ : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O₂'))
      {g | g ∈ L} := by
  obtain ⟨n, f, b, O, l, hfb, hsum, hOeq, hadm, hspan⟩ := hP
  obtain ⟨n', f', b', O', l', hfb', hsum', hOeq', hadm', hspan'⟩ := hP'
  have hO₂ : (O₂ : Set (FractionRing Γ(W.variety.X, ⊤))) ⊆
      Algebra.adjoin Γ(W.variety.X, ⊤) ((O₂ : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O₂') :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hO₂' : (O₂' : Set (FractionRing Γ(W.variety.X, ⊤))) ⊆
      Algebra.adjoin Γ(W.variety.X, ⊤) ((O₂ : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O₂') :=
    fun x hx => Algebra.subset_adjoin (Or.inr hx)
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.span_direction_of_partition_of_unity _ L L' f b f' b' (fun q => ⟨hO₂ (hfb q).1, hO₂ (hfb q).2⟩) hsum
    (fun q => ⟨hO₂' (hfb' q).1, hO₂' (hfb' q).2⟩) hsum' O ?_ ?_
  · intro q q' y hy
    rw [hOeq q] at hy
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.adjoin_inv_saturated W hO₂ (hO₂ (hfb q).1) (hO₂' (hfb' q').1) y hy
  · intro q q' _ _ x hx
    obtain ⟨γ, hγ0, hγinv, M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.first_chart_pair_overlap R W G C (hadm q) (hadm' q') (hspan q) (hspan' q') x hx
    refine ⟨γ, hγ0, ?_, M, hM⟩
    rw [hOeq' q'] at hγinv
    obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.adjoin_inv_saturated W hO₂' (hO₂' (hfb' q').1) (hO₂ (hfb q).1) _ hγinv
    exact ⟨N, by rw [mul_comm (f q)]; exact hN⟩

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.SecondChartDirection
