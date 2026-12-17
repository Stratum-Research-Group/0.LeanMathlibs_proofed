import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.AdjoiningInverses
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
import Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.Divisibility
import Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfNormalizedBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.PrincipalOverlaps
universe u

section

variable {k L : Type u} [Field k] [CommRing L] [Algebra k L]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.IsPrincipalOverlap (R R' : Subalgebra k L) : Prop :=
  ∃ t ∈ R, ∃ s : L, t * s = 1 ∧ Algebra.adjoin k ((R : Set L) ∪ R') = Algebra.adjoin k ((R : Set L) ∪ {s})

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.isPrincipalOverlap_of_goodOverlap {K : Type u} [Field K] [Algebra k K] {r : ℕ} {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap R R') : _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.IsPrincipalOverlap R R' := by
  obtain ⟨t, ht, s, hts, hov, -⟩ := h
  exact ⟨t, (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.mp ht).1, s, hts, hov⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.isPrincipalOverlap_adjoin_inv (R R' : Subalgebra k L) (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.IsPrincipalOverlap R R') {v w v' w' : L} (hv : v ∈ R) (hvw : v * w = 1)
    (hv' : v' ∈ R') (hvw' : v' * w' = 1) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.IsPrincipalOverlap (Algebra.adjoin k ((R : Set L) ∪ {w})) (Algebra.adjoin k ((R' : Set L) ∪ {w'})) := by
  obtain ⟨t, ht, s, hts, hov⟩ := h
  have hv's : v' ∈ Algebra.adjoin k ((R : Set L) ∪ {s}) := hov ▸ Algebra.subset_adjoin (Or.inr hv')
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.exists_mul_pow_mem_of_mem_adjoin R ht hts hv's
  set R₁ := Algebra.adjoin k ((R : Set L) ∪ {w})
  set R₂ := Algebra.adjoin k ((R' : Set L) ∪ {w'})
  have hRR₁ : ∀ x ∈ R, x ∈ R₁ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  refine ⟨t ^ (N + 1) * v', ?_, s ^ (N + 1) * w', ?_, ?_⟩
  · have e : t ^ (N + 1) * v' = t * (v' * t ^ N) := by ring
    rw [e]; exact hRR₁ _ (R.mul_mem ht hN)
  · have e : t ^ (N + 1) * v' * (s ^ (N + 1) * w') = (t * s) ^ (N + 1) * (v' * w') := by ring
    rw [e, hts, hvw', one_pow, one_mul]
  · apply le_antisymm
    · refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_)
      have hs : s ∈ Algebra.adjoin k ((R₁ : Set L) ∪ {s ^ (N + 1) * w'}) := by
        have e : s = (s ^ (N + 1) * w') * (v' * t ^ N) := by
          have e1 : s = s ^ (N + 1) * t ^ N := by
            calc s = s * (t * s) ^ N := by rw [hts, one_pow, mul_one]
              _ = s ^ (N + 1) * t ^ N := by ring
          calc s = s ^ (N + 1) * t ^ N := e1
            _ = s ^ (N + 1) * t ^ N * (v' * w') := by rw [hvw', mul_one]
            _ = (s ^ (N + 1) * w') * (v' * t ^ N) := by ring
        have key := Subalgebra.mul_mem (Algebra.adjoin k ((R₁ : Set L) ∪ {s ^ (N + 1) * w'}))
          (Algebra.subset_adjoin (Or.inr rfl)) (Algebra.subset_adjoin (Or.inl (hRR₁ _ hN)))
        rwa [← e] at key
      intro x hx
      have hx' : x ∈ Algebra.adjoin k ((R' : Set L) ∪ {w'}) := hx
      refine Algebra.adjoin_le ?_ hx'
      rintro y (hy | hy)
      · have : y ∈ Algebra.adjoin k ((R : Set L) ∪ {s}) := hov ▸ Algebra.subset_adjoin (Or.inr hy)
        refine Algebra.adjoin_le ?_ this
        rintro z (hz | hz)
        · exact Algebra.subset_adjoin (Or.inl (hRR₁ z hz))
        · rw [Set.mem_singleton_iff.mp hz]; exact hs
      · rw [Set.mem_singleton_iff.mp hy]
        have e : w' = (s ^ (N + 1) * w') * t ^ (N + 1) := by
          calc w' = w' * (t * s) ^ (N + 1) := by rw [hts, one_pow, mul_one]
            _ = (s ^ (N + 1) * w') * t ^ (N + 1) := by ring
        have key := Subalgebra.mul_mem (Algebra.adjoin k ((R₁ : Set L) ∪ {s ^ (N + 1) * w'}))
          (Algebra.subset_adjoin (Or.inr rfl)) (Algebra.subset_adjoin (Or.inl (hRR₁ _ (R.pow_mem ht (N + 1)))))
        rwa [← e] at key
    · refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_)
      rintro _ rfl
      have hs : s ∈ Algebra.adjoin k ((R₁ : Set L) ∪ R₂) := by
        have : s ∈ Algebra.adjoin k ((R : Set L) ∪ R') := hov ▸ Algebra.subset_adjoin (Or.inr rfl)
        refine Algebra.adjoin_le ?_ this
        rintro z (hz | hz)
        · exact Algebra.subset_adjoin (Or.inl (hRR₁ z hz))
        · exact Algebra.subset_adjoin (Or.inr (Algebra.subset_adjoin (Or.inl hz)))
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hs _)
        (Algebra.subset_adjoin (Or.inr (Algebra.subset_adjoin (Or.inr rfl))))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.baseChange_offDegreeZero {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ} (φ : K →+* K') (B : Set K')
    (hkφ : ∀ c : k, φ (algebraMap k K c) ∈ B) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (h : K) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R h 0) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (φ h) 0 := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted
  rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_adjoin φ B hkφ]
  have hR := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_adjoin φ B hkφ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
  rw [Algebra.adjoin_eq R] at hR
  rw [hR, Set.image_union, Set.image_singleton]
  have hi : AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h 0) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ h) (0 : Fin r → ℤ) := by
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, AddMonoidAlgebra.mapRingHom_single, map_inv₀]
  rw [hi]
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro z ((hz | hz) | hz)
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hz)))
    · exact Algebra.subset_adjoin (Or.inr hz)
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr hz)))
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · refine Algebra.adjoin_le ?_
      rintro z (hz | hz)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl hz))
      · exact Algebra.subset_adjoin (Or.inr hz)
    · intro z hz
      exact Algebra.subset_adjoin (Or.inl (Or.inr hz))

end

end Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.PrincipalOverlaps
