import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.DegreeProjections
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.HomogeneousParameter
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.LargestHomogeneousSubideal
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.ContractionToZeroPart
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorGenerators
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.IdealOfSet
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator.OddIdealLocalGenerator
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.GradedNormalCrossings
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.hasNormalCrossingsAtGradedPrimes_zeroPart {Dset : Finset (Fin r)} {s : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K}
    {nπ : Fin r → ℤ} {τ : Fin r → K} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hD : D ∈ Dset) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    [hN : IsNoetherianRing R] (hgood : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasNormalCrossingsAtGradedPrimes R zG Dset dG) (hzh : ∀ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i)))
    (hdh : ∀ D ∉ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D)))
    (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (hπcl : ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
      ((∀ h : single nπ cπ ∈ R, (⟨_, h⟩ : R) ∈ P) ↔ ∃ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i) ≤ P))
    (hncc : ∀ D ∈ Dset, ∀ D₀ ∉ Dset, ∀ P ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ).minimalPrimes, ¬ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D₀) ≤ P)
    (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R (τ D) (2 • Pi.single D 1)) (hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R) (hroot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset)
    (hloc : ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ P →
      ∃ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap _ (Localization.AtPrime P)) =
        Ideal.span {algebraMap _ (Localization.AtPrime P) z}) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasNormalCrossingsAtGradedPrimes (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (zG i)) (Dset.erase D)
      (fun D' => if D' = D then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D R cπ nπ else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (dG D')) := by
  classical
  intro Q hQp hQ
  obtain ⟨P, hPp, hP, hcP⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.exists_homogeneous_prime_comap_eq hR Q hQ
  have hgP := hgood P hP
  have hreg := hgP.1
  obtain ⟨d, y, hy, hrsp, σ, hσ, hσz, hσd⟩ := hgP.2
  obtain ⟨z, s0, n, q, hop, hHz⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_oddIdealLocalGenerator hD hR ht hu hroot (hloc P hP)
  have hH : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ P → ∃ j, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ).map (algebraMap R (Localization.AtPrime P)) =
        Ideal.span {algebraMap R (Localization.AtPrime P) (y j)} ∧ ∀ x, σ x ≠ j := fun hIle =>
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_parameter_generating_divisorIdeal hD hR hc hπ hu hroot hπcl hncc hP hIle (hHz hIle).1 (hHz hIle).2 hy hrsp σ hσz hσd
  obtain ⟨hreg0, hrsp0⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isRegularLocalRing_zeroPart_parameters hR ht hop hP hQ hcP hy hrsp
  have hzle : ∀ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (zG i)) ≤ Q → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i) ≤ P := fun i h =>
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_of_comap_inclusion_le hR ht hP hcP (hzh i) (by rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.idealOfSet_contraction] at h)
  have hdle : ∀ D' : Fin r, D' ≠ D → D' ∉ Dset.erase D → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (dG D')) ≤ Q →
      D' ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D') ≤ P := fun D' h1 h2 h3 => by
    have h4 : D' ∉ Dset := fun h => h2 (Finset.mem_erase.2 ⟨h1, h⟩)
    exact ⟨h4, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_of_comap_inclusion_le hR ht hP hcP (hdh D' h4) (by rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.idealOfSet_contraction] at h3)⟩
  have hHle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D R cπ nπ) ≤ Q → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ P := fun h =>
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_of_comap_inclusion_le hR ht hP hcP (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isHomogeneousIdeal_divisorIdeal hR hc hπ D (hu D hD)) (by rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.idealOfSet_divisorContraction] at h)
  have hND1 : ∀ D' : {D' : Fin r // D' ∉ Dset.erase D ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)
      (if D' = D then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D R cπ nπ else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (dG D')) ≤ Q}, D'.1 = D → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ P :=
    fun D' h => hHle (by have := D'.2.2; rw [if_pos h] at this; exact this)
  have hND2 : ∀ D' : {D' : Fin r // D' ∉ Dset.erase D ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)
      (if D' = D then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D R cπ nπ else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (dG D')) ≤ Q}, D'.1 ≠ D →
      D'.1 ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D'.1) ≤ P :=
    fun D' h => hdle D'.1 h D'.2.1 (by have := D'.2.2; rw [if_neg h] at this; exact this)
  let σ1 : {i : Fin s // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (zG i)) ≤ Q} → Fin d :=
    fun i => σ (Sum.inl ⟨i.1, hzle i.1 i.2⟩)
  let σ2 : {D' : Fin r // D' ∉ Dset.erase D ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (if D' = D then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D R cπ nπ else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (dG D')) ≤ Q} → Fin d :=
    fun D' => if h : D'.1 = D then (hH (hND1 D' h)).choose else σ (Sum.inr ⟨D'.1, hND2 D' h⟩)
  have hσ2p : ∀ D' (h : D'.1 = D), σ2 D' = (hH (hND1 D' h)).choose := fun D' h => dif_pos h
  have hσ2n : ∀ D' (h : D'.1 ≠ D), σ2 D' = σ (Sum.inr ⟨D'.1, hND2 D' h⟩) := fun D' h => dif_neg h
  refine ⟨hreg0, d, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht hop.isHomogeneousOfDegree_generator hop.odd_generatorWeight hy, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartParameter_homogeneous ht hop.isHomogeneousOfDegree_generator hop.odd_generatorWeight hy, hrsp0, Sum.elim σ1 σ2, ?_, ?_, ?_⟩
  · rintro (a | a) (b | b) hab
    · simp only [Sum.elim_inl] at hab
      have := Sum.inl_injective (hσ hab)
      have h2 : a.1 = b.1 := Subtype.mk.inj this
      exact congrArg Sum.inl (Subtype.ext h2)
    · simp only [Sum.elim_inl, Sum.elim_inr] at hab
      by_cases hb : b.1 = D
      · rw [hσ2p b hb] at hab
        exact absurd hab ((hH (hND1 b hb)).choose_spec.2 (Sum.inl ⟨a.1, hzle a.1 a.2⟩))
      · rw [hσ2n b hb] at hab
        exact absurd (hσ hab) Sum.inl_ne_inr
    · simp only [Sum.elim_inl, Sum.elim_inr] at hab
      by_cases ha : a.1 = D
      · rw [hσ2p a ha] at hab
        exact absurd hab.symm ((hH (hND1 a ha)).choose_spec.2 (Sum.inl ⟨b.1, hzle b.1 b.2⟩))
      · rw [hσ2n a ha] at hab
        exact absurd (hσ hab) Sum.inr_ne_inl
    · simp only [Sum.elim_inr] at hab
      by_cases ha : a.1 = D
      · by_cases hb : b.1 = D
        · exact congrArg Sum.inr (Subtype.ext (ha.trans hb.symm))
        · rw [hσ2p a ha, hσ2n b hb] at hab
          exact absurd hab.symm ((hH (hND1 a ha)).choose_spec.2 (Sum.inr ⟨b.1, hND2 b hb⟩))
      · by_cases hb : b.1 = D
        · rw [hσ2n a ha, hσ2p b hb] at hab
          exact absurd hab ((hH (hND1 b hb)).choose_spec.2 (Sum.inr ⟨a.1, hND2 a ha⟩))
        · rw [hσ2n a ha, hσ2n b hb] at hab
          have := Sum.inr_injective (hσ hab)
          have h2 : a.1 = b.1 := Subtype.mk.inj this
          exact congrArg Sum.inr (Subtype.ext h2)
  · intro i
    show (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (zG i.1))).map _ = _
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.idealOfSet_contraction]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.map_comap_eq_span_homogeneousToZeroPart hR ht hop hcP (hzh i.1) (hy _) (hσz ⟨i.1, hzle i.1 i.2⟩)
  · intro D'
    show (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (if D'.1 = D then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D R cπ nπ else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (dG D'.1))).map _ =
      Ideal.span {algebraMap _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht hop.isHomogeneousOfDegree_generator hop.odd_generatorWeight hy (σ2 D'))}
    by_cases h : D'.1 = D
    · rw [if_pos h, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.idealOfSet_divisorContraction, hσ2p D' h]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.map_comap_eq_span_homogeneousToZeroPart hR ht hop hcP (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isHomogeneousIdeal_divisorIdeal hR hc hπ D (hu D hD)) (hy _) (hH (hND1 D' h)).choose_spec.1
    · rw [if_neg h, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.idealOfSet_contraction, hσ2n D' h]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.map_comap_eq_span_homogeneousToZeroPart hR ht hop hcP (hdh D'.1 (hND2 D' h).1) (hy _) (hσd ⟨D'.1, hND2 D' h⟩)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.GradedNormalCrossings
