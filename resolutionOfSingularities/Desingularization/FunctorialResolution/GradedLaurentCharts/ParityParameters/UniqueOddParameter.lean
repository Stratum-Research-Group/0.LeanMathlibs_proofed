import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousRegularParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.DivisorRadical
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.ParameterPrimes
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.UniqueOddParameter
universe u

section

open AddMonoidAlgebra IsLocalRing

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.homogeneous_single (m : Fin r → ℤ) (a : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (single m a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m := by
  classical
  intro x hx
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, coeff_single, Finsupp.single_apply] at hx
  split_ifs at hx with h
  · exact h.symm
  · exact absurd rfl hx

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.coordinate_oddAt (D : Fin r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  ⟨Pi.single D 1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.homogeneous_single _ _, by simp⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.coordinate_ne_zero (D : Fin r) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => f.coeff (Pi.single D 1)) h
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, coeff_single] at this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.exists_unique_odd_parameter_generating_divisorIdeal (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hN : IsNoetherianRing R) (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    {Dset : Finset (Fin r)} (hu : ∀ E ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E ∈ R) (hRoot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset)
    (P : Ideal R) [P.IsPrime] (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) [IsRegularLocalRing (Localization.AtPrime P)]
    {d : ℕ} {y : Fin d → R} (hy : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y)
    {D : Fin r} (hD : D ∈ Dset) (hDP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ P) :
    ∃ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∧ (∀ b, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) → b = j) ∧
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ).map (algebraMap R (Localization.AtPrime P)) =
        Ideal.span {algebraMap R (Localization.AtPrime P) (y j)} ∧
      (Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap (algebraMap R (Localization.AtPrime P)) ∈
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ).minimalPrimes ∧
      (⟨_, hπ⟩ : R) ∉
        (Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap (algebraMap R (Localization.AtPrime P)) := by
  classical
  have hOH := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.oddIdeal_le_divisorIdeal hRoot hu hD
  have hgen := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal_localization_eq_span_oddParameters k K r D R hR hN P hP (hOH.trans hDP) d y hy hrsp
  obtain ⟨Q, hQmin, hQP⟩ := Ideal.exists_minimalPrimes_le hDP
  have hQp : Q.IsPrime := hQmin.1.1
  have hπQ : (⟨_, hπ⟩ : R) ∉ Q := by
    intro h
    obtain ⟨t, ht, hmul⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hQmin h
    exact ht (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.mem_divisorIdeal_of_pi_mul D hc hπ (hu D hD) hmul)
  have huQ : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, hu D hD⟩ : R) ∈ Q := hQmin.1.2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.coordinate_mem_divisorIdeal D (hu D hD))
  have hQu : Q ∈ (Ideal.span {(⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, hu D hD⟩ : R)}).minimalPrimes := by
    refine ⟨⟨hQp, (Ideal.span_singleton_le_iff_mem _).mpr huQ⟩, fun q hq hqQ => ?_⟩
    haveI := hq.1
    exact hQmin.2 ⟨hq.1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.divisorIdeal_le_of_coordinate_mem D hc hπ (hu D hD) q (fun h => hπQ (hqQ h))
      ((Ideal.span_singleton_le_iff_mem _).mp hq.2)⟩ hqQ
  have hht : Q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hQu
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime P)) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors P)
  obtain ⟨a, ha⟩ : ∃ a, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
    by_contra hne
    push_neg at hne
    have h1 : algebraMap R (Localization.AtPrime P) (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, hu D hD⟩ : R) ∈
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R (Localization.AtPrime P)) :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.coordinate_oddAt D))
    rw [hgen] at h1
    have hempty : {j | _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun j hj => hne j hj)
    rw [hempty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at h1
    have h2 := hinj (h1.trans (map_zero _).symm)
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.coordinate_ne_zero D (congrArg Subtype.val h2)
  have hyaQ : y a ∈ Q := hQmin.1.2 (hOH (Ideal.subset_span ha))
  haveI hprime := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.span_parameter_isPrime hrsp a
  obtain ⟨Qa, hQa⟩ : ∃ Qa : Ideal R,
      Qa = (Ideal.span {algebraMap R (Localization.AtPrime P) (y a)}).comap
        (algebraMap R (Localization.AtPrime P)) :=
    ⟨_, rfl⟩
  have hQap : Qa.IsPrime := by rw [hQa]; exact Ideal.comap_isPrime _ _
  have hQaQ : Qa ≤ Q := by
    intro x hx
    rw [hQa, Ideal.mem_comap] at hx
    have h1 : algebraMap R (Localization.AtPrime P) x ∈ Q.map (algebraMap R (Localization.AtPrime P)) :=
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ hyaQ))) hx
    have h2 := IsLocalization.under_map_of_isPrime_disjoint P.primeCompl (Localization.AtPrime P) hQp
      (Set.disjoint_left.mpr fun z hz hzQ => hz (hQP hzQ))
    rw [← h2]; exact h1
  have hya0 : y a ≠ 0 := fun h => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_ne_zero hrsp a (by rw [h, map_zero])
  have hbot : (⊥ : Ideal R) < Qa := by
    refine bot_lt_iff_ne_bot.mpr fun h => hya0 ?_
    have : y a ∈ Qa := by rw [hQa, Ideal.mem_comap]; exact Ideal.mem_span_singleton_self _
    rw [h, Ideal.mem_bot] at this; exact this
  have hQaeq : Qa = Q := by
    by_contra hne
    have hlt : Qa < Q := lt_of_le_of_ne hQaQ hne
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h4 : (1 : ℕ∞) ≤ Qa.height := le_trans le_add_self h1
    have h3 : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add_left h4 1).trans (h2.trans hht)
    exact absurd h3 (by norm_num)
  have huniq : ∀ b, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) → b = a := by
    intro b hb
    by_contra hba
    have hyb : y b ∈ Qa := by rw [hQaeq]; exact hQmin.1.2 (hOH (Ideal.subset_span hb))
    rw [hQa, Ideal.mem_comap] at hyb
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.parameter_not_mem_span_other hrsp (Ne.symm hba) hyb
  have hHQa : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ Qa := by rw [hQaeq]; exact hQmin.1.2
  have hmap : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ).map (algebraMap R (Localization.AtPrime P)) =
      Ideal.span {algebraMap R (Localization.AtPrime P) (y a)} := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, ← hQa]; exact hHQa
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_map_of_mem _ (hOH (Ideal.subset_span ha))))
  refine ⟨a, ha, huniq, hmap, ?_, ?_⟩
  · rw [← hQa, hQaeq]; exact hQmin
  · rw [← hQa, hQaeq]; exact hπQ

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.UniqueOddParameter
