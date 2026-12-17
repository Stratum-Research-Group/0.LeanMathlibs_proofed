import Foliation.Curves.GlobalStep.ExtendedIdealChart

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra GlobalStep

universe u

theorem blowupExtendedIdealGaloisDescent : BlowupExtendedIdealGaloisDescent.{u} := by
  intro k K _ _ _ _ A hA L _ _ _ _ _ _ At hAt SA hSAfin hSAA hSA0
  have := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hv := ChartProperties.normalVarietyProperties k
  have hAtc : IsAffineChart At := isChart_of_coe_eq_integralClosureInField hA At hAt
  have hWA : IsNormalVariety (spec A) := hv.spec_var hA
  have hWAt : IsNormalVariety (spec At) := hv.spec_var hAtc
  have hBch : ∀ s, IsAffineChart (normalizedBlowupChart A SA s) := fun s => ((ChartProperties.normalizedBlowupChartDescription k).blc_chart hA hSAfin).1
  have hBN : ∀ s, ∀ x : K, IsIntegral (normalizedBlowupChart A SA s) x → x ∈ normalizedBlowupChart A SA s := fun s => (hBch s).2.2
  have hBt : ∀ s, (normalizedBlowupChart At (algebraMap K L '' SA) (algebraMap K L s) : Set L) = integralClosureSet (normalizedBlowupChart A SA s) :=
    fun s => blc_eq_integralClosureInField A At hAt SA s
  have hle_nbl : ∀ {k' F : Type u} [Field k'] [Field F] [Algebra k' F] {B : Subalgebra k' F} {J : IdealSheaf k' F}
      {R' : Subalgebra k' F}, R' ∈ normalizedBlowup (spec B) J → B ≤ R' := by
    intro k' F _ _ _ B J R' h
    obtain ⟨R, hR, j, hj, hj0, A', hA', hsp, hd⟩ := h
    exact (Localizations.le_of_mem_spec hR).trans hd.1

  have hpt : ∀ p ∈ normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA)), ∃ s ∈ SA, s ≠ 0 ∧
      ∃ (P : Ideal (normalizedBlowupChart At (algebraMap K L '' SA) (algebraMap K L s))) (_ : P.IsPrime),
        p = localizationAt _ P ∧ contraction (K := K) p ∈ spec (normalizedBlowupChart A SA s) := by
    intro p hp
    obtain ⟨_, ⟨s, hs, rfl⟩, hs0, hsp⟩ :=
      NormalizedBlowupChartDescription.exists_mem_spec_normalizedBlowupChart hb hv hWAt subset_rfl (fun R _ => rfl) hp (hle_nbl hp)
    have hs0' : s ≠ 0 := fun h => hs0 (by rw [h, map_zero])
    obtain ⟨P, hP, rfl⟩ := hsp
    exact ⟨s, hs, hs0', P, hP, rfl, contraction_localizationAt_mem_spec (normalizedBlowupChart A SA s) (hBN s) _ (hBt s) P⟩
  refine ⟨fun p hp => ?_, fun R hR => ?_, fun p hp p' hp' he => ?_⟩
  · obtain ⟨s, hs, hs0, P, hP, rfl, hc⟩ := hpt p hp
    exact (NormalizedBlowupChartDescription.mem_normalizedBlowup_of_mem_spec_chart hb subset_rfl (fun R _ => rfl) hs hs0 hc).1
  · obtain ⟨s, hs, hs0, hsp⟩ := NormalizedBlowupChartDescription.exists_mem_spec_normalizedBlowupChart hb hv hWA subset_rfl (fun R _ => rfl) hR (hle_nbl hR)
    obtain ⟨q, hq, rfl⟩ := hsp
    obtain ⟨P, hP, hPq⟩ := exists_isPrime_lying_over_of_coe_eq_Ocl (normalizedBlowupChart A SA s) (hBN s) _ (hBt s) q
    have hs0' : algebraMap K L s ≠ 0 := by rwa [ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]
    refine ⟨localizationAt _ P, (NormalizedBlowupChartDescription.mem_normalizedBlowup_of_mem_spec_chart hb (W := spec At) (S := algebraMap K L '' SA) subset_rfl
      (fun R _ => rfl) (Set.mem_image_of_mem _ hs) hs0' ⟨P, hP, rfl⟩).1, ?_⟩
    refine Localizations.eq_of_mem_spec_of_isUnitIn_iff ⟨q, hq, rfl⟩ (contraction_localizationAt_mem_spec (normalizedBlowupChart A SA s) (hBN s) _ (hBt s) P) fun a => ?_
    rw [isUnitIn_contraction_localizationAt_iff (normalizedBlowupChart A SA s) _ (hBt s) P (algebraMap_mem_of_coe_eq_Ocl (normalizedBlowupChart A SA s) _ (hBt s) a.2)]
    have h1 := Localizations.mem_iff_not_isUnitIn_localizationAt hq a
    have h2 := hPq a
    constructor
    · intro hu hP'; exact (h1.1 (h2.1 hP')) hu
    · intro hn; by_contra hu; exact hn (h2.2 (h1.2 hu))
  · obtain ⟨s, hs, hs0, P, hP, rfl, hc⟩ := hpt p hp
    have hs0' : algebraMap K L s ≠ 0 := by rwa [ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]
    obtain ⟨_, ⟨s', hs', rfl⟩, hs0'', hsp'⟩ :=
      NormalizedBlowupChartDescription.exists_mem_spec_normalizedBlowupChart hb hv hWAt subset_rfl (fun R _ => rfl) hp' (hle_nbl hp')
    have hp'N : IsNormal p' := NormalizedBlowupChartDescription.isNormal_of_mem_spec (NormalizedBlowupChartDescription.isNormal_normalize hb _) hsp'
    have hBtp' : (normalizedBlowupChart At (algebraMap K L '' SA) (algebraMap K L s)) ≤ p' := by
      intro x hx
      have hx' : x ∈ (integralClosureInField (normalizedBlowupChart A SA s) : Set L) := by
        have h := hBt s; rw [← integralClosureInField_eq_Ocl] at h; rw [← h]; exact hx
      rw [mem_integralClosureInField_iff_isIntegral_subalgebraImageInExtension] at hx'
      have hle : subalgebraImageInExtension (L := L) (normalizedBlowupChart A SA s) ≤ p' := by
        intro y hy
        obtain ⟨b, hb', rfl⟩ := mem_subalgebraImageInExtension.1 hy
        have : b ∈ contraction (K := K) p' := he ▸ (Localizations.le_of_mem_spec hc hb')
        exact mem_contraction_iff_algebraMap_mem.1 this
      exact hp'N x (isIntegral_of_le_subalgebra hle hx')
    have hIdl : IsCoherentIdeal (spec At) (fun R => spanIn R (algebraMap K L '' SA)) := by
      intro A' _ hsub
      refine ⟨algebraMap K L '' SA, hSAfin.image _, ?_, ?_, fun R _ => rfl⟩
      · rintro _ ⟨a, ha, rfl⟩
        have hAtA' : At ≤ A' := fun x hx =>
          Localizations.mem_iff_forall_mem_spec.2 fun R hR => Localizations.le_of_mem_spec (hsub hR) hx
        exact hAtA' (algebraMap_mem_of_coe_eq_integralClosureInField hAt (hSAA ha))
      · obtain ⟨f, hf, hf0⟩ := hSA0
        exact ⟨_, ⟨f, hf, rfl⟩, by rwa [ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]⟩
    have hWv : IsNormalVariety (normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA))) :=
      ((ChartProperties.normalizedBlowupChartDescription k).var hWAt hIdl).1
    have hspW : spec (normalizedBlowupChart At (algebraMap K L '' SA) (algebraMap K L s)) ⊆ normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA)) := fun R hR =>
      (NormalizedBlowupChartDescription.mem_normalizedBlowup_of_mem_spec_chart hb (W := spec At) (S := algebraMap K L '' SA) subset_rfl (fun R _ => rfl)
        (Set.mem_image_of_mem _ hs) hs0' hR).1
    obtain ⟨P', hP', rfl⟩ := hv.chart_mem hWv hspW hp' hBtp'
    refine exists_algEquiv_localizationAt_eq_map_of_same_contraction (normalizedBlowupChart A SA s) (hBN s) (normalizedBlowupChart At (algebraMap K L '' SA) (algebraMap K L s)) (hBt s) P P' fun c => ?_
    have e1 := isUnitIn_contraction_localizationAt_iff (normalizedBlowupChart A SA s) (normalizedBlowupChart At (algebraMap K L '' SA) (algebraMap K L s)) (hBt s) P (algebraMap_mem_of_coe_eq_Ocl (normalizedBlowupChart A SA s) (normalizedBlowupChart At (algebraMap K L '' SA) (algebraMap K L s)) (hBt s) c.2)
    have e2 := isUnitIn_contraction_localizationAt_iff (normalizedBlowupChart A SA s) (normalizedBlowupChart At (algebraMap K L '' SA) (algebraMap K L s)) (hBt s) P' (algebraMap_mem_of_coe_eq_Ocl (normalizedBlowupChart A SA s) (normalizedBlowupChart At (algebraMap K L '' SA) (algebraMap K L s)) (hBt s) c.2)
    rw [he] at e1
    constructor
    · intro h; by_contra h'; exact (e1.1 (e2.2 h')) h
    · intro h; by_contra h'; exact (e2.1 (e1.2 h')) h

end Foliation.Curves.GlobalStep
