import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.IntegralSaturation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup

universe u

theorem normalizedBlowupChart_productChart_comm (kb : Type u) [Field kb] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.NormalizedBlowupChartProductChartComm kb := by
  intro Kb K _ _ _ _ N ι β hind hgen A h S s hA hSf hSA hs hs0 hh h0
  classical
  set C : Subalgebra kb Kb := Algebra.adjoin kb ((A : Set Kb) ∪ (fun f => f / s) '' S) with hCdef
  set E : Subalgebra kb K := Algebra.adjoin kb (ι '' (C : Set Kb) ∪ Set.range β) with hEdef
  set D : Subalgebra kb K :=
    Algebra.adjoin kb ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ι β A h : Set K) ∪ (fun f => f / ι s) '' (ι '' S))
    with hDdef
  have hAC : A ≤ C := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hhE : h ∈ E := Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hAC)) hh
  have hProductChartLe : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ι β A h ≤ D := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hhP : h ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ι β A h := Algebra.adjoin_mono (Set.subset_union_left) hh
  have hhD : h ∈ D := hProductChartLe hhP
  have hCD : ∀ c ∈ C, ι c ∈ D := by
    have hle : C ≤ D.comap ι := by
      refine Algebra.adjoin_le ?_
      rintro y (hy | ⟨f, hf, rfl⟩)
      · exact hProductChartLe (Algebra.subset_adjoin (Or.inl (Or.inl ⟨y, hy, rfl⟩)))
      · show ι (f / s) ∈ D
        rw [map_div₀]
        exact Algebra.subset_adjoin (Or.inr ⟨ι f, ⟨f, hf, rfl⟩, rfl⟩)
    exact fun c hc => hle hc
  have hDp : D ≤ IntegralSaturation.saturationByPowers E hhE := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨_, ⟨f, hf, rfl⟩, rfl⟩)
    · have hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ι β A h ≤ IntegralSaturation.saturationByPowers E hhE := by
        refine Algebra.adjoin_le ?_
        rintro y ((⟨a, ha, rfl⟩ | ⟨b, rfl⟩) | rfl)
        · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inl ⟨a, hAC ha, rfl⟩)⟩
        · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)⟩
        · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact E.one_mem⟩
      exact hP hy
    · refine ⟨0, ?_⟩
      show h ^ 0 * (ι f / ι s) ∈ E
      rw [pow_zero, one_mul, ← map_div₀]
      exact Algebra.subset_adjoin (Or.inl ⟨f / s, Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩), rfl⟩)
  have hind' : AlgebraicIndependent ι.toRingHom.fieldRange β := hind
  have hclos : Subfield.closure (Set.range ι ∪ Set.range β) = ⊤ := by
    have h1 := congrArg IntermediateField.toSubfield hgen
    rw [IntermediateField.adjoin_toSubfield] at h1
    have hsub : Set.range (algebraMap kb K) ⊆ Set.range ι ∪ Set.range β := by
      rintro _ ⟨c, rfl⟩
      exact Or.inl ⟨algebraMap kb Kb c, ι.commutes c⟩
    rw [Set.union_eq_right.2 hsub] at h1
    exact h1
  apply le_antisymm
  · show Algebra.adjoin kb {x | IsIntegral D x} ≤ _
    refine Algebra.adjoin_le ?_
    intro x hx
    obtain ⟨n, hn⟩ := IntegralSaturation.exists_isIntegral_pow_mul E D hhE hhD (fun d hd => hDp hd) hx
    have h1 := IntegralSaturation.mem_adjoin_integralClosure_of_isIntegral_adjoin kb Kb K ι β C hind' hclos (h ^ n * x) hn
    have h2 : Algebra.adjoin kb (ι '' {y : Kb | IsIntegral C y} ∪ Set.range β) ≤
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ι β (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart A S s) h := by
      refine Algebra.adjoin_le ?_
      rintro y (⟨t, ht, rfl⟩ | ⟨b, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨t, Algebra.subset_adjoin ht, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩))
    have hinv : h⁻¹ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ι β (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart A S s) h :=
      Algebra.subset_adjoin (Or.inr rfl)
    have hx' : x = (h ^ n * x) * h⁻¹ ^ n := by
      rw [mul_comm (h ^ n) x, mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, mul_one]
    rw [hx']
    exact Subalgebra.mul_mem _ (h2 h1) (Subalgebra.pow_mem _ hinv n)
  · refine Algebra.adjoin_le ?_
    rintro y ((⟨a, ha, rfl⟩ | ⟨b, rfl⟩) | rfl)
    · have hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart A S s ≤ (Algebra.adjoin kb {x : K | IsIntegral D x}).comap ι := by
        refine Algebra.adjoin_le ?_
        intro t ht
        exact Algebra.subset_adjoin (IntegralSaturation.isIntegral_map_of_forall_mem ι C D hCD ht)
      exact hN ha
    · exact (show β b ∈ Algebra.adjoin kb {x : K | IsIntegral D x} from Algebra.subset_adjoin
        (isIntegral_algebraMap (R := D)
          (x := (⟨_, hProductChartLe (Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩)))⟩ : D))))
    · exact (show h⁻¹ ∈ Algebra.adjoin kb {x : K | IsIntegral D x} from Algebra.subset_adjoin
        (isIntegral_algebraMap (R := D)
          (x := (⟨_, hProductChartLe (Algebra.subset_adjoin (Or.inr rfl))⟩ : D))))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup
