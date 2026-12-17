import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SeriesCoeffInSubfield
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoefficientStableSubfields Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeparableCoeffSubfield
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem mapsFieldOfDefinitionToPowerSeries_of_isTranslationBy {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] (x : σ → K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom vk K σ) (hm : IsDeformationMap τ₀) (ht : IsTranslationBy τ₀ x ε X 1) (hs : IsSeparablyGenerated vk x) (K₁ : Subfield K) (hK₁ : IsFieldOfDefinition vk K₁) :
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ₀ := by
  classical
  obtain ⟨C₀, hK₀, hx⟩ := exists_isFieldOfDefinition_adjoin_constants_and_mem hK₁ (Finset.univ.image x)
  generalize Subfield.closure ((K₁ : Set K) ∪ algebraMap k K '' (C₀ : Set k)) = K₀ at hK₀ hx
  replace hx : ∀ i, x i ∈ K₀ := fun i => hx _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
  obtain ⟨S, hS⟩ := hK₀.fg
  have hE₀ : ∀ c ∈ DiscretelyValuedBaseSubfield.E₀ vk, algebraMap k K c ∈ K₀ := fun c hc => by
    rw [hS]; exact Subfield.subset_closure (Or.inl ⟨c, hc, rfl⟩)
  have hSK : ∀ s ∈ S, s ∈ K₀ := fun s hs => by
    rw [hS]; exact Subfield.subset_closure (Or.inr hs)
  let F₀ : Subfield K := Subfield.closure (algebraMap k K '' (DiscretelyValuedBaseSubfield.E₀ vk : Set k) ∪ Set.range x)
  have hF₀ : F₀ ≤ K₀ := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · exact hE₀ c hc
    · exact hx i
  let M := IntermediateField.adjoin k (Set.range x)
  have hM : ∀ m : M, (m : K) ∈ Subfield.closure ((F₀ : Set K) ∪ Set.range (algebraMap k K)) := by
    intro m
    have h1 : (m : K) ∈ M.toSubfield := m.2
    rw [IntermediateField.adjoin_toSubfield] at h1
    refine (Subfield.closure_le.mpr ?_) h1
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inr ⟨c, rfl⟩)
    · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inr ⟨i, rfl⟩)))
  obtain ⟨C, hC⟩ := exists_finset_mem_closure_image_of_mem_closure_range (k := k) F₀ (S.biUnion fun s => ((minpoly M s).map (algebraMap M K)).coeffs) (by
    intro h hh
    obtain ⟨s, -, hh⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hh
    rw [Polynomial.coeff_map]
    exact hM _)
  let F : Subfield K := Subfield.closure ((F₀ : Set K) ∪ algebraMap k K '' (C : Set k))
  let K₂ : Subfield K := Subfield.closure ((K₀ : Set K) ∪ algebraMap k K '' (C : Set k))
  have hK₂ : IsFieldOfDefinition vk K₂ := isFieldOfDefinition_adjoin_finset_constants hK₀ C
  have hK₀₂ : K₀ ≤ K₂ := fun f hf => Subfield.subset_closure (Or.inl hf)
  have hFK : F ≤ K₂ := Subfield.closure_mono (Set.union_subset_union_left _ hF₀)
  have hsep : ∀ s ∈ (S : Set K), IsSeparable F s := by
    intro s hsS
    refine isSeparable_subfield_of_minpoly_coeff_mem (M := M) F s (hs s) fun n => ?_
    by_cases h0 : ((minpoly M s).map (algebraMap M K)).coeff n = 0
    · rw [Polynomial.coeff_map] at h0; rw [h0]; exact F.zero_mem
    · rw [← Polynomial.coeff_map]
      exact hC _ (Finset.mem_biUnion.mpr ⟨s, hsS, Polynomial.coeff_mem_coeffs h0⟩)
  let B := IntermediateField.adjoin F (S : Set K)
  have hBsep : Algebra.IsSeparable F B := (IntermediateField.isSeparable_adjoin_iff_isSeparable F K).mpr hsep
  have hU : (algebraMap F B).FormallyUnramified :=
    RingHom.formallyUnramified_algebraMap.mpr (Algebra.FormallyUnramified.of_isSeparable F B)
  have hBK : ∀ z : B, (z : K) ∈ K₂ := by
    intro z
    have h1 : (z : K) ∈ B.toSubfield := z.2
    rw [IntermediateField.adjoin_toSubfield] at h1
    refine (Subfield.closure_le.mpr ?_) h1
    rintro _ (⟨c, rfl⟩ | hsS)
    · exact hFK c.2
    · exact hK₀₂ (hSK _ hsS)
  have hFB : ∀ f ∈ F, f ∈ B := fun f hf => B.algebraMap_mem (⟨f, hf⟩ : F)
  have hKB : ∀ f ∈ K₂, f ∈ B := by
    intro f hf
    refine (Subfield.closure_le (t := B.toSubfield)).mpr ?_ hf
    rintro y (hy | ⟨c, hc, rfl⟩)
    · rw [SetLike.mem_coe, hS] at hy
      refine (Subfield.closure_le (t := B.toSubfield)).mpr ?_ hy
      rintro _ (⟨c, hc, rfl⟩ | hsS)
      · exact hFB _ (Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inl ⟨c, hc, rfl⟩))))
      · exact IntermediateField.subset_adjoin F _ hsS
    · exact hFB _ (Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩))
  have hconstK : ∀ c : k, algebraMap k K c ∈ K₂ →
      algebraMap k K c ∈ coeffStableSubfield (τ₀ : K →+* MvPowerSeries σ K) K₂ := by
    intro c hc
    refine mem_coeffStableSubfield_iff.mpr ((mem_seriesCoeffInSubfield_iff K₂ _).mp ?_)
    show τ₀ (algebraMap k K c) ∈ seriesCoeffInSubfield K₂
    rw [τ₀.commutes c, MvPowerSeries.algebraMap_apply]
    exact C_mem_seriesCoeffInSubfield K₂ hc
  have hbase : F ≤ coeffStableSubfield (τ₀ : K →+* MvPowerSeries σ K) K₂ := by
    rw [Subfield.closure_le]
    rintro y (hy | ⟨c, hc, rfl⟩)
    · refine (Subfield.closure_le (t := coeffStableSubfield (τ₀ : K →+* MvPowerSeries σ K) K₂)).mpr ?_ hy
      rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      · exact hconstK c (hK₀₂ (hE₀ c hc))
      · refine mem_coeffStableSubfield_iff.mpr ((mem_seriesCoeffInSubfield_iff K₂ _).mp ?_)
        show τ₀ (x i) ∈ seriesCoeffInSubfield K₂
        rw [ht i]
        have hxi := C_mem_seriesCoeffInSubfield (σ := σ) K₂ (hK₀₂ (hx i))
        have h1 := C_mem_seriesCoeffInSubfield (σ := σ) K₂ K₂.one_mem
        split_ifs
        · exact mul_mem hxi (add_mem (one_mem _) (mul_mem h1 (X_mem_seriesCoeffInSubfield K₂ i)))
        · exact add_mem hxi (mul_mem h1 (X_mem_seriesCoeffInSubfield K₂ i))
    · exact hconstK c (Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩))
  refine ⟨K₂, hK₂, fun f hf d => ?_⟩
  exact Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.coeff_mem_of_formallyUnramified K₂ (algebraMap F B) hU ((τ₀ : K →+* MvPowerSeries σ K).comp (algebraMap B K))
    (fun p e => mem_coeffStableSubfield_iff.mp (hbase p.2) e) (fun z => by
      show constantCoeff (τ₀ (z : K)) ∈ K₂
      rw [hm]; exact hBK z) ⟨f, hKB f hf⟩ d

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
