import Desingularization.SemistableReduction.PolydiscInvariance.GaussExtensionContinuity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem continuousOn_biUnion_of_isClosed {α X : Type*} [TopologicalSpace X] {f : X → ℝ} (s : Set α) (hs : s.Finite)
    (C : α → Set X) (hC : ∀ a ∈ s, IsClosed (C a)) (hf : ∀ a ∈ s, ContinuousOn f (C a)) :
    ContinuousOn f (⋃ a ∈ s, C a) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha hs ih =>
    rw [Set.biUnion_insert]
    exact (hf a (Set.mem_insert a s)).union_of_isClosed
      (ih (fun b hb => hC b (Set.mem_insert_of_mem a hb)) (fun b hb => hf b (Set.mem_insert_of_mem a hb)))
      (hC a (Set.mem_insert a s)) (hs.isClosed_biUnion fun b hb => hC b (Set.mem_insert_of_mem a hb))

variable {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {η : Desingularization.LogRegularModels.SeminormPoint k K} {ζ : (ι → ℝ) → Desingularization.LogRegularModels.SeminormPoint k K'} {S : Set (ι → ℝ)}

theorem isClosed_setOf_mem_ring_toFun_le_one (hS : IsClosed S) (hpos : ∀ c ∈ S, ∀ a, 0 < c a) (hG : ∀ c ∈ S, IsGaussExtension i v c η (ζ c)) (g : K') :
    IsClosed {c | c ∈ S ∧ g ∈ (ζ c).R ∧ (ζ c).v g ≤ 1} := by
  by_cases h : ∃ c₀ ∈ S, g ∈ (ζ c₀).R
  · obtain ⟨c₀, hc₀, hg⟩ := h
    have e : {c | c ∈ S ∧ g ∈ (ζ c).R ∧ (ζ c).v g ≤ 1} = S ∩ (fun c => (ζ c).v g) ⁻¹' Set.Iic 1 := by
      ext c; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, mem_ring_of_isGaussExtension hpos hG hc₀ h.1 hg, h.2⟩⟩
    rw [e]
    exact (continuousOn_toFun_of_isGaussExtension hpos hG g).preimage_isClosed_of_isClosed hS isClosed_Iic
  · push Not at h
    have e : {c | c ∈ S ∧ g ∈ (ζ c).R ∧ (ζ c).v g ≤ 1} = ∅ := by
      ext c; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hc hg => absurd hg (h c hc)
    rw [e]; exact isClosed_empty

theorem exists_isClosed_continuousOn_idealNorm_chart (hB : SubalgebraSpectrumProperties k) (hPF : SeminormPointProperties k) {W : Desingularization.LogRegularModels.Model k K'} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K'} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    (hS : IsClosed S) (hpos : ∀ c ∈ S, ∀ a, 0 < c a) (hG : ∀ c ∈ S, IsGaussExtension i v c η (ζ c))
    {A : Subalgebra k K'} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hsub : Desingularization.LogRegularModels.spec A ⊆ W) :
    ∃ C : Set (ι → ℝ), IsClosed C ∧ C ⊆ S ∧ ContinuousOn (fun c => Desingularization.LogRegularModels.idealNorm W J (ζ c)) C ∧
      ∀ c ∈ S, (∃ R ∈ Desingularization.LogRegularModels.spec A, (ζ c).HasCenter R) → c ∈ C := by
  classical
  obtain ⟨G, hGA⟩ := hA.1
  obtain ⟨T, hTfin, hTA, ⟨f₀, hf₀T, -⟩, hJT⟩ := hJ A hA hsub
  refine ⟨{c | c ∈ S ∧ ∀ g ∈ G, g ∈ (ζ c).R ∧ (ζ c).v g ≤ 1}, ?_, fun c hc => hc.1, ?_, ?_⟩
  · have e : {c | c ∈ S ∧ ∀ g ∈ G, g ∈ (ζ c).R ∧ (ζ c).v g ≤ 1} =
        S ∩ ⋂ g ∈ G, {c | c ∈ S ∧ g ∈ (ζ c).R ∧ (ζ c).v g ≤ 1} := by
      ext c; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, fun g hg => ⟨h.1, h.2 g hg⟩⟩, fun h => ⟨h.1, fun g hg => (h.2 g hg).2⟩⟩
    rw [e]
    exact hS.inter (isClosed_biInter fun g _ => isClosed_setOf_mem_ring_toFun_le_one hS hpos hG g)
  · have hF : ContinuousOn (fun c => hTfin.toFinset.fold max 0 fun g => (ζ c).v g) S :=
      continuousOn_fold_max _ _ 0 fun g _ => continuousOn_toFun_of_isGaussExtension hpos hG g
    refine (hF.mono (by intro c hc; exact hc.1)).congr fun c hc => ?_
    have hle : ∀ x ∈ A, x ∈ (ζ c).R ∧ (ζ c).v x ≤ 1 := by
      intro x hx; rw [← hGA] at hx; exact mem_ring_and_le_one_of_mem_adjoin (ζ c) hc.2 hx
    obtain ⟨R, hR, hcen⟩ := hPF.cen_ex (w := ζ c) (fun x hx => (hle x hx).1) (fun x hx => (hle x hx).2)
    have hAR : A ≤ R := ((hB.spec_iff).1 hR).2.1
    have hn := hPF.norm (J := J) hW (hsub hR) hcen hTfin ⟨f₀, hf₀T⟩ (hTA.trans hAR) (hJT R hR)
    obtain ⟨g₀, hg₀, he⟩ := hn.1
    apply le_antisymm
    · rw [he]; exact (Finset.le_fold_max _).2 (Or.inr ⟨g₀, hTfin.mem_toFinset.2 hg₀, le_rfl⟩)
    · refine (Finset.fold_max_le _).2 ⟨?_, fun g hg => hn.2 g ?_⟩
      · rw [he]; exact (ζ c).nonneg _
      · rw [hJT R hR]; exact Submodule.subset_span (hTfin.mem_toFinset.1 hg)
  · rintro c hc ⟨R, hR, hcen⟩
    have hAR : A ≤ R := ((hB.spec_iff).1 hR).2.1
    refine ⟨hc, fun g hg => ?_⟩
    have hgA : g ∈ A := by rw [← hGA]; exact Algebra.subset_adjoin hg
    exact ⟨hcen.1 (hAR hgA), (hcen.2 g (hAR hgA)).1⟩

theorem continuousOn_idealNorm_of_isGaussExtension (hB : SubalgebraSpectrumProperties k) (hPF : SeminormPointProperties k) {W : Desingularization.LogRegularModels.Model k K'} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K'} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    (hS : IsClosed S) (hpos : ∀ c ∈ S, ∀ a, 0 < c a) (hG : ∀ c ∈ S, IsGaussExtension i v c η (ζ c))
    (hcen : ∀ c ∈ S, ∃ R ∈ W, (ζ c).HasCenter R) : ContinuousOn (fun c => Desingularization.LogRegularModels.idealNorm W J (ζ c)) S := by
  classical
  obtain ⟨s, hsfin, -, hsch, hWeq⟩ := hW.1
  have hsub : ∀ A ∈ s, Desingularization.LogRegularModels.spec A ⊆ W := fun A hA => by
    rw [hWeq]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec A) hA
  have key : ∀ A : Subalgebra k K', ∃ C : Set (ι → ℝ), IsClosed C ∧ C ⊆ S ∧
      ContinuousOn (fun c => Desingularization.LogRegularModels.idealNorm W J (ζ c)) C ∧ (A ∈ s → ∀ c ∈ S, (∃ R ∈ Desingularization.LogRegularModels.spec A, (ζ c).HasCenter R) → c ∈ C) := by
    intro A
    by_cases hA : A ∈ s
    · obtain ⟨C, h1, h2, h3, h4⟩ := exists_isClosed_continuousOn_idealNorm_chart hB hPF hW hJ hS hpos hG (hsch A hA) (hsub A hA)
      exact ⟨C, h1, h2, h3, fun _ => h4⟩
    · exact ⟨∅, isClosed_empty, Set.empty_subset _, continuousOn_empty _, fun h => absurd h hA⟩
  choose C hC1 hC2 hC3 hC4 using key
  have hcov : S ⊆ ⋃ A ∈ s, C A := by
    intro c hc
    obtain ⟨R, hRW, hcen⟩ := hcen c hc
    rw [hWeq] at hRW
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hRW
    exact Set.mem_iUnion₂.2 ⟨A, hA, hC4 A hA c hc ⟨R, hRA, hcen⟩⟩
  exact (continuousOn_biUnion_of_isClosed s hsfin C (fun A _ => hC1 A) (fun A _ => hC3 A)).mono hcov

end Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
