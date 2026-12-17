import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DominatesNonUnits
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePreimageOpenInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.mp h).2.1

theorem isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {z : Subalgebra k K}
    (hz : z ∈ W) : IsLocalSubalgebra z := by
  obtain ⟨A, hA, hzA, -⟩ := hV.pt hW hz
  exact (hB.pt ⟨A, hA, hzA⟩).1

theorem eq_of_dominates (hV : VarietyProperties k) (i : K →ₐ[k] K') {Y : BirationalSpace k K} (hY : IsNormalSeparatedVariety Y) {z : Subalgebra k K'}
    (hz : IsLocalSubalgebra z) {y y₁ : Subalgebra k K} (hy : y ∈ Y) (hy₁ : y₁ ∈ Y) (hd : Dominates z (y.map i))
    (hd₁ : Dominates z (y₁.map i)) : y₁ = y :=
  hV.dom_eq hY hy₁ hy (isLocalSubalgebra_comap i hz) (dominates_comap i hd₁) (dominates_comap i hd)

theorem pullbackIdeal_eq_spanIn_image (hV : VarietyProperties k) (i : K →ₐ[k] K') {Y : BirationalSpace k K} (hY : IsNormalSeparatedVariety Y) (I : IdealSheaf k K)
    {z : Subalgebra k K'} (hz : IsLocalSubalgebra z) {y : Subalgebra k K} (hy : y ∈ Y) (hd : Dominates z (y.map i)) :
    pullbackIdeal i Y I z = spanIn z (i '' I y) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R, hR, hdR, f, hf, rfl⟩
    rw [eq_of_dominates hV i hY hz hy hR hd hdR] at hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨y, hy, hd, f, hf, rfl⟩

theorem exists_invariantChart_isGeneratedOn_pullbackIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hG : GradedSubalgebraProperties k) (hI : IdealSheafProperties k) (i : K →ₐ[k] K')
    {j j' : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' j'} {Y : BirationalSpace k K} {W' : BirationalSpace k K'} {I : IdealSheaf k K}
    (hY : IsNormalSeparatedVariety Y) (hW : IsNormalSeparatedVariety W') (hYi : G.IsCoveredByGradedCharts Y) (hWi : G'.IsCoveredByGradedCharts W') (hIi : IsCoherentIdeal Y I)
    (hII : G.IsHomogeneousIdeal Y I) (hhom : ∀ f, IsHomogeneous G f → IsHomogeneous G' (i f))
    (hdom : ∀ z ∈ W', ∃ y ∈ Y, Dominates z (y.map i)) :
    ∀ z ∈ W', ∃ (A : Subalgebra k K') (S : Set K'), GlobalPresentations.IsAffineChart A ∧ G'.IsGradedSubalgebra A ∧ z ∈ spec A ∧ spec A ⊆ W' ∧ IsGeneratedOn A (pullbackIdeal i Y I) S ∧
      (∀ f ∈ S, IsHomogeneous G' f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty := by
  intro z hz
  obtain ⟨y, hy, hdy⟩ := hdom z hz
  obtain ⟨C, hC, hCi, hyC, hCY⟩ := hYi y hy
  obtain ⟨S₀, -, hgen, hShom, hS0, hSne⟩ := hI.inv_fin hIi hII hC hCi hCY
  obtain ⟨T₀, hT₀f, hT₀h, hCT⟩ := hG.gens hCi hC.1
  obtain ⟨A₀, hA₀, hA₀i, hzA₀, hA₀W⟩ := hWi z hz
  set B₀ : Subalgebra k K' := Algebra.adjoin k (i '' T₀) with hB₀
  have hB₀i : G'.IsGradedSubalgebra B₀ := by
    have := hG.adjoin (isGradedSubalgebra_bot G') (S := i '' T₀) (by rintro _ ⟨t, ht, rfl⟩; exact hhom t (hT₀h t ht))
    rwa [adjoin_bot_union] at this
  have hB₀fg : B₀.FG := by
    classical
    refine ⟨(hT₀f.image i).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
  have hCy : C ≤ y := le_of_mem_spec hB hyC
  have hCmap : C.map i = B₀ := by
    rw [hCT, AlgHom.map_adjoin]
  have hB₀z : B₀ ≤ z := by
    rw [← hCmap]
    rintro _ ⟨x, hx, rfl⟩
    exact apply_mem_of_dominates i hdy (hCy hx)
  obtain ⟨f, hfA, hfh, hfU, hB₀A⟩ := hG.spread hA₀i hB₀i hB₀fg hzA₀ hB₀z
  have hf0 : f ≠ 0 := hfU.2.1
  obtain ⟨hAc, hAspec⟩ := hB.away_chart hA₀ hfA hf0
  have hAsub : spec (localizationAway A₀ f) ⊆ W' := by
    rw [hAspec]; exact fun R hR => hA₀W hR.1
  have hCA : ∀ x ∈ C, i x ∈ localizationAway A₀ f := fun x hx => hB₀A (hCmap ▸ ⟨x, hx, rfl⟩)
  refine ⟨localizationAway A₀ f, i '' S₀, hAc, ?_, ?_, hAsub, ⟨?_, ?_⟩, ?_, ?_, hSne.image i⟩
  · have hfi : IsHomogeneous G' f⁻¹ := by
      obtain ⟨l, hl⟩ := hfh; exact ⟨-l, G'.inv l f hl⟩
    exact hG.adjoin hA₀i (S := {f⁻¹}) (by rintro g rfl; exact hfi)
  · rw [hAspec]; exact ⟨hzA₀, hfU⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hCA s (hgen.1 hs)
  · intro R hR
    have hRW := hAsub hR
    have hRl := isLocalSubalgebra_of_mem hB hV hW hRW
    have hAR : localizationAway A₀ f ≤ R := le_of_mem_spec hB hR
    have hCR : C ≤ R.comap i := fun x hx => hAR (hCA x hx)
    obtain ⟨y₁, ⟨hy₁C, hdy₁⟩, -⟩ := hB.centre (isLocalSubalgebra_comap i hRl) hCR
    obtain ⟨yR, hyR, hdyR⟩ := hdom R hRW
    have hy₁Y : y₁ ∈ Y := hCY hy₁C
    have heq : y₁ = yR :=
      hV.dom_eq hY hy₁Y hyR (isLocalSubalgebra_comap i hRl) hdy₁ (dominates_comap i hdyR)
    subst heq
    rw [pullbackIdeal_eq_spanIn_image hV i hY I hRl hy₁Y hdyR, hgen.2 y₁ hy₁C]
    exact spanIn_image_spanIn i (fun x hx => hdyR.1 ⟨x, hx, rfl⟩) S₀
  · rintro _ ⟨s, hs, rfl⟩; exact hhom s (hShom s hs)
  · rintro _ ⟨s, hs, rfl⟩ h0
    exact hS0 s hs (i.toRingHom.injective (by simpa using h0))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePreimageOpenInvariant
