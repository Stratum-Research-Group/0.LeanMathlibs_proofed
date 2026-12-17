import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ImagePoint
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint.Normalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem imagePoint_mono {A B : Subalgebra Λ L} (h : A ≤ B) : imagePoint ξ ρ A ≤ imagePoint ξ ρ B := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

theorem imagePoint_le_of_le_preimageSubalgebra {A : Subalgebra Λ L} {R : Subalgebra Λ M} (h : A ≤ preimageSubalgebra ρ R) : imagePoint ξ ρ A ≤ R := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨_, h'⟩ := mem_comap.1 (h hy)
  exact h'

theorem exists_mem_ne_zero_of_one_mem_spanIn (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {S : Set L} (hSξ : S ⊆ ξ)
    (hloc : IsLocalSubalgebra ξ) (h1 : (1 : L) ∈ spanIn ξ S) : ∃ s ∈ S, ∃ h : s ∈ ξ, ρ ⟨s, h⟩ ≠ 0 := by
  by_contra hc
  push Not at hc
  have hsub : S ⊆ nonUnitsIn ξ := fun s hs => ⟨hSξ hs, (hker ⟨s, hSξ hs⟩).1 (hc s hs (hSξ hs))⟩
  have hsp : spanIn ξ S ⊆ nonUnitsIn ξ := by
    rw [← hb.nonU_add hloc]
    exact fun x hx => Submodule.span_mono hsub hx
  exact (hsp h1).2 ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩

theorem exists_homogeneous_chart_of_mem_spec_normalization (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms Λ) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms Λ) (hnf : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L))
    (hsurj : Function.Surjective ρ) {X : PointSpace Λ L} (hX : IsNormalVariety X) (hξX : ξ ∈ X) {j : ℕ}
    {G : TorusGrading Λ L j} (hXinv : G.IsCoveredByHomogeneousCharts X) {A₀ : Subalgebra Λ L} (hA₀ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₀)
    (hA₀X : spec A₀ ⊆ X) (hA₀ξ : A₀ ≤ ξ) {R : Subalgebra Λ M} (hR : R ∈ spec (normalization (imagePoint ξ ρ A₀))) :
    ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ G.IsHomogeneous A ∧ spec A ⊆ X ∧ A ≤ ξ ∧ R ∈ spec (normalization (imagePoint ξ ρ A)) := by
  have hD₀ := (isNormalAffineChart_normalization_imagePoint hb hv hnf hker hsurj hX hξX hA₀ hA₀X hA₀ξ).1
  have hRn : IsNormal R := (hb.pt ⟨_, hD₀, hR⟩).2.1
  have hRl : IsLocalSubalgebra R := (hb.spec_iff.1 hR).1
  have hRle : normalization (imagePoint ξ ρ A₀) ≤ R := RadiusTorsor.le_of_mem_spec hR
  have hQl := isLocalRing_comap hker hRl
  have hA₀Q : A₀ ≤ preimageSubalgebra ρ R := le_comap_of_imagePoint_le hA₀ξ ((RadiusTorsor.le_normalization _).trans hRle)
  obtain ⟨R₁, ⟨hR₁s, hd₁⟩, -⟩ := hb.centre hQl hA₀Q
  have hR₁X := hA₀X hR₁s
  obtain ⟨A, hA, hAi, hR₁A, hAX⟩ := hXinv R₁ hR₁X
  have hAR₁ : A ≤ R₁ := RadiusTorsor.le_of_mem_spec hR₁A
  have hR₁Q : R₁ ≤ preimageSubalgebra ρ R := hd₁.1
  have hAξ : A ≤ ξ := hAR₁.trans (hR₁Q.trans comap_le)
  obtain ⟨f, -, g, hgA, -, hgU, heq⟩ := hb.refine hA₀ hA hR₁s hR₁A
  have hCR₁ : away A g ≤ R₁ := Algebra.adjoin_le (by
    rintro x (hx | hx)
    · exact hAR₁ hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hgU.2.2)
  have hDc := (isNormalAffineChart_normalization_imagePoint hb hv hnf hker hsurj hX hξX hA hAX hAξ).1
  have hA₀C : A₀ ≤ away A g := by
    rw [← heq]
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hD₀C : normalization (imagePoint ξ ρ A₀) ≤ normalization (imagePoint ξ ρ (away A g)) :=
    RadiusTorsor.normalization_mono (imagePoint_mono hA₀C)
  have hCR : normalization (imagePoint ξ ρ (away A g)) ≤ R :=
    RadiusTorsor.normalization_le_of_le (imagePoint_le_of_le_preimageSubalgebra (hCR₁.trans hR₁Q)) hRn
  have hRC : R ∈ spec (normalization (imagePoint ξ ρ (away A g))) := hb.mid hR hD₀C hCR
  have hgξ : g ∈ ξ := hAξ hgA
  have hg0 : g ≠ 0 := hgU.2.1
  have hgUξ : IsUnitIn ξ g := ⟨hgξ, hg0, (hR₁Q.trans comap_le) hgU.2.2⟩
  have hg'D : ρ ⟨g, hgξ⟩ ∈ normalization (imagePoint ξ ρ A) := RadiusTorsor.le_normalization _ (mem_imagePoint hAξ hgA)
  have hg'0 : ρ ⟨g, hgξ⟩ ≠ 0 := fun h => (hker _).1 h hgUξ
  obtain ⟨hAw, hspec⟩ := hb.away_chart hDc hg'D hg'0
  have hCw : normalization (imagePoint ξ ρ (away A g)) ≤ away (normalization (imagePoint ξ ρ A)) (ρ ⟨g, hgξ⟩) := by
    refine RadiusTorsor.normalization_le_of_le ?_ hAw.2.2
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := (hb.mem_away hgA hg0).1 hy
    refine (hb.mem_away hg'D hg'0).2 ⟨n, ?_⟩
    have he : ρ ⟨g, hgξ⟩ ^ n * ρ y = ρ ⟨g ^ n * y, hAξ hn⟩ := by
      rw [← map_pow, ← map_mul]; rfl
    show ρ ⟨g, hgξ⟩ ^ n * ρ y ∈ _
    rw [he]
    exact RadiusTorsor.le_normalization _ (mem_imagePoint hAξ hn)
  have hwR : away (normalization (imagePoint ξ ρ A)) (ρ ⟨g, hgξ⟩) ≤ R := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact RadiusTorsor.normalization_le_of_le (imagePoint_le_of_le_preimageSubalgebra (hAR₁.trans hR₁Q)) hRn hx
    · rw [Set.mem_singleton_iff.1 hx]
      obtain ⟨hi, hρi⟩ := exists_inv_mem_and_map_inv_of_ne_zero hker hg'0
      obtain ⟨_, h'⟩ := mem_comap.1 (hR₁Q hgU.2.2)
      rw [← hρi]
      exact h'
  have hRw : R ∈ spec (away (normalization (imagePoint ξ ρ A)) (ρ ⟨g, hgξ⟩)) := hb.mid hRC hCw hwR
  rw [hspec] at hRw
  exact ⟨A, hA, hAi, hAX, hAξ, hRw.1⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint.Normalization
