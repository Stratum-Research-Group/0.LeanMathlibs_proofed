import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupNoetherianConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.Domination
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.PullbackDomination

theorem isNormalVariety_of_tiltFrame (yy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltFrame Vp Λ kb red F V Tv r₀ om) : IsNormalVariety V := by
  have := yy.FV.var; rw [yy.FV_X] at this; exact this

theorem exists_mem_space_dominates (yy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltFrame Vp Λ kb red F V Tv r₀ om) {R₀ : Subalgebra Λ KV} (hR₀ : R₀ ∈ V) :
    ∃ S₀ ∈ F.X, Dominates R₀ S₀ := by
  have hidl : IsCoherentIdeal V (pullback F.X F.π) := by
    have := yy.FV.idl; rw [yy.FV_X, yy.FV_π] at this; exact this
  obtain ⟨s, -, -, hs, hXs⟩ := (isNormalVariety_of_tiltFrame yy).1
  have hR₀' := hR₀
  rw [hXs] at hR₀'
  simp only [Set.mem_iUnion] at hR₀'
  obtain ⟨A, hA, hRA⟩ := hR₀'
  have hsub : spec A ⊆ V := by
    rw [hXs]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := hidl A (hs A hA) hsub
  have hf : f ∈ pullback F.X F.π R₀ := by rw [hS R₀ hRA]; exact Submodule.subset_span hfS
  by_contra hno
  apply hf0
  have hbot : Submodule.span R₀ {g | ∃ S₀ ∈ F.X, Dominates R₀ S₀ ∧ g ∈ F.π S₀} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro g ⟨S₀, hS₀, hd, -⟩
    exact absurd ⟨S₀, hS₀, hd⟩ hno
  have h2 : f ∈ Submodule.span R₀ {g | ∃ S₀ ∈ F.X, Dominates R₀ S₀ ∧ g ∈ F.π S₀} := hf
  rw [hbot] at h2
  exact (Submodule.mem_bot _).1 h2

theorem pullbackExtendsToLiftedBlowup (yy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltFrame Vp Λ kb red F V Tv r₀ om) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.PullbackExtendsToLiftedBlowup yy := by
  intro I J _ hJ R hR R' hR' hcom
  obtain ⟨-, -, -, hc1, -, -, -, -, hcπ, -⟩ := yy.tiltData.clauses
  have hvar : IsNormalVariety V := isNormalVariety_of_tiltFrame yy
  have hc1' : ∀ S ∈ yy.tiltData.T.F.X, ∃ R₀ ∈ V, (∀ x ∈ R₀, yy.tiltData.ι x ∈ S) ∧
      ∀ x ∈ nonUnitsIn R₀, yy.tiltData.ι x ∈ nonUnitsIn S := by
    intro S hS; obtain ⟨R₀, h, h'⟩ := hc1 S hS; rw [yy.FV_X] at h; exact ⟨R₀, h, h'⟩
  have hcπ' : ∀ S ∈ yy.tiltData.T.F.X, ∀ R₀ ∈ V, (∀ x ∈ R₀, yy.tiltData.ι x ∈ S) →
      (∀ x ∈ nonUnitsIn R₀, yy.tiltData.ι x ∈ nonUnitsIn S) →
      pullback yy.tiltData.T.F.X yy.tiltData.T.F.π S = spanIn S (yy.tiltData.ι '' pullback V (pullback F.X F.π) R₀) := by
    intro S hS R₀ hR₀ h1 h2
    have := hcπ S hS R₀ (by rw [yy.FV_X]; exact hR₀) h1 h2
    rwa [yy.FV_X, yy.FV_π] at this
  haveI : IsLocalRing R := isLocalRing_of_mem_normalizedBlowup hR
  have hRR : ∀ x ∈ R, yy.tiltData.ι x ∈ R' := fun x hx => by rw [← hcom] at hx; exact hx
  obtain ⟨S₁, hS₁, -, -, -, -, -, -, hdS₁⟩ := hR'
  obtain ⟨R₀', hR₀'V, h1, h2⟩ := hc1' S₁ hS₁
  have hdR : Dominates R R₀' := dominates_of_comap_eq yy.tiltData.ι hcom hdS₁ h1 h2
  refine ⟨?_, ?_, pullback_subset_of_isCoherentIdeal F.var F.idl R, pullback_subset_of_isCoherentIdeal hvar hJ.1 R⟩
  · unfold pullback spanIn
    rw [span_image_span yy.tiltData.ι R R' hRR]
    congr 1
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro f ⟨S, hS, hd, hf⟩
      obtain ⟨R₀, hR₀, g1, g2⟩ := hc1' S hS
      have hfS : f ∈ pullback yy.tiltData.T.F.X yy.tiltData.T.F.π S := Submodule.subset_span ⟨S, hS, dominates_refl S, hf⟩
      rw [hcπ' S hS R₀ hR₀ g1 g2] at hfS
      have hdR0 : Dominates R R₀ := dominates_of_comap_eq yy.tiltData.ι hcom hd g1 g2
      refine span_subset_span_of_le hd.1 ?_ hfS
      rintro _ ⟨g, hg, rfl⟩
      have hg2 : g ∈ pullback F.X F.π R := pullback_subset_pullback_of_dominates hdR0 (pullback_pullback_subset _ _ _ _ hg)
      rw [← span_image_span yy.tiltData.ι R R' hRR]
      exact Submodule.subset_span ⟨g, hg2, rfl⟩
    · rintro _ ⟨g, ⟨S₀, hS₀, hdS₀, hg⟩, rfl⟩
      obtain ⟨S₀', hS₀', hd'⟩ := exists_mem_space_dominates yy hR₀'V
      have he : S₀ = S₀' := eq_of_dominates_of_isLocalRing F.var hS₀ hS₀' hdS₀ (dominates_trans hdR hd')
      rw [← he] at hd'
      have hg1 : g ∈ pullback V (pullback F.X F.π) R₀' :=
        subset_pullback_pullback_of_mem hR₀'V (Submodule.subset_span ⟨S₀, hS₀, hd', hg⟩)
      have hιg : yy.tiltData.ι g ∈ pullback yy.tiltData.T.F.X yy.tiltData.T.F.π S₁ := by
        rw [hcπ' S₁ hS₁ R₀' hR₀'V h1 h2]; exact Submodule.subset_span ⟨g, hg1, rfl⟩
      refine span_subset_span_of_le hdS₁.1 ?_ hιg
      rintro f ⟨S, hS, hd, hf⟩
      exact Submodule.subset_span ⟨S, hS, dominates_trans hdS₁ hd, hf⟩
  · unfold pullback Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.liftIdeal spanIn
    rw [span_image_span yy.tiltData.ι R R' hRR]
    congr 1
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro f ⟨S, hS, hd, hf⟩
      have hdc : Dominates R (S.comap yy.tiltData.ι) :=
        dominates_of_comap_eq yy.tiltData.ι hcom hd (map_mem_and_map_mem_nonUnitsIn_comap yy.tiltData.ι S).1 (map_mem_and_map_mem_nonUnitsIn_comap yy.tiltData.ι S).2
      refine span_subset_span_of_le hd.1 ?_ hf
      rintro _ ⟨g, hg, rfl⟩
      have hg2 : g ∈ pullback V J R := pullback_subset_pullback_of_dominates hdc hg
      rw [← span_image_span yy.tiltData.ι R R' hRR]
      exact Submodule.subset_span ⟨g, hg2, rfl⟩
    · rintro _ ⟨g, ⟨R₃, hR₃, hd3, hg⟩, rfl⟩
      have he : R₃ = R₀' := eq_of_dominates_of_isLocalRing hvar hR₃ hR₀'V hd3 hdR
      have hdc : Dominates (S₁.comap yy.tiltData.ι) R₃ := he ▸ dominates_comap_of_map yy.tiltData.ι h1 h2
      exact Submodule.subset_span ⟨S₁, hS₁, hdS₁,
        Submodule.subset_span ⟨g, Submodule.subset_span ⟨R₃, hR₃, hdc, hg⟩, rfl⟩⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
