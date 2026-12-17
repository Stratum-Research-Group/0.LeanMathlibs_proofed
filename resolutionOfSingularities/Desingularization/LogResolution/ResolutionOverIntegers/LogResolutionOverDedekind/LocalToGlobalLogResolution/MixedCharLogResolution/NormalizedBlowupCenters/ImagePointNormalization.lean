import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousChartOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalVarietyAxiomInstances
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ImagePoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
universe u

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem pullbackAlong_eq_spanIn_image (hb : SpecAxioms Λ) (hv : NormalVarietyAxioms Λ) (hI : IdealSheafAxioms Λ) {X : PointSpace Λ L} (hX : IsNormalVariety X) {JJ : IdealSheaf Λ L}
    (hJ : IsCoherentIdeal X JJ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {A : Subalgebra Λ L} (hAX : spec A ⊆ X)
    (hAξ : A ≤ ξ) {S : Set L} (hS : IsGeneratedOn A JJ S) {R : Subalgebra Λ M} (hRl : IsLocalSubalgebra R)
    (hAR : imagePoint ξ ρ A ≤ R) :
    pullbackAlong X ξ ρ JJ R = spanIn R {z | ∃ y : ξ, (y : L) ∈ S ∧ z = ρ y} := by
  have hQl := isLocalRing_comap hker hRl
  have hAQ := le_comap_of_imagePoint_le hAξ hAR
  obtain ⟨R₁, ⟨hR₁A, hd₁⟩, -⟩ := hb.centre hQl hAQ
  have hR₁X := hAX hR₁A
  have hR₁Q : R₁ ≤ preimageSubalgebra ρ R := hd₁.1
  have hSξ : S ⊆ ξ := fun s hs => hAξ (hS.1 hs)
  apply Set.Subset.antisymm
  · intro z hz
    refine (Submodule.span_le.2 ?_) hz
    rintro _ ⟨x, RY, hRY, hRYξ, hxJ, hρ, rfl⟩
    have hRYQ : RY ≤ preimageSubalgebra ρ R := fun y hy => mem_comap.2 ⟨hRYξ hy, hρ ⟨y, hRYξ hy⟩ hy⟩
    obtain ⟨AY, -, hRYs, hAYX⟩ := hv.pt hX hRY
    obtain ⟨R₂, ⟨hR₂s, hd₂⟩, -⟩ := hb.centre hQl ((RadiusTorsor.le_of_mem_spec hRYs).trans hRYQ)
    have h12 : R₁ = R₂ := hv.dom_eq hX hR₁X (hAYX hR₂s) hQl hd₁ hd₂
    have hRY1 : RY ≤ R₁ := h12 ▸ le_center_of_dominates hRYs hR₂s hRYQ hd₂
    have hx1 : (x : L) ∈ JJ R₁ := by
      rw [hI.gen hX hJ hRY hR₁X hRY1]; exact Submodule.subset_span hxJ
    rw [hS.2 R₁ hR₁A] at hx1
    obtain ⟨_, hm⟩ := map_mem_spanIn_image_of_mem_spanIn hR₁Q hSξ hx1
    exact hm
  · intro z hz
    refine (Submodule.span_le.2 ?_) hz
    rintro _ ⟨y, hy, rfl⟩
    refine Submodule.subset_span ⟨y, R₁, hR₁X, hR₁Q.trans comap_le, ?_, fun w hw => ?_, rfl⟩
    · rw [hS.2 R₁ hR₁A]; exact Submodule.subset_span hy
    · obtain ⟨_, h⟩ := mem_comap.1 (hR₁Q hw); exact h

theorem isFractionField_imagePoint (hb : SpecAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) (hsurj : Function.Surjective ρ)
    {A : Subalgebra Λ L} (hAξ : A ≤ ξ) (hξA : ξ ∈ spec A) : IsFractionField (imagePoint ξ ρ A) := by
  intro z
  obtain ⟨x, rfl⟩ := hsurj z
  obtain ⟨-, hloc⟩ := hb.spec_iff.1 hξA
  obtain ⟨a, ha, b, hb', hU, hx⟩ := hloc.2 x x.2
  have hρb : ρ ⟨b, hAξ hb'⟩ ≠ 0 := fun h0 => ((hker _).1 h0) hU
  refine ⟨ρ ⟨a, hAξ ha⟩, apply_mem_imagePoint hAξ ha, ρ ⟨b, hAξ hb'⟩, apply_mem_imagePoint hAξ hb', hρb, ?_⟩
  rw [eq_div_iff hρb, ← map_mul]
  congr 1
  ext
  show (x : L) * b = a
  rw [hx, div_mul_cancel₀ _ hU.2.1]

theorem isNormalAffineChart_normalization_imagePoint (hb : SpecAxioms Λ) (hv : NormalVarietyAxioms Λ) (hnf : NormalizationIsFiniteChart Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L))
    (hsurj : Function.Surjective ρ) {X : PointSpace Λ L} (hX : IsNormalVariety X) (hξX : ξ ∈ X) {A : Subalgebra Λ L}
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAX : spec A ⊆ X) (hAξ : A ≤ ξ) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (normalization (imagePoint ξ ρ A)) ∧ IsFractionField (imagePoint ξ ρ A) ∧ (imagePoint ξ ρ A).FG :=
  have hξA : ξ ∈ spec A := hv.chart_mem hX hAX hξX hAξ
  ⟨(hnf (imagePoint_fg hAξ hA.1) (isFractionField_imagePoint hb hker hsurj hAξ hξA)).1, isFractionField_imagePoint hb hker hsurj hAξ hξA, imagePoint_fg hAξ hA.1⟩

theorem isHomogeneous_imagePoint (hgr : TorusGradingAxioms Λ) {j : ℕ} {G : TorusGrading Λ L j} {G' : TorusGrading Λ M j}
    (heq : ∀ l (x : ξ), (x : L) ∈ G.pc l → ρ x ∈ G'.pc l) {A : Subalgebra Λ L} (hAξ : A ≤ ξ) (hAi : G.IsHomogeneous A) :
    G'.IsHomogeneous (imagePoint ξ ρ A) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, c, hc, hsum⟩ := hgr.decomp hAi (show (x : L) ∈ A from hx)
  have hx' : x = ∑ l ∈ s, (⟨c l, hAξ (hc l).2⟩ : ξ) := by
    ext; rw [hsum]; simp
  show ρ x ∈ _
  rw [hx', map_sum]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  apply Submodule.mem_iSup_of_mem l
  exact Submodule.mem_inf.2 ⟨heq l _ (hc l).1, apply_mem_imagePoint hAξ (hc l).2⟩

theorem exists_mem_apply_ne_zero_of_one_mem_spanIn (hb : SpecAxioms Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {S : Set L} (hSξ : S ⊆ ξ)
    (hloc : IsLocalSubalgebra ξ) (h1 : (1 : L) ∈ spanIn ξ S) : ∃ s ∈ S, ∃ h : s ∈ ξ, ρ ⟨s, h⟩ ≠ 0 := by
  by_contra hc
  push Not at hc
  have hsub : S ⊆ nonUnitsIn ξ := fun s hs => ⟨hSξ hs, (hker ⟨s, hSξ hs⟩).1 (hc s hs (hSξ hs))⟩
  have hsp : spanIn ξ S ⊆ nonUnitsIn ξ := by
    rw [← hb.nonU_add hloc]; exact fun x hx => Submodule.span_mono hsub hx
  exact (hsp h1).2 ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩

theorem exists_homogeneous_chart_mem_spec_normalization (hb : SpecAxioms Λ) (hv : NormalVarietyAxioms Λ) (hnf : NormalizationIsFiniteChart Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L))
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
    rw [← heq]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hD₀C : normalization (imagePoint ξ ρ A₀) ≤ normalization (imagePoint ξ ρ (away A g)) :=
    RadiusTorsor.normalization_mono (imagePoint_mono hA₀C)
  have hCR : normalization (imagePoint ξ ρ (away A g)) ≤ R :=
    RadiusTorsor.normalization_le_of_le (imagePoint_le_of_le_comap (hCR₁.trans hR₁Q)) hRn
  have hRC : R ∈ spec (normalization (imagePoint ξ ρ (away A g))) := hb.mid hR hD₀C hCR
  have hgξ : g ∈ ξ := hAξ hgA
  have hg0 : g ≠ 0 := hgU.2.1
  have hgUξ : IsUnitIn ξ g := ⟨hgξ, hg0, (hR₁Q.trans comap_le) hgU.2.2⟩
  have hg'D : ρ ⟨g, hgξ⟩ ∈ normalization (imagePoint ξ ρ A) := RadiusTorsor.le_normalization _ (apply_mem_imagePoint hAξ hgA)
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
    exact RadiusTorsor.le_normalization _ (apply_mem_imagePoint hAξ hn)
  have hwR : away (normalization (imagePoint ξ ρ A)) (ρ ⟨g, hgξ⟩) ≤ R := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact RadiusTorsor.normalization_le_of_le (imagePoint_le_of_le_comap (hAR₁.trans hR₁Q)) hRn hx
    · rw [Set.mem_singleton_iff.1 hx]
      obtain ⟨hi, hρi⟩ := exists_inv_mem_and_map_inv_of_ne_zero hker hg'0
      obtain ⟨_, h'⟩ := mem_comap.1 (hR₁Q hgU.2.2)
      rw [← hρi]; exact h'
  have hRw : R ∈ spec (away (normalization (imagePoint ξ ρ A)) (ρ ⟨g, hgξ⟩)) := hb.mid hRC hCw hwR
  rw [hspec] at hRw
  exact ⟨A, hA, hAi, hAX, hAξ, hRw.1⟩

theorem isCoherentIdeal_pullbackAlong (hb : SpecAxioms Λ) (hv : NormalVarietyAxioms Λ) (hI : IdealSheafAxioms Λ) (hgr : TorusGradingAxioms Λ) (hnf : NormalizationIsFiniteChart Λ) (hni : NormalizationIsHomogeneous Λ)
    (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) (hsurj : Function.Surjective ρ) {X : PointSpace Λ L}
    (hX : IsNormalVariety X) (hξX : ξ ∈ X) {j : ℕ} {G : TorusGrading Λ L j} {G' : TorusGrading Λ M j} (hXinv : G.IsCoveredByHomogeneousCharts X)
    (heqv : ∀ l (x : ξ), (x : L) ∈ G.pc l → ρ x ∈ G'.pc l) {JJ : IdealSheaf Λ L} (hJ : IsCoherentIdeal X JJ)
    (hJinv : G.IsHomogeneousIdeal X JJ) (h1 : (1 : L) ∈ radicalIn ξ (JJ ξ)) :
    IsCoherentIdeal (normalizedClosure X ξ ρ) (pullbackAlong X ξ ρ JJ) ∧ G'.IsHomogeneousIdeal (normalizedClosure X ξ ρ) (pullbackAlong X ξ ρ JJ) := by
  have loc : ∀ R ∈ normalizedClosure X ξ ρ, ∃ B S', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart B ∧ G'.IsHomogeneous B ∧ R ∈ spec B ∧
      IsGeneratedOn B (pullbackAlong X ξ ρ JJ) S' ∧ (∀ f ∈ S', IsHomogeneous G' f) ∧ ∃ f ∈ S', f ≠ 0 := by
    rintro R ⟨A₀, hA₀, hA₀X, hA₀ξ, hR⟩
    obtain ⟨A, hA, hAi, hAX, hAξ, hRA⟩ := exists_homogeneous_chart_mem_spec_normalization hb hv hnf hker hsurj hX hξX hXinv hA₀ hA₀X hA₀ξ hR
    obtain ⟨S, -, hSg, hSh, -, -⟩ := hI.inv_fin hJ hJinv hA hAi hAX
    obtain ⟨hB, hfr, hfg⟩ := isNormalAffineChart_normalization_imagePoint hb hv hnf hker hsurj hX hξX hA hAX hAξ
    have hBi : G'.IsHomogeneous (normalization (imagePoint ξ ρ A)) := hni (isHomogeneous_imagePoint hgr heqv hAξ hAi) hfg hfr
    have hSξ : S ⊆ ξ := fun s hs => hAξ (hSg.1 hs)
    refine ⟨_, {z | ∃ y : ξ, (y : L) ∈ S ∧ z = ρ y}, hB, hBi, hRA, ⟨?_, fun R'' h => ?_⟩, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact RadiusTorsor.le_normalization _ ⟨y, hSg.1 hy, rfl⟩
    · exact pullbackAlong_eq_spanIn_image hb hv hI hX hJ hker hAX hAξ hSg (hb.spec_iff.1 h).1
        ((RadiusTorsor.le_normalization _).trans (RadiusTorsor.le_of_mem_spec h))
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨l, hl⟩ := hSh _ hy
      exact ⟨l, heqv l y hl⟩
    · have hξA : ξ ∈ spec A := hv.chart_mem hX hAX hξX hAξ
      obtain ⟨-, n, hn⟩ := h1
      rw [one_pow, hSg.2 ξ hξA] at hn
      unfold spanIn at hn
      rw [Submodule.span_eq] at hn
      obtain ⟨s, hs, h, hne⟩ := exists_mem_apply_ne_zero_of_one_mem_spanIn hb hker hSξ (hb.spec_iff.1 hξA).1 hn
      exact ⟨_, ⟨⟨s, h⟩, hs, rfl⟩, hne⟩
  refine ⟨hI.loc (fun R hR => ?_), hI.inv_loc (fun R hR => ?_)⟩
  · obtain ⟨B, S', hB, -, hRB, hg, -, hne⟩ := loc R hR; exact ⟨B, S', hB, hRB, hg, hne⟩
  · obtain ⟨B, S', hB, hBi, hRB, hg, hh, -⟩ := loc R hR; exact ⟨B, S', hB, hBi, hRB, hg, hh⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ImagePoint
