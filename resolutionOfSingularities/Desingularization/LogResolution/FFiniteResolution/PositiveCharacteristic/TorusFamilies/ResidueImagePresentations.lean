import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

lemma dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) : Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

lemma isPoint_of_mem (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, _⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

lemma isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsLocalSubalgebra R := (hB.pt (isPoint_of_mem hV hW hR)).1

lemma isNormal_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsNormal R := (hB.pt (isPoint_of_mem hV hW hR)).2.1

lemma le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := (hB.spec_iff.1 h).2.1

lemma isConstantCoeffSection_expansion (p : LocalPresentation k K) : IsConstantCoeffSection p.τ := p.id0

lemma mem_residueImage {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {R : Subalgebra k K} {x : K'} :
    x ∈ residueImage ρ R ↔ ∃ f : ξ, (f : K) ∈ R ∧ ρ f = x := by
  simp [residueImage, Subalgebra.mem_map, Subalgebra.mem_comap]

lemma residueImage_le_normalization {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (R : Subalgebra k K) :
    residueImage ρ R ≤ GlobalPresentations.normalization (residueImage ρ R) := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral (residueImage ρ R) x
  exact isIntegral_algebraMap (R := residueImage ρ R) (A := K') (x := ⟨x, hx⟩)

lemma residueImage_eq_map {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {O : Subalgebra k K} (h : O ≤ ξ) :
    residueImage ρ O = (⊤ : Subalgebra k O).map (ρ.comp (Subalgebra.inclusion h)) := by
  ext x
  rw [mem_residueImage, Subalgebra.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, trivial, by simp⟩
  · rintro ⟨a, -, rfl⟩
    exact ⟨Subalgebra.inclusion h a, a.2, rfl⟩

lemma residueImage_fg {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {O : Subalgebra k K} (h : O ≤ ξ) (hO : O.FG) :
    (residueImage ρ O).FG := by
  rw [residueImage_eq_map ρ h]
  exact Subalgebra.FG.map _ ((Subalgebra.fg_top O).2 hO)

lemma isFractionSubalgebra_residueImage (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {O : Subalgebra k K}
    (hξ : ξ ∈ spec O) : IsFractionSubalgebra (residueImage ρ O) := by
  intro x
  obtain ⟨f, rfl⟩ := hρ.1 x
  obtain ⟨hOξ, hloc⟩ := (hB.spec_iff.1 hξ).2
  obtain ⟨a, ha, b, hb, hbu, hfab⟩ := hloc f f.2
  have hbne : ρ ⟨b, hOξ hb⟩ ≠ 0 := fun h => (hρ.2 _).1 h hbu
  refine ⟨ρ ⟨a, hOξ ha⟩, mem_residueImage.2 ⟨_, ha, rfl⟩, ρ ⟨b, hOξ hb⟩, mem_residueImage.2 ⟨_, hb, rfl⟩, hbne, ?_⟩
  rw [eq_div_iff hbne, ← map_mul]
  congr 1
  apply Subtype.ext
  simp [hfab, div_mul_cancel₀ _ hbu.2.1]

lemma adjoin_range_comp_inclusion_eq_top (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {O : Subalgebra k K}
    (h : O ≤ ξ) (hξ : ξ ∈ spec O) :
    IntermediateField.adjoin k (Set.range (ρ.comp (Subalgebra.inclusion h)) ∪
      Set.range (Empty.elim : Empty → K')) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, _, rfl⟩ := isFractionSubalgebra_residueImage hB hρ hξ x
  have h1 : ∀ y ∈ residueImage ρ O, y ∈ IntermediateField.adjoin k (Set.range (ρ.comp (Subalgebra.inclusion h)) ∪
      Set.range (Empty.elim : Empty → K')) := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := mem_residueImage.1 hy
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨f, hf⟩, rfl⟩)
  exact div_mem (h1 a ha) (h1 b hb)

lemma preserves_expansion_and_radius_mem_of_chartAlgebra_le (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {ξ : Subalgebra k K}
    (hξ : ξ ∈ X) (m : PresentationFamily X) (i : m.ι) (hi : m.A i ≤ ξ) :
    Preserves (m.p i).τ ξ ∧ (m.p i).T ∈ ξ ∧ ξ ∈ spec (m.A i) := by
  have hsp : ξ ∈ spec (m.A i) := hV.chart_mem hX (m.chart i).2.1 hξ hi
  have hk := hK.kalg (m.chart i).2.2.1
  exact ⟨hK.kloc (m.p i).τ (isConstantCoeffSection_expansion _) hk.1 (hB.spec_iff.1 hsp).2, hi hk.2, hsp⟩

lemma closureIdeal_self (ξ : Subalgebra k K) : closureIdeal ξ ξ = nonUnitsIn ξ := by
  ext f
  simp only [closureIdeal, nonUnitsIn, Set.mem_setOf_eq]
  exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩

lemma presentation_mem_presentationsAt_of_mem_spec {X : BirationalSpace k K} (m : PresentationFamily X) (i : m.ι) {R : Subalgebra k K} (h : R ∈ spec (m.A i)) :
    m.p i ∈ m.presentationsAt R := ⟨i, rfl, R, h, dominates_refl R⟩

lemma exists_eq_presentation_of_mem_presentationsAt (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (m : PresentationFamily X) {R : Subalgebra k K}
    (hR : R ∈ X) {p : LocalPresentation k K} (hp : p ∈ m.presentationsAt R) : ∃ i, p = m.p i ∧ R ∈ spec (m.A i) := by
  obtain ⟨i, rfl, R₀, hR₀, hd⟩ := hp
  exact ⟨i, rfl, hV.chart_mem hX (m.chart i).2.1 hR ((le_of_mem_spec hB hR₀).trans hd.1)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
