import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.ChartMapUniqueness
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.FiniteLifts
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GenericPointsAndLifts
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GoodOpensOfSubalgebras
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.ChartMapExistence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_chartMap (hX : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (𝔞 : Ideal Γ(W.variety.X, ⊤))
    (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞) (C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (hC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞 C) :
    ∃ φ : Spec (CommRingCat.of C) ⟶ (R.tower W).Y j,
      φ ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C)) := by
  obtain ⟨N, ν, hνfin, -, ⟨U, hUd, hUiso, -⟩, hnbl⟩ := hN
  obtain ⟨B, b, ν', hbl, hfac, hν'fin, -, -⟩ := hnbl
  obtain ⟨G, hiso, hdense, -, hgen⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_good_open R W hX
  obtain ⟨hic, t, htC, ht0, hspan⟩ := hC
  let A := Γ(W.variety.X, ⊤)
  let K := FractionRing A
  have hI := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.map_eq_span_singleton_of_span_eq 𝔞 C t htC hspan
  let g : Spec (CommRingCat.of C) ⟶ W.variety.X :=
    Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ inv W.variety.X.toSpecΓ
  have hg : g ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
    simp [g]
  have ht0' : (⟨t, htC⟩ : C) ≠ 0 := fun h => ht0 (congrArg Subtype.val h)
  have hE := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.isLocallyPrincipal_comap_of_map_eq_span C g 𝔞 ⟨t, htC⟩ (mem_nonZeroDivisors_of_ne_zero ht0')
    (by rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.gammaSpecIso_comp_app_top_eq C _ g hg]; exact hI)
  obtain ⟨h, hh, -⟩ := hbl.2 _ g hE
  let ι := Spec.map (CommRingCat.ofHom (algebraMap C K))
  let gK := ι ≫ g
  have hgK : gK ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap A K)) := by
    rw [Category.assoc, hg, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hIK : Ideal.map (algebraMap A K) 𝔞 = Ideal.span {t} := by
    rw [IsScalarTower.algebraMap_eq A C K, ← Ideal.map_map, hI, Ideal.map_span, Set.image_singleton]
    rfl
  have hEK := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.isLocallyPrincipal_comap_of_map_eq_span K gK 𝔞 t (mem_nonZeroDivisors_of_ne_zero ht0)
    (by rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.gammaSpecIso_comp_app_top_eq K _ gK hgK]; exact hIK)
  obtain ⟨a, ha, harange⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_lift_of_isIso_restrict ((R.tower W).p j) G gK (hgen gK hgK)
  have hgenY : ∀ (pt : Spec (CommRingCat.of K)) (z : (R.tower W).Y j), a pt ⤳ z := by
    intro pt
    apply _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.specializes_of_dense hdense
    intro z hz
    have hz' : z ∈ Set.range ⇑((R.tower W).p j ⁻¹ᵁ G).ι := by rw [Scheme.Opens.range_ι]; exact hz
    obtain ⟨z', rfl⟩ := hz'
    have ha' : a pt ∈ Set.range ⇑((R.tower W).p j ⁻¹ᵁ G).ι := by
      rw [Scheme.Opens.range_ι]; exact harange ⟨pt, rfl⟩
    obtain ⟨a', ha'⟩ := ha'
    rw [← ha']
    apply Specializes.map _ ((R.tower W).p j ⁻¹ᵁ G).ι.continuous
    apply (((R.tower W).p j ∣_ G).isOpenEmbedding.isInducing.specializes_iff).mp
    apply (G.ι.isOpenEmbedding.isInducing.specializes_iff).mp
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply, ha', ← Scheme.Hom.comp_apply, ha]
    exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.generic_point_specializes gK hgK pt _
  have haU : Set.range ⇑a ⊆ U := by
    rintro _ ⟨pt, rfl⟩
    have : Nonempty ((R.tower W).Y j) := ⟨a pt⟩
    obtain ⟨u, hu⟩ := hUd.nonempty
    exact (hgenY pt u).mem_open U.isOpen hu
  obtain ⟨σ₀, hσ₀, -⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_lift_of_isIso_restrict ν U a haU
  have hσ : σ₀ ≫ ν' = ι ≫ h := by
    obtain ⟨h', -, huniq⟩ := hbl.2 _ gK hEK
    rw [huniq (σ₀ ≫ ν') (by show (σ₀ ≫ ν') ≫ b = gK; rw [Category.assoc, hfac, ← Category.assoc, hσ₀, ha]),
      huniq (ι ≫ h) (by show (ι ≫ h) ≫ b = gK; rw [Category.assoc, hh])]
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.isFractionRing_subalgebra A C
  have : IsIntegrallyClosed C := hic
  obtain ⟨s, hs⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_lift_of_finite_of_integrallyClosed ν' C K h σ₀ hσ
  refine ⟨s ≫ ν, ?_⟩
  rw [Category.assoc, ← Category.assoc ν, ← hfac, Category.assoc, ← Category.assoc s, hs,
    ← Category.assoc h, hh, hg]

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.ChartMapExistence
