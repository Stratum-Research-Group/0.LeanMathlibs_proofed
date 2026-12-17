import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.BlowupReducedAndDense
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.isReduced_sections_of_le {Z : Scheme.{u}} (W : Z.Opens) [IsReduced (W : Scheme.{u})]
    (B : Z.Opens) (hB : B ≤ W) : _root_.IsReduced Γ(Z, B) := by
  have e : W.ι ''ᵁ (W.ι ⁻¹ᵁ B) = B := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hB
  have hR : _root_.IsReduced Γ(Z, W.ι ''ᵁ (W.ι ⁻¹ᵁ B)) :=
    isReduced_of_injective (W.ι.app (W.ι ''ᵁ (W.ι ⁻¹ᵁ B))).hom
      (asIso (W.ι.app (W.ι ''ᵁ (W.ι ⁻¹ᵁ B)))).commRingCatIsoToRingEquiv.injective
  rw [e] at hR
  exact hR

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.blowupReducedAndDense : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.BlowupReducedAndDense.{u} := by
  intro X Z π I hbl hX
  have hbl' : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf π I := hbl
  have hiso := _root_.Desingularization.Blowup.blowupIsIsoOffCenter X Z π I hbl'
  have hW : IsReduced ((π ⁻¹ᵁ I.support.compl : Z.Opens) : Scheme.{u}) :=
    isReduced_of_isOpenImmersion (π ∣_ I.support.compl)
  have hEC := hbl.1
  have hsub : ∀ (V : Z.affineOpens) (f : Γ(Z, V.1)),
      (I.comap π).ideal V = Ideal.span {f} → Z.basicOpen f ≤ π ⁻¹ᵁ I.support.compl := by
    intro V f hV y hy
    have hyV : y ∈ V.1 := Z.basicOpen_le f hy
    show π y ∉ I.support
    intro hmem
    have h1 : y ∈ (I.comap π).support := by
      rw [IdealSheafData.support_comap]; exact hmem
    rw [IdealSheafData.mem_support_iff_of_mem hyV, hV, Scheme.mem_zeroLocus_iff] at h1
    exact h1 f (Ideal.mem_span_singleton_self f) hy
  have hred : ∀ (V : Z.affineOpens) (f : Γ(Z, V.1)), f ∈ nonZeroDivisors Γ(Z, V.1) →
      (I.comap π).ideal V = Ideal.span {f} → _root_.IsReduced Γ(Z, V.1) := by
    intro V f hf hV
    have hB : _root_.IsReduced Γ(Z, Z.basicOpen f) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.isReduced_sections_of_le _ _ (hsub V f hV)
    let := V.2.isLocalization_basicOpen f
    exact isReduced_of_injective (algebraMap Γ(Z, V.1) Γ(Z, Z.basicOpen f))
      (IsLocalization.injective _ (Submonoid.powers_le.mpr hf))
  have hZ : IsReduced Z := by
    have (x : Z) : _root_.IsReduced (Z.presheaf.stalk x) := by
      obtain ⟨V, f, hxV, hf, hV⟩ := hEC x
      have hR := hred V f hf hV
      let := Z.presheaf.algebra_section_stalk ⟨x, hxV⟩
      have := V.2.isLocalization_stalk ⟨x, hxV⟩
      exact isReduced_localizationPreserves (R := Γ(Z, V.1))
        (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl (Z.presheaf.stalk x) hR
    exact isReduced_of_isReduced_stalk Z
  refine ⟨hZ, ?_⟩
  rw [dense_iff_inter_open]
  rintro O hO ⟨z, hz⟩
  obtain ⟨V, f, hzV, hf, hV⟩ := hEC z
  obtain ⟨g, hgO, hzg⟩ := V.2.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨z, hz⟩ hzV
  have hne : Z.basicOpen (g * f) ≠ ⊥ := by
    intro h
    rw [basicOpen_eq_bot_iff, mul_right_mem_nonZeroDivisors_eq_zero_iff hf] at h
    subst h
    simp at hzg
  obtain ⟨y, hy⟩ : (Z.basicOpen (g * f) : Set Z).Nonempty := by
    by_contra h'
    exact hne ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp h')
  rw [Scheme.basicOpen_mul] at hy
  exact ⟨y, hgO hy.1, hsub V f hV hy.2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.BlowupReducedAndDense
