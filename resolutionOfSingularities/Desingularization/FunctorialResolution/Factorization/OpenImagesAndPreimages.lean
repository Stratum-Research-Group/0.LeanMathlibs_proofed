import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.FunctorialResolution.Composition.EffectiveCartierUnderComposition
import Desingularization.FunctorialResolution.Composition.DensityUnderComposition
import Desingularization.FunctorialResolution.BlowupLifting.EffectiveCartierPowers
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.Factorization

variable {A B : Scheme.{u}} (f : A ⟶ B) (U : B.Opens) [IsIso (f ∣_ U)]

theorem isOpenImmersion_preimage_ι_comp : IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f) := by
  rw [← morphismRestrict_ι]
  infer_instance

theorem isOpen_image_of_subset {O : Set A} (hO : IsOpen O) (hOU : O ⊆ (f ⁻¹ᵁ U : Set A)) : IsOpen (f '' O) := by
  have hoi := isOpenImmersion_preimage_ι_comp f U
  have e : ⇑((f ⁻¹ᵁ U).ι ≫ f) = ⇑f ∘ ⇑(f ⁻¹ᵁ U).ι := rfl
  have key : f '' O = ((f ⁻¹ᵁ U).ι ≫ f) '' ((f ⁻¹ᵁ U).ι ⁻¹' O) := by
    rw [e, Set.image_comp, Set.image_preimage_eq_of_subset]
    rwa [Scheme.Opens.range_ι]
  rw [key]
  exact ((f ⁻¹ᵁ U).ι ≫ f).isOpenEmbedding.isOpenMap _ (hO.preimage (f ⁻¹ᵁ U).ι.continuous)

theorem inj {a b : A} (ha : a ∈ f ⁻¹ᵁ U) (hb : b ∈ f ⁻¹ᵁ U) (h : f a = f b) : a = b := by
  have hoi := isOpenImmersion_preimage_ι_comp f U
  obtain ⟨a', rfl⟩ : a ∈ Set.range (f ⁻¹ᵁ U).ι := by rwa [Scheme.Opens.range_ι]
  obtain ⟨b', rfl⟩ : b ∈ Set.range (f ⁻¹ᵁ U).ι := by rwa [Scheme.Opens.range_ι]
  congr 1
  apply ((f ⁻¹ᵁ U).ι ≫ f).isOpenEmbedding.injective
  simpa [Scheme.Hom.comp_apply] using h

theorem exists_preimage_mem {x : B} (hx : x ∈ U) : ∃ a ∈ f ⁻¹ᵁ U, f a = x := by
  obtain ⟨p, hp⟩ := (f ∣_ U).surjective ⟨x, hx⟩
  have hmem : (f ⁻¹ᵁ U).ι p ∈ ((f ⁻¹ᵁ U : A.Opens) : Set A) := by
    rw [← Scheme.Opens.range_ι]
    exact ⟨p, rfl⟩
  refine ⟨(f ⁻¹ᵁ U).ι p, hmem, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply, hp]
  rfl

theorem preimage_nonempty_of_subset {V : Set B} (hVU : V ⊆ U) (hne : V.Nonempty) : (f ⁻¹' V).Nonempty := by
  obtain ⟨x, hxV⟩ := hne
  obtain ⟨a, -, ha⟩ := exists_preimage_mem f U (hVU hxV)
  exact ⟨a, by simpa [Set.mem_preimage, ha] using hxV⟩

omit [IsIso (f ∣_ U)] in
theorem isOpen_image_comp_of_subset {T : Scheme.{u}} (ν : T ⟶ A) (V : A.Opens) [IsIso (ν ∣_ V)] [IsIso (f ∣_ U)]
    {O : Set T} (hO : IsOpen O) (h1 : O ⊆ (ν ⁻¹ᵁ V : Set T)) (h2 : O ⊆ ((ν ≫ f) ⁻¹ᵁ U : Set T)) :
    IsOpen ((ν ≫ f) '' O) := by
  have h3 : IsOpen (ν '' O) := isOpen_image_of_subset ν V hO h1
  have h4 : ν '' O ⊆ (f ⁻¹ᵁ U : Set A) := by
    rintro _ ⟨t, ht, rfl⟩
    simpa [Scheme.Hom.comp_apply] using h2 ht
  have e : ⇑(ν ≫ f) = ⇑f ∘ ⇑ν := rfl
  rw [e, Set.image_comp]
  exact isOpen_image_of_subset f U h3 h4

theorem dense_preimage_of_open_image {T X : Scheme.{u}} (p : T ⟶ X) {T₀ : Set T} {O G : Set X} (hT₀ : Dense T₀)
    (hT₀o : IsOpen T₀) (hopen : ∀ V : Set T, IsOpen V → V ⊆ T₀ → IsOpen (p '' V)) (hT₀O : ∀ t ∈ T₀, p t ∈ O)
    (hG : ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ O → (V ∩ G).Nonempty) : Dense (p ⁻¹' G) := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  obtain ⟨t, htW, htT⟩ := hT₀.inter_open_nonempty W hW hWne
  have hVo : IsOpen (p '' (W ∩ T₀)) := hopen _ (hW.inter hT₀o) Set.inter_subset_right
  have hVsub : p '' (W ∩ T₀) ⊆ O := by
    rintro _ ⟨s, hs, rfl⟩
    exact hT₀O s hs.2
  obtain ⟨_, ⟨s, hs, rfl⟩, hsG⟩ := hG _ hVo ⟨p t, t, ⟨htW, htT⟩, rfl⟩ hVsub
  exact ⟨s, hs.1, hsG⟩

end Desingularization.FunctorialResolution.Factorization
