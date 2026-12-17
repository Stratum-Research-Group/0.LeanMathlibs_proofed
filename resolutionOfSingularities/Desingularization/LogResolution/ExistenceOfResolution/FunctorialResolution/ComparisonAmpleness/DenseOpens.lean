import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NormalizedBlowupOfUnitIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.DenseOpens
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.dense_preimage_of_dense {X Y P : Scheme.{u}} (h : Y ⟶ X) (j : P ⟶ Y) [IsOpenImmersion j]
    [IsOpenImmersion (j ≫ h)] (hj : Dense (Set.range j.base)) (G : X.Opens) (hGd : Dense (G : Set X)) :
    Dense ((h ⁻¹ᵁ G : Y.Opens) : Set Y) := by
  rw [dense_iff_inter_open]
  rintro A hA ⟨a, ha⟩
  obtain ⟨y, hyA, q, rfl⟩ := hj.inter_open_nonempty A hA ⟨a, ha⟩
  have hO : IsOpen ((j ≫ h).base '' (j.base ⁻¹' A)) :=
    (j ≫ h).isOpenEmbedding.isOpenMap _ (hA.preimage j.continuous)
  obtain ⟨x, ⟨q', hq'A, rfl⟩, hxG⟩ := hGd.inter_open_nonempty _ hO ⟨_, q, hyA, rfl⟩
  refine ⟨j.base q', hq'A, ?_⟩
  show h.base (j.base q') ∈ G
  rw [← Scheme.Hom.comp_apply]
  exact hxG

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.birational_of_dense_opens {N F Y P : Scheme.{u}} (φ : Y ⟶ N) (ν : N ⟶ F) (N0 : N.Opens) (hN0 : Dense (N0 : Set N))
    [IsOpenImmersion (N0.ι ≫ ν)] (G0 G : F.Opens) (hG0 : ν.base ⁻¹' (G0 : Set F) ⊆ N0) (hGG0 : G ≤ G0)
    (hGd : Dense (G : Set F)) (j : P ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion (j ≫ φ ≫ ν)]
    (hj : Dense (Set.range j.base)) (hG : (G : Set F) ⊆ Set.range (j ≫ φ ≫ ν).base)
    (hpre : (φ ≫ ν).base ⁻¹' (G : Set F) ⊆ Set.range j.base) :
    Dense ((ν ⁻¹ᵁ G : N.Opens) : Set N) ∧ IsIso (φ ∣_ (ν ⁻¹ᵁ G)) ∧
      Dense ((φ ⁻¹ᵁ (ν ⁻¹ᵁ G) : Y.Opens) : Set Y) := by
  have hjh : IsOpenImmersion (j ≫ (φ ≫ ν)) := by
    rw [← Category.assoc, Category.assoc]; infer_instance
  refine ⟨?_, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.dense_preimage_of_dense (φ ≫ ν) j hj G hGd⟩
  · rw [dense_iff_inter_open]
    rintro A hA ⟨a, ha⟩
    obtain ⟨b, hbA, hbN⟩ := hN0.inter_open_nonempty A hA ⟨a, ha⟩
    have hO : IsOpen ((N0.ι ≫ ν).base '' (N0.ι.base ⁻¹' A)) :=
      (N0.ι ≫ ν).isOpenEmbedding.isOpenMap _ (hA.preimage N0.ι.continuous)
    obtain ⟨x, ⟨c, hcA, rfl⟩, hxG⟩ := hGd.inter_open_nonempty _ hO ⟨_, ⟨b, hbN⟩, hbA, rfl⟩
    refine ⟨N0.ι.base c, hcA, ?_⟩
    show ν.base (N0.ι.base c) ∈ G
    rw [← Scheme.Hom.comp_apply]
    exact hxG
  · rw [isIso_iff_isOpenImmersion_and_surjective]
    have hrN : Set.range ((φ ⁻¹ᵁ (ν ⁻¹ᵁ G)).ι ≫ φ).base ⊆ Set.range N0.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact hG0 (hGG0 (z.2 : φ.base z.1 ∈ ν ⁻¹ᵁ G))
    let k := IsOpenImmersion.lift N0.ι ((φ ⁻¹ᵁ (ν ⁻¹ᵁ G)).ι ≫ φ) hrN
    have hk : k ≫ N0.ι = (φ ⁻¹ᵁ (ν ⁻¹ᵁ G)).ι ≫ φ := IsOpenImmersion.lift_fac _ _ _
    have hrj : Set.range (φ ⁻¹ᵁ (ν ⁻¹ᵁ G)).ι.base ⊆ Set.range j.base := by
      rw [Scheme.Opens.range_ι]
      intro z hz
      apply hpre
      show ν.base (φ.base z) ∈ G
      exact hz
    let k' := IsOpenImmersion.lift j (φ ⁻¹ᵁ (ν ⁻¹ᵁ G)).ι hrj
    have hk' : k' ≫ j = (φ ⁻¹ᵁ (ν ⁻¹ᵁ G)).ι := IsOpenImmersion.lift_fac _ _ _
    have : IsOpenImmersion (k ≫ (N0.ι ≫ ν)) := by
      rw [← Category.assoc, hk, ← hk', Category.assoc, Category.assoc]; infer_instance
    have : IsOpenImmersion k := IsOpenImmersion.of_comp k (N0.ι ≫ ν)
    have h1 : IsOpenImmersion ((φ ∣_ (ν ⁻¹ᵁ G)) ≫ (ν ⁻¹ᵁ G).ι) := by
      rw [morphismRestrict_ι, ← hk]; infer_instance
    refine ⟨IsOpenImmersion.of_comp _ (ν ⁻¹ᵁ G).ι, ⟨?_⟩⟩
    rintro ⟨u, hu⟩
    have hu' : ν.base u ∈ G := hu
    obtain ⟨q, hq⟩ := hG hu'
    have hinj := (N0.ι ≫ ν).isOpenEmbedding.injective
    have hzN : φ.base (j.base q) ∈ N0 := by
      apply hG0; apply hGG0
      show ν.base (φ.base (j.base q)) ∈ G
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc, Category.assoc]
      rw [hq]; exact hu'
    have huN : u ∈ N0 := hG0 (hGG0 hu')
    obtain ⟨a, ha⟩ : φ.base (j.base q) ∈ Set.range N0.ι.base := by
      rw [Scheme.Opens.range_ι]; exact hzN
    obtain ⟨c, hc⟩ : u ∈ Set.range N0.ι.base := by
      rw [Scheme.Opens.range_ι]; exact huN
    have hac : a = c := by
      apply hinj
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ha, hc, ← hq]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    have hφu : φ.base (j.base q) = u := by rw [← ha, hac, hc]
    have hmem : j.base q ∈ φ ⁻¹ᵁ (ν ⁻¹ᵁ G) := by
      show φ.base (j.base q) ∈ ν ⁻¹ᵁ G
      rw [hφu]; exact hu
    refine ⟨⟨j.base q, hmem⟩, ?_⟩
    apply Subtype.ext
    refine (morphismRestrict_base_coe φ (ν ⁻¹ᵁ G) _).trans ?_
    exact hφu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.exists_dense_opens_of_isNormalizedBlowup {N F : Scheme.{u}} {ν : N ⟶ F} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) :
    ∃ (N0 : N.Opens) (G0 : F.Opens), Dense (N0 : Set N) ∧ IsOpenImmersion (N0.ι ≫ ν) ∧
      Dense (G0 : Set F) ∧ ν.base ⁻¹' (G0 : Set F) ⊆ N0 := by
  obtain ⟨B, b, ν', hb, hcomp, -, -, U0, hU0d, hU0i, hU0pre⟩ := h
  have : IsIso b := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isIso_of_isBlowup_unitIdeal hb
  have hbb : ∀ c : B, (inv b).base (b.base c) = c := fun c => by
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; simp
  have hbb' : ∀ x : F, b.base ((inv b).base x) = x := fun x => by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; simp
  refine ⟨ν' ⁻¹ᵁ U0, (inv b) ⁻¹ᵁ U0, hU0pre, ?_, ?_, ?_⟩
  · subst hcomp
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    infer_instance
  · rw [dense_iff_inter_open]
    rintro A hA ⟨a, ha⟩
    obtain ⟨c, hcA, hcU⟩ := hU0d.inter_open_nonempty (b.base ⁻¹' A) (hA.preimage b.continuous)
      ⟨(inv b).base a, by show b.base ((inv b).base a) ∈ A; rw [hbb']; exact ha⟩
    refine ⟨b.base c, hcA, ?_⟩
    show (inv b).base (b.base c) ∈ U0
    rw [hbb]; exact hcU
  · intro z hz
    have hz' : (inv b).base (ν.base z) ∈ U0 := hz
    rw [← hcomp, Scheme.Hom.comp_apply, hbb] at hz'
    exact hz'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.DenseOpens
