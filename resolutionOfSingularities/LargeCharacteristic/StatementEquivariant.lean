import LargeCharacteristic.StatementPrincipalisation

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic

def EquivarianceConclusion {X W : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (CommRingCat.of k)) (I J : X.IdealSheafData) (π : W ⟶ X) : Prop :=
  ∀ φ : X ⟶ X, IsIso φ → φ ≫ f = f → inverseImageIdeal I φ = I →
    inverseImageIdeal J φ = J ∧
      ∃ φ' : W ⟶ W, φ' ≫ π = π ≫ φ ∧ IsIso φ' ∧ ∀ ψ : W ⟶ W, ψ ≫ π = π ≫ φ → ψ = φ'

def EquivariantPrincipalisationFieldsCharDimAtMost (p d : ℕ) : Prop :=
  p.Prime →
    ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
      ResolutionHypotheses d f →
        ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
          ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
            PrincipalisationConclusion I J π U ∧ EquivarianceConclusion f I J π

def EquivariantPrincipalisationAllFieldsLargeCharacteristic : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
    EquivariantPrincipalisationFieldsCharDimAtMost.{u} p d

theorem principalisationFieldsCharDimAtMost_of_equivariant {p d : ℕ}
    (H : EquivariantPrincipalisationFieldsCharDimAtMost.{u} p d) :
    PrincipalisationFieldsCharDimAtMost.{u} p d := by
  intro hp k _ _ X f hf I hI
  obtain ⟨J, W, π, U, h, -⟩ := H hp k X f hf I hI
  exact ⟨J, W, π, U, h⟩

theorem principalisationAllFieldsLargeCharacteristic_of_equivariant
    (H : EquivariantPrincipalisationAllFieldsLargeCharacteristic.{u}) :
    PrincipalisationAllFieldsLargeCharacteristic.{u} := by
  intro d
  obtain ⟨p₀, hp₀⟩ := H d
  exact ⟨p₀, fun p hp hle => principalisationFieldsCharDimAtMost_of_equivariant (hp₀ p hp hle)⟩

theorem resolutionAllFieldsLargeCharacteristic_of_equivariant
    (H : EquivariantPrincipalisationAllFieldsLargeCharacteristic.{u}) :
    ResolutionAllFieldsLargeCharacteristic.{u} :=
  resolutionAllFieldsLargeCharacteristic_of_principalisation
    (principalisationAllFieldsLargeCharacteristic_of_equivariant H)

theorem equivariance_existsUnique_lift_of_isBlowUp {X W : Scheme.{u}} {J : X.IdealSheafData}
    {π : W ⟶ X} (hπ : IsBlowUp J π) (φ : X ⟶ X) (hJ : inverseImageIdeal J φ = J) :
    ∃! ψ : W ⟶ W, ψ ≫ π = π ≫ φ := by
  refine hπ.2 W (π ≫ φ) ?_
  have e : inverseImageIdeal J (π ≫ φ) = inverseImageIdeal J π := by
    simp only [inverseImageIdeal] at hJ ⊢
    rw [Scheme.IdealSheafData.comap_comp, hJ]
  rw [e]
  exact hπ.1

private theorem equivariance_inverseImageIdeal_inv {X : Scheme.{u}} {J : X.IdealSheafData}
    (φ : X ⟶ X) [IsIso φ] (hJ : inverseImageIdeal J φ = J) : inverseImageIdeal J (inv φ) = J := by
  simp only [inverseImageIdeal] at hJ ⊢
  conv_lhs => rw [← hJ]
  rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem equivarianceConclusion_iff_of_isBlowUp {X W : Scheme.{u}} {k : Type u} [Field k]
    {f : X ⟶ Spec (CommRingCat.of k)} {I J : X.IdealSheafData} {π : W ⟶ X}
    (hπ : IsBlowUp J π) :
    EquivarianceConclusion f I J π ↔
      ∀ φ : X ⟶ X, IsIso φ → φ ≫ f = f → inverseImageIdeal I φ = I →
        inverseImageIdeal J φ = J := by
  refine ⟨fun h φ hφ hf hI => (h φ hφ hf hI).1, fun hJ φ hφ hf hI => ?_⟩
  have hJφ := hJ φ hφ hf hI
  obtain ⟨ψ, hψ, hψu⟩ := equivariance_existsUnique_lift_of_isBlowUp hπ φ hJφ
  obtain ⟨χ, hχ, -⟩ := equivariance_existsUnique_lift_of_isBlowUp hπ (inv φ)
    (equivariance_inverseImageIdeal_inv φ hJφ)
  obtain ⟨e, -, he⟩ := equivariance_existsUnique_lift_of_isBlowUp hπ (𝟙 X)
    (by simp only [inverseImageIdeal]; exact Scheme.IdealSheafData.comap_id J)
  have hid : (𝟙 W) ≫ π = π ≫ 𝟙 X := by simp
  have h1 : ψ ≫ χ = 𝟙 W := by
    have a : (ψ ≫ χ) ≫ π = π ≫ 𝟙 X := by
      rw [Category.assoc, hχ, ← Category.assoc, hψ, Category.assoc, IsIso.hom_inv_id]
    exact (he _ a).trans (he _ hid).symm
  have h2 : χ ≫ ψ = 𝟙 W := by
    have a : (χ ≫ ψ) ≫ π = π ≫ 𝟙 X := by
      rw [Category.assoc, hψ, ← Category.assoc, hχ, Category.assoc, IsIso.inv_hom_id]
    exact (he _ a).trans (he _ hid).symm
  exact ⟨hJφ, ψ, hψ, ⟨⟨χ, h1, h2⟩⟩, hψu⟩

theorem equivariance_hypotheses_id {X : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) :
    IsIso (𝟙 X) ∧ 𝟙 X ≫ f = f ∧ inverseImageIdeal I (𝟙 X) = I :=
  ⟨inferInstance, Category.id_comp f, Scheme.IdealSheafData.comap_id I⟩

theorem EquivarianceConclusion.lift_id {X W : Scheme.{u}} {k : Type u} [Field k]
    {f : X ⟶ Spec (CommRingCat.of k)} {I J : X.IdealSheafData} {π : W ⟶ X}
    (h : EquivarianceConclusion f I J π) :
    inverseImageIdeal J (𝟙 X) = J ∧
      ∃ φ' : W ⟶ W, φ' ≫ π = π ≫ 𝟙 X ∧ IsIso φ' ∧ ∀ ψ : W ⟶ W, ψ ≫ π = π ≫ 𝟙 X → ψ = φ' := by
  obtain ⟨h1, h2, h3⟩ := equivariance_hypotheses_id f I
  exact h (𝟙 X) h1 h2 h3

theorem EquivarianceConclusion.lift_id_eq {X W : Scheme.{u}} {k : Type u} [Field k]
    {f : X ⟶ Spec (CommRingCat.of k)} {I J : X.IdealSheafData} {π : W ⟶ X}
    (h : EquivarianceConclusion f I J π) (ψ : W ⟶ W) (hψ : ψ ≫ π = π ≫ 𝟙 X) : ψ = 𝟙 W := by
  obtain ⟨-, φ', -, -, hu⟩ := h.lift_id
  exact (hu ψ hψ).trans (hu (𝟙 W) (by simp)).symm

section SwapExample

variable (k : Type u) [Field k]

noncomputable def equivarianceSwapStructure :
    Spec (CommRingCat.of (k × k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))

noncomputable def equivarianceSwap :
    Spec (CommRingCat.of (k × k)) ⟶ Spec (CommRingCat.of (k × k)) :=
  Spec.map (CommRingCat.ofHom (RingEquiv.prodComm : k × k ≃+* k × k).toRingHom)

def equivarianceSwapPoint : Spec (CommRingCat.of (k × k)) :=
  (⟨RingHom.ker (RingHom.fst k k), RingHom.ker_isPrime _⟩ : PrimeSpectrum (k × k))

noncomputable def equivarianceSwapIdeal :
    (Spec (CommRingCat.of (k × k))).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨{equivarianceSwapPoint k},
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal (equivarianceSwapPoint k)).2
        (RingHom.ker_isMaximal_of_surjective (RingHom.fst k k) Prod.fst_surjective)⟩

theorem equivarianceSwap_comp_self : equivarianceSwap k ≫ equivarianceSwap k = 𝟙 _ := by
  rw [equivarianceSwap, ← Spec.map_comp, ← Spec.map_id]
  congr 1

theorem equivarianceSwap_isIso : IsIso (equivarianceSwap k) :=
  ⟨⟨equivarianceSwap k, equivarianceSwap_comp_self k, equivarianceSwap_comp_self k⟩⟩

theorem equivarianceSwap_comp_structure :
    equivarianceSwap k ≫ equivarianceSwapStructure k = equivarianceSwapStructure k := by
  rw [equivarianceSwap, equivarianceSwapStructure, ← Spec.map_comp]
  congr 1

theorem equivarianceSwap_inverseImageIdeal_top :
    inverseImageIdeal (⊤ : (Spec (CommRingCat.of (k × k))).IdealSheafData) (equivarianceSwap k) =
      ⊤ :=
  Scheme.IdealSheafData.comap_top _

theorem equivarianceSwap_apply_point_ne :
    equivarianceSwap k (equivarianceSwapPoint k) ≠ equivarianceSwapPoint k := by
  intro h
  have h' : PrimeSpectrum.comap (RingEquiv.prodComm : k × k ≃+* k × k).toRingHom
      (equivarianceSwapPoint k) = equivarianceSwapPoint k := h
  have e := congrArg (fun x : PrimeSpectrum (k × k) => ((0 : k), (1 : k)) ∈ x.asIdeal) h'
  simp [equivarianceSwapPoint] at e

theorem equivarianceSwap_ne_id : equivarianceSwap k ≠ 𝟙 _ := by
  intro h
  apply equivarianceSwap_apply_point_ne k
  rw [h]
  rfl

theorem equivarianceSwap_inverseImageIdeal_ne :
    inverseImageIdeal (equivarianceSwapIdeal k) (equivarianceSwap k) ≠ equivarianceSwapIdeal k := by
  intro h
  have hs := congrArg
    (fun J : (Spec (CommRingCat.of (k × k))).IdealSheafData =>
      (J.support : Set (Spec (CommRingCat.of (k × k))))) h
  simp only [inverseImageIdeal, Scheme.IdealSheafData.support_comap,
    TopologicalSpace.Closeds.coe_preimage, equivarianceSwapIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal] at hs
  change (equivarianceSwap k) ⁻¹' {equivarianceSwapPoint k} = {equivarianceSwapPoint k} at hs
  have h0 : equivarianceSwapPoint k ∈
      (equivarianceSwap k) ⁻¹' {equivarianceSwapPoint k} := by
    rw [hs]
    rfl
  exact equivarianceSwap_apply_point_ne k h0

theorem equivarianceSwap_not_equivarianceConclusion {W : Scheme.{u}}
    (π : W ⟶ Spec (CommRingCat.of (k × k))) :
    ¬ EquivarianceConclusion (equivarianceSwapStructure k) ⊤ (equivarianceSwapIdeal k) π :=
  fun h => equivarianceSwap_inverseImageIdeal_ne k
    (h _ (equivarianceSwap_isIso k) (equivarianceSwap_comp_structure k)
      (equivarianceSwap_inverseImageIdeal_top k)).1

end SwapExample

end LargeCharacteristic
