import LargeCharacteristic.Statement

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace LargeCharacteristic

def IsNonzeroAtGenericPoints {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ η : X, closure {η} ∈ irreducibleComponents X →
    ∃ (V : X.affineOpens) (hη : η ∈ (V : X.Opens)),
      Ideal.map (X.presheaf.germ V η hη).hom (I.ideal V) ≠ ⊥

def PrincipalisationConclusion {X W : Scheme.{u}} (I J : X.IdealSheafData) (π : W ⟶ X)
    (U : X.Opens) : Prop :=
  IsBlowUp J π ∧
  (J.support : Set X) ⊆ (U : Set X)ᶜ ∧
  IsProper π ∧
  IsRegularScheme W ∧
  IsIso (π ∣_ U) ∧
  (∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ (I.support : Set X)) ∧
  (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w) ∧
    ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (S : Finset (Fin m)),
      Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
      ringKrullDim (W.presheaf.stalk w) = (m : WithBot ℕ∞) ∧
      ∀ (w' : W) (h : w' ⤳ w),
        (w' ∈ π ⁻¹ᵁ U ↔ IsUnit ((W.presheaf.stalkSpecializes h).hom (∏ i ∈ S, z i)))) ∧
  IsEffectiveCartier (inverseImageIdeal I π)

def PrincipalisationFieldsCharDimAtMost (p d : ℕ) : Prop :=
  p.Prime →
    ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
      ResolutionHypotheses d f →
        ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
          ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
            PrincipalisationConclusion I J π U

def PrincipalisationAllFieldsLargeCharacteristic : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p → PrincipalisationFieldsCharDimAtMost.{u} p d

theorem isNonzeroAtGenericPoints_top (X : Scheme.{u}) :
    IsNonzeroAtGenericPoints (⊤ : X.IdealSheafData) := by
  intro η _
  obtain ⟨V, hV, hηV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := η) (U := (⊤ : X.Opens)) trivial
  refine ⟨⟨V, hV⟩, hηV, ?_⟩
  rw [Scheme.IdealSheafData.ideal_top, Pi.top_apply, Ideal.map_top]
  exact top_ne_bot

theorem principalisation_dense_of_regular {X : Scheme.{u}} [IsReduced X] (U : X.Opens)
    (hU : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) → x ∈ U) : Dense (U : Set X) := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨x, hxV⟩
  have hZ := irreducibleComponent_mem_irreducibleComponents x
  have hZc : IsClosed (irreducibleComponent x) := isClosed_of_mem_irreducibleComponents _ hZ
  have hg := hZ.1.isGenericPoint_genericPoint_closure
  rw [hZc.closure_eq] at hg
  set η := hZ.1.genericPoint
  have hxη : η ⤳ x := by
    rw [specializes_iff_mem_closure, hg.def]
    exact mem_irreducibleComponent
  refine ⟨η, hxη.mem_open hV hxV, hU η ?_⟩
  have hF := isField_stalk_of_closure_mem_irreducibleComponents (X := X) (x := η) (by rw [hg.def]; exact hZ)
  let := hF.toField
  infer_instance

theorem resolutionFieldsCharDimAtMost_of_principalisation {p d : ℕ}
    (H : PrincipalisationFieldsCharDimAtMost.{u} p d) : ResolutionFieldsCharDimAtMost.{u} p d := by
  intro hp k _ _ X f hf
  obtain ⟨J, W, π, U, h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    H hp k X f hf ⊤ (isNonzeroAtGenericPoints_top X)
  have hsupp : ∀ x : X, x ∉ ((⊤ : X.IdealSheafData).support : Set X) := by
    intro x hx
    rw [Scheme.IdealSheafData.support_top] at hx
    exact absurd hx (by simp)
  have hU : ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) := fun x => by
    rw [h6 x]
    exact ⟨fun h => h.1, fun h => ⟨h, hsupp x⟩⟩
  have : IsReduced X := hf.1
  refine ⟨J, W, π, U, h1, ?_, h4, h3, principalisation_dense_of_regular U fun x hx => (hU x).2 hx,
    h5, hU, h7⟩
  intro x hx hreg
  exact h2 hx ((hU x).2 hreg)

theorem resolutionAllFieldsLargeCharacteristic_of_principalisation
    (H : PrincipalisationAllFieldsLargeCharacteristic.{u}) :
    ResolutionAllFieldsLargeCharacteristic.{u} := by
  intro d
  obtain ⟨p₀, hp₀⟩ := H d
  exact ⟨p₀, fun p hp hle => resolutionFieldsCharDimAtMost_of_principalisation (hp₀ p hp hle)⟩

end LargeCharacteristic
