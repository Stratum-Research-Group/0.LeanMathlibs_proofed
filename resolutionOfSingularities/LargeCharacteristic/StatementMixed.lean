import LargeCharacteristic.StatementCharZero
import LargeCharacteristic.RegularSchemeExamples

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace LargeCharacteristic

def ResidueCharacteristicsZeroOrAtLeast (p₀ : ℕ) (X : Scheme.{u}) : Prop :=
  ∀ x : X, ringChar (X.residueField x) = 0 ∨ p₀ ≤ ringChar (X.residueField x)

def IsCompositeOfTwoBlowUps {X W : Scheme.{u}} (π : W ⟶ X) (U : X.Opens) : Prop :=
  ∃ (J₁ : X.IdealSheafData) (W₁ : Scheme.{u}) (π₁ : W₁ ⟶ X) (J₂ : W₁.IdealSheafData)
    (π₂ : W ⟶ W₁), IsBlowUp J₁ π₁ ∧ (J₁.support : Set X) ⊆ (U : Set X)ᶜ ∧
      IsBlowUp J₂ π₂ ∧ (J₂.support : Set W₁) ⊆ ((π₁ ⁻¹ᵁ U : W₁.Opens) : Set W₁)ᶜ ∧ π₂ ≫ π₁ = π

def ComplementIsStrictNormalCrossings {X W : Scheme.{u}} (π : W ⟶ X) (U : X.Opens) : Prop :=
  ∀ w : W, IsRegularLocalRing (W.presheaf.stalk w) ∧
    ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (S : Finset (Fin m)),
      Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
      ringKrullDim (W.presheaf.stalk w) = (m : WithBot ℕ∞) ∧
      ∀ (w' : W) (h : w' ⤳ w),
        (w' ∈ π ⁻¹ᵁ U ↔ IsUnit ((W.presheaf.stalkSpecializes h).hom (∏ i ∈ S, z i)))

def MixedPrincipalisationConclusion {X W : Scheme.{u}} (I : X.IdealSheafData) (π : W ⟶ X)
    (U : X.Opens) : Prop :=
  IsCompositeOfTwoBlowUps π U ∧
  IsProper π ∧
  IsRegularScheme W ∧
  IsIso (π ∣_ U) ∧
  (∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ (I.support : Set X)) ∧
  ComplementIsStrictNormalCrossings π U ∧
  IsEffectiveCartier (inverseImageIdeal I π)

def PrincipalisationMixedDimAtMost (p₀ d : ℕ) : Prop :=
  ∀ X : Scheme.{u}, ExcellentHypotheses d X → ResidueCharacteristicsZeroOrAtLeast p₀ X →
    ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
      ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), MixedPrincipalisationConclusion I π U

def PrincipalisationMixedCharacteristic : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, PrincipalisationMixedDimAtMost.{u} p₀ d

def MixedResolutionConclusion {X W : Scheme.{u}} (π : W ⟶ X) (U : X.Opens) : Prop :=
  IsCompositeOfTwoBlowUps π U ∧
  IsProper π ∧
  IsRegularScheme W ∧
  Dense (U : Set X) ∧
  IsIso (π ∣_ U) ∧
  (∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)) ∧
  ComplementIsStrictNormalCrossings π U

def ResolutionMixedDimAtMost (p₀ d : ℕ) : Prop :=
  ∀ X : Scheme.{u}, ExcellentHypotheses d X → ResidueCharacteristicsZeroOrAtLeast p₀ X →
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), MixedResolutionConclusion π U

def ResolutionMixedCharacteristic : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ResolutionMixedDimAtMost.{u} p₀ d

theorem resolutionMixedDimAtMost_of_principalisation {p₀ d : ℕ}
    (H : PrincipalisationMixedDimAtMost.{u} p₀ d) : ResolutionMixedDimAtMost.{u} p₀ d := by
  intro X hX hres
  obtain ⟨W, π, U, h1, h2, h3, h4, h5, h6, -⟩ := H X hX hres ⊤ (isNonzeroAtGenericPoints_top X)
  have hsupp : ∀ x : X, x ∉ ((⊤ : X.IdealSheafData).support : Set X) := by
    intro x hx
    rw [Scheme.IdealSheafData.support_top] at hx
    exact absurd hx (by simp)
  have hU : ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) := fun x => by
    rw [h5 x]
    exact ⟨fun h => h.1, fun h => ⟨h, hsupp x⟩⟩
  have : IsReduced X := hX.2.1
  exact ⟨W, π, U, h1, h2, h3, principalisation_dense_of_regular U fun x hx => (hU x).2 hx, h4,
    hU, h6⟩

theorem resolutionMixedCharacteristic_of_principalisation
    (H : PrincipalisationMixedCharacteristic.{u}) : ResolutionMixedCharacteristic.{u} := by
  intro d
  obtain ⟨p₀, hp₀⟩ := H d
  exact ⟨p₀, resolutionMixedDimAtMost_of_principalisation hp₀⟩

theorem ResidueCharacteristicsZeroOrAtLeast.mono {p₀ p₁ : ℕ} {X : Scheme.{u}} (h : p₀ ≤ p₁)
    (hX : ResidueCharacteristicsZeroOrAtLeast p₁ X) : ResidueCharacteristicsZeroOrAtLeast p₀ X :=
  fun x => (hX x).imp_right h.trans

theorem principalisationMixedDimAtMost_mono {p₀ p₁ d d' : ℕ} (hp : p₀ ≤ p₁) (hd : d' ≤ d)
    (H : PrincipalisationMixedDimAtMost.{u} p₀ d) : PrincipalisationMixedDimAtMost.{u} p₁ d' := by
  intro X hX hres I hI
  refine H X ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.trans ?_⟩ (hres.mono hp) I hI
  exact_mod_cast hd

theorem ringChar_residueField_of_prime_eq_zero {X : Scheme.{u}} {p : ℕ} (hp : p.Prime)
    (h : ((p : ℕ) : Γ(X, ⊤)) = 0) (x : X) : ringChar (X.residueField x) = p := by
  have h1 : ((p : ℕ) : X.residueField x) = 0 := by
    rw [← map_natCast (X.evaluation ⊤ x trivial).hom, h, map_zero]
  exact CharP.ringChar_of_prime_eq_zero hp h1

theorem residueCharacteristicsZeroOrAtLeast_of_prime_eq_zero {X : Scheme.{u}} {p : ℕ}
    (hp : p.Prime) (h : ((p : ℕ) : Γ(X, ⊤)) = 0) : ResidueCharacteristicsZeroOrAtLeast p X :=
  fun x => Or.inr (ringChar_residueField_of_prime_eq_zero hp h x).ge

theorem ringChar_residueField_of_rationals {X : Scheme.{u}} (h : RationalsInGlobalSections X)
    (x : X) : ringChar (X.residueField x) = 0 := by
  by_contra hne
  have hu := (h _ hne).map (X.evaluation ⊤ x trivial).hom
  rw [map_natCast, ringChar.Nat.cast_ringChar] at hu
  exact not_isUnit_zero hu

theorem residueCharacteristicsZeroOrAtLeast_of_rationals {X : Scheme.{u}}
    (h : RationalsInGlobalSections X) (p₀ : ℕ) : ResidueCharacteristicsZeroOrAtLeast p₀ X :=
  fun x => Or.inl (ringChar_residueField_of_rationals h x)

private theorem mixed_support_top_subset {T : Scheme.{u}} (s : Set T) :
    ((⊤ : T.IdealSheafData).support : Set T) ⊆ s := by
  rw [Scheme.IdealSheafData.support_top]
  intro x hx
  exact absurd hx (by simp)

theorem isCompositeOfTwoBlowUps_of_isBlowUp {X W : Scheme.{u}} {J : X.IdealSheafData}
    {π : W ⟶ X} {U : X.Opens} (h : IsBlowUp J π) (hJ : (J.support : Set X) ⊆ (U : Set X)ᶜ) :
    IsCompositeOfTwoBlowUps π U :=
  ⟨J, W, π, ⊤, 𝟙 W, h, hJ, isBlowUp_top_id W, mixed_support_top_subset _, Category.id_comp π⟩

theorem mixedPrincipalisationConclusion_of_principalisationConclusion {X W : Scheme.{u}}
    {I J : X.IdealSheafData} {π : W ⟶ X} {U : X.Opens}
    (h : PrincipalisationConclusion I J π U) : MixedPrincipalisationConclusion I π U := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨isCompositeOfTwoBlowUps_of_isBlowUp h1 h2, h3, h4, h5, h6, h7, h8⟩

theorem mixedResolutionConclusion_of_resolutionConclusion {X W : Scheme.{u}}
    {J : X.IdealSheafData} {π : W ⟶ X} {U : X.Opens}
    (h : ResolutionConclusion J π U) : MixedResolutionConclusion π U := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨isCompositeOfTwoBlowUps_of_isBlowUp h1 fun x hx hxU => ?_, h4, h3, h5, h6, h7, h8⟩
  exact h2 hx ((h7 x).1 hxU)

theorem principalisationMixed_of_prime_eq_zero (H : PrincipalisationMixedCharacteristic.{u})
    (d : ℕ) : ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      ∀ X : Scheme.{u}, ExcellentHypotheses d X → ((p : ℕ) : Γ(X, ⊤)) = 0 →
        ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
          ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), MixedPrincipalisationConclusion I π U := by
  obtain ⟨p₀, hp₀⟩ := H d
  exact ⟨p₀, fun p hp hle X hX hpX =>
    hp₀ X hX ((residueCharacteristicsZeroOrAtLeast_of_prime_eq_zero hp hpX).mono hle)⟩

theorem principalisationMixed_of_rationals (H : PrincipalisationMixedCharacteristic.{u})
    (d : ℕ) (X : Scheme.{u}) (hX : ExcellentHypotheses d X) (hQ : RationalsInGlobalSections X)
    (I : X.IdealSheafData) (hI : IsNonzeroAtGenericPoints I) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), MixedPrincipalisationConclusion I π U := by
  obtain ⟨p₀, hp₀⟩ := H d
  exact hp₀ X hX (residueCharacteristicsZeroOrAtLeast_of_rationals hQ p₀) I hI

private theorem mixed_excellentHypotheses_of_field {d : ℕ} {k : Type u} [Field k]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} (hf : ResolutionHypotheses d f)
    (hX : IsExcellentScheme X) : ExcellentHypotheses d X := by
  have hqc : QuasiCompact f := hf.2.2.2.1
  exact ⟨QuasiCompact.compactSpace_of_compactSpace f, hf.1, hX, hf.2.2.2.2⟩

private theorem mixed_prime_eq_zero_of_field {p : ℕ} {k : Type u} [Field k] [CharP k p]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) : ((p : ℕ) : Γ(X, ⊤)) = 0 := by
  have h1 : ((p : ℕ) : Γ(Spec (CommRingCat.of k), ⊤)) = 0 := by
    rw [← map_natCast (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom, CharP.cast_eq_zero,
      map_zero]
  rw [← map_natCast f.appTop.hom, h1, map_zero]

theorem principalisationMixed_fields_charP (H : PrincipalisationMixedCharacteristic.{u})
    (hexc : ∀ (d : ℕ) (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
      ResolutionHypotheses d f → IsExcellentScheme X) (d : ℕ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
        ResolutionHypotheses d f → ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
          ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), MixedPrincipalisationConclusion I π U := by
  obtain ⟨p₀, hp₀⟩ := principalisationMixed_of_prime_eq_zero H d
  exact ⟨p₀, fun p hp hle k _ _ X f hf =>
    hp₀ p hp hle X (mixed_excellentHypotheses_of_field hf (hexc d k X f hf))
      (mixed_prime_eq_zero_of_field f)⟩

theorem principalisationMixed_fields_charZero (H : PrincipalisationMixedCharacteristic.{u})
    (hexc : ∀ (d : ℕ) (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
      ResolutionHypotheses d f → IsExcellentScheme X) (d : ℕ)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    (hf : ResolutionHypotheses d f) (I : X.IdealSheafData) (hI : IsNonzeroAtGenericPoints I) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), MixedPrincipalisationConclusion I π U :=
  principalisationMixed_of_rationals H d X
    (mixed_excellentHypotheses_of_field hf (hexc d k X f hf)) (rationalsInGlobalSections_of_field f)
    I hI

theorem mixedPrincipalisationConclusion_of_isRegularScheme {X : Scheme.{u}}
    (hX : IsRegularScheme X) :
    MixedPrincipalisationConclusion (⊤ : X.IdealSheafData) (𝟙 X) ⊤ := by
  obtain ⟨h1, -, h3, h4, -, h6, -, h8⟩ := resolutionConclusion_of_isRegularScheme hX
  refine ⟨isCompositeOfTwoBlowUps_of_isBlowUp h1 (mixed_support_top_subset _), h4, h3, h6,
    fun x => ?_, h8, ?_⟩
  · rw [Scheme.IdealSheafData.support_top]
    exact ⟨fun _ => ⟨hX x, by simp⟩, fun _ => trivial⟩
  · rw [inverseImageIdeal_top]
    exact isEffectiveCartier_top X

theorem isCompositeOfTwoBlowUps_of_isEmpty {X W : Scheme.{u}} [IsEmpty W] (π : W ⟶ X) :
    IsCompositeOfTwoBlowUps π ⊥ :=
  isCompositeOfTwoBlowUps_of_isBlowUp ((isBlowUp_bot_iff π).2 inferInstance) (by simp)

private theorem mixed_regular_notMem_support_of_generic {X : Scheme.{u}} [IsReduced X]
    {I : X.IdealSheafData} (hI : IsNonzeroAtGenericPoints I) {η : X}
    (hη : closure {η} ∈ irreducibleComponents X) :
    IsRegularLocalRing (X.presheaf.stalk η) ∧ η ∉ (I.support : Set X) := by
  have hF := isField_stalk_of_closure_mem_irreducibleComponents (X := X) (x := η) hη
  obtain ⟨V, hηV, hne⟩ := hI η hη
  refine ⟨by let := hF.toField; infer_instance, ?_⟩
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ I.ideal V, (X.presheaf.germ V η hηV).hom f ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact hne ((Ideal.map_eq_bot_iff_le_ker _).2 fun f hf => (RingHom.mem_ker).2 (hcon f hf))
  obtain ⟨b, hb⟩ := hF.mul_inv_cancel hf0
  have hu : IsUnit ((X.presheaf.germ V η hηV).hom f) :=
    ⟨⟨_, b, hb, by rw [mul_comm]; exact hb⟩, rfl⟩
  intro hmem
  have hmem' : η ∈ I.support := hmem
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hηV, Scheme.mem_zeroLocus_iff] at hmem'
  exact hmem' f hf ((X.mem_basicOpen f η hηV).2 hu)

theorem MixedPrincipalisationConclusion.nonempty {X W : Scheme.{u}} [IsReduced X] [Nonempty X]
    {I : X.IdealSheafData} (hI : IsNonzeroAtGenericPoints I) {π : W ⟶ X} {U : X.Opens}
    (h : MixedPrincipalisationConclusion I π U) : Nonempty W := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hZ := irreducibleComponent_mem_irreducibleComponents x
  have hZc : IsClosed (irreducibleComponent x) := isClosed_of_mem_irreducibleComponents _ hZ
  have hg := hZ.1.isGenericPoint_genericPoint_closure
  rw [hZc.closure_eq] at hg
  have hη : closure {hZ.1.genericPoint} ∈ irreducibleComponents X := by rw [hg.def]; exact hZ
  have hU : hZ.1.genericPoint ∈ U :=
    (h.2.2.2.2.1 _).2 (mixed_regular_notMem_support_of_generic hI hη)
  have := h.2.2.2.1
  exact ⟨((inv (π ∣_ U)) ⟨_, hU⟩).1⟩

theorem not_mixedPrincipalisationConclusion_of_isEmpty {X W : Scheme.{u}} [IsReduced X]
    [Nonempty X] [IsEmpty W] {I : X.IdealSheafData} (hI : IsNonzeroAtGenericPoints I)
    (π : W ⟶ X) (U : X.Opens) : ¬ MixedPrincipalisationConclusion I π U := fun h => by
  obtain ⟨w⟩ := h.nonempty hI
  exact isEmptyElim w

theorem MixedResolutionConclusion.nonempty {X W : Scheme.{u}} [Nonempty X] {π : W ⟶ X}
    {U : X.Opens} (h : MixedResolutionConclusion π U) : Nonempty W := by
  obtain ⟨x, hx⟩ := h.2.2.2.1.nonempty
  have := h.2.2.2.2.1
  exact ⟨((inv (π ∣_ U)) ⟨x, hx⟩).1⟩

theorem not_mixedResolutionConclusion_of_isEmpty {X W : Scheme.{u}} [Nonempty X] [IsEmpty W]
    (π : W ⟶ X) (U : X.Opens) : ¬ MixedResolutionConclusion π U := fun h => by
  obtain ⟨w⟩ := h.nonempty
  exact isEmptyElim w

end LargeCharacteristic
