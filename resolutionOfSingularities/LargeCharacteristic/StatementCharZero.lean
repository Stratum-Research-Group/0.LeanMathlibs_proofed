import LargeCharacteristic.StatementPrincipalisation
import LargeCharacteristic.BlowUpElementaryFacts
import LargeCharacteristic.StatementEquivariant
import LargeCharacteristic.StatementExcellent

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic

def ResolutionFieldsCharZeroDimAtMost (d : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
    ResolutionHypotheses d f →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
        ResolutionConclusion J π U

def ResolutionAllFieldsCharZero : Prop :=
  ∀ d : ℕ, ResolutionFieldsCharZeroDimAtMost.{u} d

def PrincipalisationFieldsCharZeroDimAtMost (d : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
    ResolutionHypotheses d f →
      ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
        ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          PrincipalisationConclusion I J π U

def PrincipalisationAllFieldsCharZero : Prop :=
  ∀ d : ℕ, PrincipalisationFieldsCharZeroDimAtMost.{u} d

theorem resolutionFieldsCharZeroDimAtMost_iff_charP_zero (d : ℕ) :
    ResolutionFieldsCharZeroDimAtMost.{u} d ↔
      ∀ (k : Type u) [Field k] [CharP k 0] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
        ResolutionHypotheses d f →
          ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
            ResolutionConclusion J π U := by
  constructor
  · intro H k _ _ X f hf
    have : CharZero k := CharP.charP_to_charZero k
    exact H k X f hf
  · intro H k _ _ X f hf
    have : CharP k 0 := CharP.ofCharZero k
    exact H k X f hf

theorem resolutionFieldsCharZeroDimAtMost_mono {d d' : ℕ} (hd : d' ≤ d)
    (H : ResolutionFieldsCharZeroDimAtMost.{u} d) : ResolutionFieldsCharZeroDimAtMost.{u} d' := by
  intro k _ _ X f hf
  refine H k X f ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.trans ?_⟩
  exact_mod_cast hd

theorem resolutionFieldsCharZeroDimAtMost_of_principalisation {d : ℕ}
    (H : PrincipalisationFieldsCharZeroDimAtMost.{u} d) :
    ResolutionFieldsCharZeroDimAtMost.{u} d := by
  intro k _ _ X f hf
  obtain ⟨J, W, π, U, h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    H k X f hf ⊤ (isNonzeroAtGenericPoints_top X)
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

theorem resolutionAllFieldsCharZero_of_principalisation
    (H : PrincipalisationAllFieldsCharZero.{u}) : ResolutionAllFieldsCharZero.{u} :=
  fun d => resolutionFieldsCharZeroDimAtMost_of_principalisation (H d)

theorem exists_field_charZero : ∃ (k : Type u) (_ : Field k), CharZero k := by
  have : CharP (ULift.{u} ℚ) 0 := inferInstance
  exact ⟨ULift.{u} ℚ, inferInstance, CharP.charP_to_charZero _⟩

theorem axes_nonvacuous_charZero (k : Type u) [Field k] [CharZero k] :
    ResolutionHypotheses 1 (axesToSpec k) ∧ ¬ IsRegularScheme (axes k) ∧
      ∀ (J : (axes k).IdealSheafData) (W : Scheme.{u}) (π : W ⟶ axes k) (U : (axes k).Opens),
        ResolutionConclusion J π U → ¬ IsIso π :=
  ⟨axes_resolutionHypotheses k, axes_not_isRegularScheme k,
    fun _ _ _ _ h => not_isIso_of_resolutionConclusion h (axes_not_isRegularScheme k)⟩

theorem principalisationFieldsCharZeroDimAtMost_iff_charP_zero (d : ℕ) :
    PrincipalisationFieldsCharZeroDimAtMost.{u} d ↔
      ∀ (k : Type u) [Field k] [CharP k 0] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
        ResolutionHypotheses d f →
          ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
            ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
              PrincipalisationConclusion I J π U := by
  constructor
  · intro H k _ _ X f hf
    have : CharZero k := CharP.charP_to_charZero k
    exact H k X f hf
  · intro H k _ _ X f hf
    have : CharP k 0 := CharP.ofCharZero k
    exact H k X f hf

private theorem charZero_not_isIso_of_principalisationConclusion {X W : Scheme.{u}}
    {I J : X.IdealSheafData} {π : W ⟶ X} {U : X.Opens} (h : PrincipalisationConclusion I J π U)
    (hX : ¬ IsRegularScheme X) : ¬ IsIso π := by
  intro hπ
  exact hX fun x =>
    haveI := h.2.2.2.1 ((inv π) x)
    IsRegularLocalRing.of_ringEquiv (asIso ((inv π).stalkMap x)).commRingCatIsoToRingEquiv

theorem axes_principalisation_nonvacuous_charZero (k : Type u) [Field k] [CharZero k] :
    ResolutionHypotheses 1 (axesToSpec k) ∧
      IsNonzeroAtGenericPoints (⊤ : (axes k).IdealSheafData) ∧
      ∀ (J : (axes k).IdealSheafData) (W : Scheme.{u}) (π : W ⟶ axes k) (U : (axes k).Opens),
        PrincipalisationConclusion ⊤ J π U → ¬ IsIso π :=
  ⟨axes_resolutionHypotheses k, isNonzeroAtGenericPoints_top _,
    fun _ _ _ _ h => charZero_not_isIso_of_principalisationConclusion h (axes_not_isRegularScheme k)⟩

def EquivariantPrincipalisationFieldsCharZeroDimAtMost (d : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
    ResolutionHypotheses d f →
      ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
        ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          PrincipalisationConclusion I J π U ∧ EquivarianceConclusion f I J π

def EquivariantPrincipalisationAllFieldsCharZero : Prop :=
  ∀ d : ℕ, EquivariantPrincipalisationFieldsCharZeroDimAtMost.{u} d

theorem principalisationFieldsCharZeroDimAtMost_of_equivariant {d : ℕ}
    (H : EquivariantPrincipalisationFieldsCharZeroDimAtMost.{u} d) :
    PrincipalisationFieldsCharZeroDimAtMost.{u} d := by
  intro k _ _ X f hf I hI
  obtain ⟨J, W, π, U, h, -⟩ := H k X f hf I hI
  exact ⟨J, W, π, U, h⟩

theorem resolutionAllFieldsCharZero_of_equivariant
    (H : EquivariantPrincipalisationAllFieldsCharZero.{u}) : ResolutionAllFieldsCharZero.{u} :=
  resolutionAllFieldsCharZero_of_principalisation fun d =>
    principalisationFieldsCharZeroDimAtMost_of_equivariant (H d)

theorem equivariantPrincipalisationFieldsCharZeroDimAtMost_iff_charP_zero (d : ℕ) :
    EquivariantPrincipalisationFieldsCharZeroDimAtMost.{u} d ↔
      ∀ (k : Type u) [Field k] [CharP k 0] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
        ResolutionHypotheses d f →
          ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
            ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
              PrincipalisationConclusion I J π U ∧ EquivarianceConclusion f I J π := by
  constructor
  · intro H k _ _ X f hf
    have : CharZero k := CharP.charP_to_charZero k
    exact H k X f hf
  · intro H k _ _ X f hf
    have : CharP k 0 := CharP.ofCharZero k
    exact H k X f hf

theorem equivarianceSwap_not_equivarianceConclusion_charZero (k : Type u) [Field k] [CharZero k]
    {W : Scheme.{u}} (π : W ⟶ Spec (CommRingCat.of (k × k))) :
    ¬ EquivarianceConclusion (equivarianceSwapStructure k) ⊤ (equivarianceSwapIdeal k) π :=
  equivarianceSwap_not_equivarianceConclusion k π

def RationalsInGlobalSections (X : Scheme.{u}) : Prop :=
  ∀ n : ℕ, n ≠ 0 → IsUnit (n : Γ(X, ⊤))

theorem rationalsInGlobalSections_iff (X : Scheme.{u}) :
    RationalsInGlobalSections X ↔ Nonempty (ℚ →+* Γ(X, ⊤)) := by
  constructor
  · intro h
    refine ⟨IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := Int.castRingHom Γ(X, ⊤)) ?_⟩
    intro y
    have hy : (y : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    have hn : (y : ℤ).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hy
    rw [eq_intCast]
    rcases Int.natAbs_eq (y : ℤ) with e | e
    · rw [e, Int.cast_natCast]
      exact h _ hn
    · rw [e, Int.cast_neg, Int.cast_natCast]
      exact (h _ hn).neg
  · rintro ⟨φ⟩ n hn
    rw [← map_natCast φ n]
    exact (Nat.cast_ne_zero.2 hn : (n : ℚ) ≠ 0).isUnit.map φ

theorem rationalsInGlobalSections_of_field {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (f : X ⟶ Spec (CommRingCat.of k)) : RationalsInGlobalSections X := by
  intro n hn
  have h1 : IsUnit (n : k) := (Nat.cast_ne_zero.2 hn).isUnit
  have h2 := h1.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  rw [map_natCast] at h2
  have h3 := h2.map f.appTop.hom
  rwa [map_natCast] at h3

def ResolutionExcellentRationalDimAtMost (d : ℕ) : Prop :=
  ∀ X : Scheme.{u}, ExcellentHypotheses d X → RationalsInGlobalSections X →
    ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      ResolutionConclusion J π U

def ResolutionExcellentRational : Prop :=
  ∀ d : ℕ, ResolutionExcellentRationalDimAtMost.{u} d

def PrincipalisationExcellentRationalDimAtMost (d : ℕ) : Prop :=
  ∀ X : Scheme.{u}, ExcellentHypotheses d X → RationalsInGlobalSections X →
    ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
        PrincipalisationConclusion I J π U

def PrincipalisationExcellentRational : Prop :=
  ∀ d : ℕ, PrincipalisationExcellentRationalDimAtMost.{u} d

theorem resolutionExcellentRationalDimAtMost_of_principalisation {d : ℕ}
    (H : PrincipalisationExcellentRationalDimAtMost.{u} d) :
    ResolutionExcellentRationalDimAtMost.{u} d := by
  intro X hX hQ
  obtain ⟨J, W, π, U, h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    H X hX hQ ⊤ (isNonzeroAtGenericPoints_top X)
  have hsupp : ∀ x : X, x ∉ ((⊤ : X.IdealSheafData).support : Set X) := by
    intro x hx
    rw [Scheme.IdealSheafData.support_top] at hx
    exact absurd hx (by simp)
  have hU : ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) := fun x => by
    rw [h6 x]
    exact ⟨fun h => h.1, fun h => ⟨h, hsupp x⟩⟩
  have : IsReduced X := hX.2.1
  refine ⟨J, W, π, U, h1, ?_, h4, h3, principalisation_dense_of_regular U fun x hx => (hU x).2 hx,
    h5, hU, h7⟩
  intro x hx hreg
  exact h2 hx ((hU x).2 hreg)

theorem resolutionExcellentRational_of_principalisation
    (H : PrincipalisationExcellentRational.{u}) : ResolutionExcellentRational.{u} :=
  fun d => resolutionExcellentRationalDimAtMost_of_principalisation (H d)

theorem resolutionFieldsCharZeroDimAtMost_of_excellent {d : ℕ}
    (H : ResolutionExcellentRationalDimAtMost.{u} d)
    (hexc : ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)), ResolutionHypotheses d f → IsExcellentScheme X) :
    ResolutionFieldsCharZeroDimAtMost.{u} d := by
  intro k _ _ X f hf
  have hqc : QuasiCompact f := hf.2.2.2.1
  have hX : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact H X ⟨hX, hf.1, hexc k X f hf, hf.2.2.2.2⟩ (rationalsInGlobalSections_of_field f)

theorem resolutionAllFieldsCharZero_of_excellent (H : ResolutionExcellentRational.{u})
    (hexc : ∀ (d : ℕ) (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)), ResolutionHypotheses d f → IsExcellentScheme X) :
    ResolutionAllFieldsCharZero.{u} :=
  fun d => resolutionFieldsCharZeroDimAtMost_of_excellent (H d) (hexc d)

private theorem charZero_excellentHypotheses_of_field {d : ℕ} {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} (hf : ResolutionHypotheses d f)
    (hX : IsExcellentScheme X) : ExcellentHypotheses d X ∧ RationalsInGlobalSections X := by
  have hqc : QuasiCompact f := hf.2.2.2.1
  have hc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact ⟨⟨hc, hf.1, hX, hf.2.2.2.2⟩, rationalsInGlobalSections_of_field f⟩

theorem principalisationFieldsCharZeroDimAtMost_of_excellent {d : ℕ}
    (H : PrincipalisationExcellentRationalDimAtMost.{u} d)
    (hexc : ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)), ResolutionHypotheses d f → IsExcellentScheme X) :
    PrincipalisationFieldsCharZeroDimAtMost.{u} d := by
  intro k _ _ X f hf I hI
  obtain ⟨hX, hQ⟩ := charZero_excellentHypotheses_of_field hf (hexc k X f hf)
  exact H X hX hQ I hI

theorem principalisationAllFieldsCharZero_of_excellent (H : PrincipalisationExcellentRational.{u})
    (hexc : ∀ (d : ℕ) (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)), ResolutionHypotheses d f → IsExcellentScheme X) :
    PrincipalisationAllFieldsCharZero.{u} :=
  fun d => principalisationFieldsCharZeroDimAtMost_of_excellent (H d) (hexc d)

def EquivariantPrincipalisationExcellentRationalDimAtMost (d : ℕ) : Prop :=
  ∀ X : Scheme.{u}, ExcellentHypotheses d X → RationalsInGlobalSections X →
    ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
        PrincipalisationConclusion I J π U ∧ ExcellentEquivarianceConclusion I J π

def EquivariantPrincipalisationExcellentRational : Prop :=
  ∀ d : ℕ, EquivariantPrincipalisationExcellentRationalDimAtMost.{u} d

theorem principalisationExcellentRationalDimAtMost_of_equivariant {d : ℕ}
    (H : EquivariantPrincipalisationExcellentRationalDimAtMost.{u} d) :
    PrincipalisationExcellentRationalDimAtMost.{u} d := by
  intro X hX hQ I hI
  obtain ⟨J, W, π, U, h, -⟩ := H X hX hQ I hI
  exact ⟨J, W, π, U, h⟩

theorem principalisationExcellentRational_of_equivariant
    (H : EquivariantPrincipalisationExcellentRational.{u}) :
    PrincipalisationExcellentRational.{u} :=
  fun d => principalisationExcellentRationalDimAtMost_of_equivariant (H d)

theorem resolutionExcellentRational_of_equivariant
    (H : EquivariantPrincipalisationExcellentRational.{u}) : ResolutionExcellentRational.{u} :=
  resolutionExcellentRational_of_principalisation (principalisationExcellentRational_of_equivariant H)

theorem equivariantPrincipalisationFieldsCharZeroDimAtMost_of_excellent {d : ℕ}
    (H : EquivariantPrincipalisationExcellentRationalDimAtMost.{u} d)
    (hexc : ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)), ResolutionHypotheses d f → IsExcellentScheme X) :
    EquivariantPrincipalisationFieldsCharZeroDimAtMost.{u} d := by
  intro k _ _ X f hf I hI
  obtain ⟨hX, hQ⟩ := charZero_excellentHypotheses_of_field hf (hexc k X f hf)
  obtain ⟨J, W, π, U, h, he⟩ := H X hX hQ I hI
  exact ⟨J, W, π, U, h, he.toEquivarianceConclusion f⟩

theorem equivariantPrincipalisationAllFieldsCharZero_of_excellent
    (H : EquivariantPrincipalisationExcellentRational.{u})
    (hexc : ∀ (d : ℕ) (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)), ResolutionHypotheses d f → IsExcellentScheme X) :
    EquivariantPrincipalisationAllFieldsCharZero.{u} :=
  fun d => equivariantPrincipalisationFieldsCharZeroDimAtMost_of_excellent (H d) (hexc d)

end LargeCharacteristic
