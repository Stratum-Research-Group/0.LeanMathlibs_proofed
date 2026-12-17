import LargeCharacteristic.StatementEquivariant

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace LargeCharacteristic

def IsGRing (R : Type u) [CommRing R] : Prop :=
  ∀ (x : Ideal R) [x.IsPrime] (P : Ideal (Localization.AtPrime x)) [P.IsPrime]
    (L : Type u) [Field L] [Algebra (Localization.AtPrime x) L] [Algebra P.ResidueField L]
    [IsScalarTower (Localization.AtPrime x) P.ResidueField L]
    [FiniteDimensional P.ResidueField L],
    IsRegularRing (TensorProduct (Localization.AtPrime x)
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime x))
        (Localization.AtPrime x)) L)

def IsJTwoRing (R : Type u) [CommRing R] : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.FiniteType R B],
    IsOpen {z : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime z.asIdeal)}

def IsCatenaryRing (B : Type u) [CommRing B] : Prop :=
  ∀ s t : LTSeries (PrimeSpectrum B), s.head = t.head → s.last = t.last →
    (∀ i : Fin s.length, s i.castSucc ⋖ s i.succ) →
    (∀ i : Fin t.length, t i.castSucc ⋖ t i.succ) → s.length = t.length

def IsUniversallyCatenaryRing (R : Type u) [CommRing R] : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.FiniteType R B], IsCatenaryRing B

def IsExcellentRing (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ IsGRing R ∧ IsJTwoRing R ∧ IsUniversallyCatenaryRing R

def IsExcellentScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ IsExcellentRing Γ(X, V)

def ExcellentHypotheses (d : ℕ) (X : Scheme.{u}) : Prop :=
  CompactSpace X ∧ IsReduced X ∧ IsExcellentScheme X ∧ topologicalKrullDim X ≤ (d : WithBot ℕ∞)

def ResolutionExcellentCharDimAtMost (p d : ℕ) : Prop :=
  p.Prime →
    ∀ X : Scheme.{u}, ExcellentHypotheses d X → ((p : ℕ) : Γ(X, ⊤)) = 0 →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
        ResolutionConclusion J π U

def ResolutionExcellentLargeCharacteristic : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p → ResolutionExcellentCharDimAtMost.{u} p d

def PrincipalisationExcellentCharDimAtMost (p d : ℕ) : Prop :=
  p.Prime →
    ∀ X : Scheme.{u}, ExcellentHypotheses d X → ((p : ℕ) : Γ(X, ⊤)) = 0 →
      ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
        ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          PrincipalisationConclusion I J π U

def PrincipalisationExcellentLargeCharacteristic : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p → PrincipalisationExcellentCharDimAtMost.{u} p d

theorem resolutionExcellentCharDimAtMost_of_principalisation {p d : ℕ}
    (H : PrincipalisationExcellentCharDimAtMost.{u} p d) :
    ResolutionExcellentCharDimAtMost.{u} p d := by
  intro hp X hX hpX
  obtain ⟨J, W, π, U, h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    H hp X hX hpX ⊤ (isNonzeroAtGenericPoints_top X)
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

theorem resolutionExcellentLargeCharacteristic_of_principalisation
    (H : PrincipalisationExcellentLargeCharacteristic.{u}) :
    ResolutionExcellentLargeCharacteristic.{u} := by
  intro d
  obtain ⟨p₀, hp₀⟩ := H d
  exact ⟨p₀, fun p hp hle => resolutionExcellentCharDimAtMost_of_principalisation (hp₀ p hp hle)⟩

private theorem excellentHypotheses_of_field {p d : ℕ} {k : Type u} [Field k] [CharP k p]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} (hf : ResolutionHypotheses d f)
    (hX : IsExcellentScheme X) : ExcellentHypotheses d X ∧ ((p : ℕ) : Γ(X, ⊤)) = 0 := by
  have hqc : QuasiCompact f := hf.2.2.2.1
  have hc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have h1 : ((p : ℕ) : Γ(Spec (CommRingCat.of k), ⊤)) = 0 := by
    have e : ((p : ℕ) : Γ(Spec (CommRingCat.of k), ⊤)) =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom ((p : ℕ) : k) := by
      rw [map_natCast]
    rw [e, CharP.cast_eq_zero, map_zero]
  have hp0 : ((p : ℕ) : Γ(X, ⊤)) = 0 := by
    rw [← map_natCast f.appTop.hom, h1, map_zero]
  exact ⟨⟨hc, hf.1, hX, hf.2.2.2.2⟩, hp0⟩

theorem resolutionFieldsCharDimAtMost_of_excellent {p d : ℕ}
    (H : ResolutionExcellentCharDimAtMost.{u} p d)
    (hexc : p.Prime → ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)), ResolutionHypotheses d f → IsExcellentScheme X) :
    ResolutionFieldsCharDimAtMost.{u} p d := by
  intro hp k _ _ X f hf
  obtain ⟨hX, hp0⟩ := excellentHypotheses_of_field (p := p) hf (hexc hp k X f hf)
  exact H hp X hX hp0

theorem resolutionAllFieldsLargeCharacteristic_of_excellent
    (H : ResolutionExcellentLargeCharacteristic.{u})
    (hexc : ∀ (p d : ℕ), p.Prime → ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)), ResolutionHypotheses d f → IsExcellentScheme X) :
    ResolutionAllFieldsLargeCharacteristic.{u} := by
  intro d
  obtain ⟨p₀, hp₀⟩ := H d
  exact ⟨p₀, fun p hp hle =>
    resolutionFieldsCharDimAtMost_of_excellent (hp₀ p hp hle) (hexc p d)⟩

def ExcellentEquivarianceConclusion {X W : Scheme.{u}} (I J : X.IdealSheafData) (π : W ⟶ X) :
    Prop :=
  ∀ φ : X ⟶ X, IsIso φ → inverseImageIdeal I φ = I →
    inverseImageIdeal J φ = J ∧
      ∃ φ' : W ⟶ W, φ' ≫ π = π ≫ φ ∧ IsIso φ' ∧ ∀ ψ : W ⟶ W, ψ ≫ π = π ≫ φ → ψ = φ'

theorem ExcellentEquivarianceConclusion.toEquivarianceConclusion {X W : Scheme.{u}} {k : Type u}
    [Field k] (f : X ⟶ Spec (CommRingCat.of k)) {I J : X.IdealSheafData} {π : W ⟶ X}
    (h : ExcellentEquivarianceConclusion I J π) : EquivarianceConclusion f I J π :=
  fun φ hφ _ hI => h φ hφ hI

def EquivariantPrincipalisationExcellentCharDimAtMost (p d : ℕ) : Prop :=
  p.Prime →
    ∀ X : Scheme.{u}, ExcellentHypotheses d X → ((p : ℕ) : Γ(X, ⊤)) = 0 →
      ∀ I : X.IdealSheafData, IsNonzeroAtGenericPoints I →
        ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
          PrincipalisationConclusion I J π U ∧ ExcellentEquivarianceConclusion I J π

def EquivariantPrincipalisationExcellentLargeCharacteristic : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
    EquivariantPrincipalisationExcellentCharDimAtMost.{u} p d

theorem principalisationExcellentCharDimAtMost_of_equivariant {p d : ℕ}
    (H : EquivariantPrincipalisationExcellentCharDimAtMost.{u} p d) :
    PrincipalisationExcellentCharDimAtMost.{u} p d := by
  intro hp X hX hpX I hI
  obtain ⟨J, W, π, U, h, -⟩ := H hp X hX hpX I hI
  exact ⟨J, W, π, U, h⟩

theorem principalisationExcellentLargeCharacteristic_of_equivariant
    (H : EquivariantPrincipalisationExcellentLargeCharacteristic.{u}) :
    PrincipalisationExcellentLargeCharacteristic.{u} := by
  intro d
  obtain ⟨p₀, hp₀⟩ := H d
  exact ⟨p₀, fun p hp hle => principalisationExcellentCharDimAtMost_of_equivariant (hp₀ p hp hle)⟩

theorem resolutionExcellentLargeCharacteristic_of_equivariant
    (H : EquivariantPrincipalisationExcellentLargeCharacteristic.{u}) :
    ResolutionExcellentLargeCharacteristic.{u} :=
  resolutionExcellentLargeCharacteristic_of_principalisation
    (principalisationExcellentLargeCharacteristic_of_equivariant H)

theorem equivariantPrincipalisationFieldsCharDimAtMost_of_excellent {p d : ℕ}
    (H : EquivariantPrincipalisationExcellentCharDimAtMost.{u} p d)
    (hexc : p.Prime → ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)), ResolutionHypotheses d f → IsExcellentScheme X) :
    EquivariantPrincipalisationFieldsCharDimAtMost.{u} p d := by
  intro hp k _ _ X f hf I hI
  obtain ⟨hX, hp0⟩ := excellentHypotheses_of_field (p := p) hf (hexc hp k X f hf)
  obtain ⟨J, W, π, U, h, he⟩ := H hp X hX hp0 I hI
  exact ⟨J, W, π, U, h, he.toEquivarianceConclusion f⟩

theorem equivariantPrincipalisationAllFieldsLargeCharacteristic_of_excellent
    (H : EquivariantPrincipalisationExcellentLargeCharacteristic.{u})
    (hexc : ∀ (p d : ℕ), p.Prime → ∀ (k : Type u) [Field k] [CharP k p] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)), ResolutionHypotheses d f → IsExcellentScheme X) :
    EquivariantPrincipalisationAllFieldsLargeCharacteristic.{u} := by
  intro d
  obtain ⟨p₀, hp₀⟩ := H d
  exact ⟨p₀, fun p hp hle =>
    equivariantPrincipalisationFieldsCharDimAtMost_of_excellent (hp₀ p hp hle) (hexc p d)⟩

end LargeCharacteristic
