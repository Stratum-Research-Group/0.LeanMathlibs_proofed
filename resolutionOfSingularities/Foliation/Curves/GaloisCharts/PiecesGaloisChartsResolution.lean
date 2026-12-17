import Foliation.Curves.GaloisCharts.ChartsAndBridges
import Foliation.Statement.EquivariantResolutionHypothesis

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

section Defs

variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]

def IsLocalRingOfPiece (A O : Subalgebra k K) : Prop :=
  ∃ P : Ideal A, P.IsPrime ∧ (O : Set K) = localizationSet k A P

def HasFractionField (A : Subalgebra k K) : Prop :=
  ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b

def IsClosedPointLocalRing (O : Subalgebra k K) : Prop :=
  ∃ A : Subalgebra k K, A.FG ∧ HasFractionField k A ∧ ∃ P : Ideal A, P.IsMaximal ∧ (O : Set K) = localizationSet k A P

noncomputable def awaySubalgebra (E : Subalgebra k K) (h : K) : Subalgebra k K :=
  Algebra.adjoin k (insert h⁻¹ (E : Set K))

variable {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

def comapBaseField (K : Type u) [Field K] [Algebra k K] {L : Type u} [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (O : Subalgebra k L) : Subalgebra k K :=
  O.comap (IsScalarTower.toAlgHom k K L)

def integralClosureIn (A : Subalgebra k K) (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] :
    Subalgebra k L :=
  (integralClosure A L).restrictScalars k

def IsChartDerivation (D : Derivation k K K) (l : K) (g : L) (δ : Derivation k L L) : Prop :=
  ∀ a : K, δ (algebraMap K L a) = g⁻¹ * algebraMap K L (l * D a)

end Defs

section Pieces

variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]

def IsDeltaEquationPiece (D : Derivation k K K) {sW sX : ℕ} (AW : Fin sW → Subalgebra k K) (AX : Fin sX → Subalgebra k K)
    (m : ℕ) (A : Subalgebra k K) (G l : K) : Prop :=
  A.FG ∧ HasFractionField k A ∧ IsIntegrallyClosed A ∧
  (∀ O, IsLocalRingOfPiece k A O → IsLocalRingOfModel k AW O) ∧
  (∀ O, IsLocalRingOfPiece k A O → IsLocalEquationOfDelta k D AW AX m O G) ∧
  l ≠ 0 ∧
  (∀ O, IsLocalRingOfPiece k A O → ∀ OX, IsLocalRingOfModel k AX OX → RingDominates (OX : Set K) (O : Set K) →
    IsLocalGeneratorAt k D OX l)

def IsPartialResolutionSetup (D : Derivation k K K) {sW sX : ℕ} (AW : Fin sW → Subalgebra k K) (AX : Fin sX → Subalgebra k K)
    (m : ℕ) : Prop :=
  IsCompleteModel k AX ∧ IsSmoothModel k AX ∧
  IsCompleteModel k AW ∧ IsNormalModel k AW ∧ ModelDominates k AW AX ∧ IsIsoOverLogCanonicalLocus k D AW AX ∧
  IsQCartierDelta k D AW AX m ∧ IsValuativelyLogCanonical k D AW AX m

variable {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

def IsGaloisChart (A : Subalgebra k K) (m : ℕ) (G : K) (g ζ : L) (Dt : Subalgebra k L) : Prop :=
  FiniteDimensional K L ∧ IsGalois K L ∧ 0 < m ∧ g ^ m = algebraMap K L G ∧ IsPrimitiveRoot ζ m ∧
  IntermediateField.adjoin K {g, ζ} = ⊤ ∧ Dt = integralClosureIn k A L

end Pieces

def ExistsFiniteEquationPieceCover : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K) (sW : ℕ) (AW : Fin sW → Subalgebra k K) (m : ℕ),
    IsPartialResolutionSetup k D AW AX m →
  ∃ (T : ℕ) (A : Fin T → Subalgebra k K) (G l : Fin T → K),
    0 < T ∧ (∀ t, IsDeltaEquationPiece k D AW AX m (A t) (G t) (l t)) ∧
    ∀ O, IsLocalRingOfModel k AW O → ∃ t, IsLocalRingOfPiece k (A t) O

def IntegralClosureGaloisProperties : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L]
    (A : Subalgebra k K), A.FG → HasFractionField k A → IsIntegrallyClosed A →
    (integralClosureIn k A L).FG ∧ HasFractionField k (integralClosureIn k A L) ∧ IsIntegrallyClosed (integralClosureIn k A L) ∧
    (∀ σ : L ≃ₐ[K] L, (integralClosureIn k A L).map (σ.restrictScalars k).toAlgHom = integralClosureIn k A L) ∧
    comapBaseField k K (integralClosureIn k A L) = A

def ChartDerivationPreservesIntegralClosure : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] (D : Derivation k K K), D ≠ 0 →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K) (sW : ℕ) (AW : Fin sW → Subalgebra k K) (m : ℕ),
    IsPartialResolutionSetup k D AW AX m → 0 < m →
  ∀ (A : Subalgebra k K) (G l : K), IsDeltaEquationPiece k D AW AX m A G l →
  ∀ (g ζ : L), IsGaloisChart k A m G g ζ (integralClosureIn k A L) →
  ∀ δ : Derivation k L L, IsChartDerivation k D l g δ →
    ∀ x ∈ integralClosureIn k A L, δ x ∈ integralClosureIn k A L

def IntegralClosureEtaleWhereEquationUnit : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L]
    (A : Subalgebra k K), A.FG → HasFractionField k A → IsIntegrallyClosed A →
  ∀ (m : ℕ) (G : K) (g ζ : L), IsGaloisChart k A m G g ζ (integralClosureIn k A L) →
  ∀ P : Ideal A, P.IsPrime → G ∈ localizationSet k A P → G⁻¹ ∈ localizationSet k A P →
    ∃ f : A, f ∉ P ∧ (Localization.awayMap (algebraMap A (integralClosure A L)) f).Etale

noncomputable def specStructureMap (k : Type u) [Field k] {L : Type u} [Field L] [Algebra k L] (D : Subalgebra k L) :
    Spec (.of D) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k D))

theorem locallyOfFiniteType_specStructureMap (k : Type u) [Field k] {L : Type u} [Field L] [Algebra k L] (D : Subalgebra k L) (hD : D.FG) :
    LocallyOfFiniteType (specStructureMap k D) := by
  have : Algebra.FiniteType k D := (Subalgebra.fg_iff_finiteType D).1 hD
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 this)

noncomputable def resolutionLocalRings (R : Hironaka.ResolutionRule.{u}) (k : Type u) [Field k] [CharZero k]
    {L : Type u} [Field L] [Algebra k L] (D : Subalgebra k L) (hD : D.FG) : Set (Subalgebra k L) :=
  haveI := locallyOfFiniteType_specStructureMap k D hD
  let s := R k (Spec (.of D)) (specStructureMap k D)
  {O | ∃ (_ : AlgebraicGeometry.IsIntegral s.top) (e : s.top.functionField →+* L),
      haveI : Nonempty (⊤ : s.top.Opens) := ⟨⟨genericPoint s.top, trivial⟩⟩
      (∀ d : D, e (s.top.germToFunctionField ⊤ (s.topMap.appTop ((Scheme.ΓSpecIso (.of D)).inv d))) = (d : L)) ∧
      ∃ y : s.top, (O : Set L) = e '' stalkImage y}

def IsFunctorialEquivariantResolutionRule (R : Hironaka.ResolutionRule.{u}) : Prop :=
  Hironaka.IsResolutionRule R ∧ Hironaka.IsSmoothOfRelDimFunctorial R ∧ Hironaka.IsFieldFunctorial R ∧
    IsDerivationEquivariant R

theorem exists_isFunctorialEquivariantResolutionRule (h : EquivariantResolutionExists.{u}) : ∃ R : Hironaka.ResolutionRule.{u}, IsFunctorialEquivariantResolutionRule R := h

def ResolutionLocalRingsProperties : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG),
    HasFractionField k Dd → IsIntegrallyClosed Dd →
    (∀ O ∈ resolutionLocalRings R k Dd hD, Dd ≤ O) ∧
    (∀ V : ValuationSubring L, IsValuationRingOver k V → ∀ O₁ ∈ resolutionLocalRings R k Dd hD, ∀ O₂ ∈ resolutionLocalRings R k Dd hD,
        RingDominates (O₁ : Set L) (V : Set L) → RingDominates (O₂ : Set L) (V : Set L) → O₁ = O₂) ∧
    (∀ V : ValuationSubring L, IsValuationRingOver k V → (Dd : Set L) ⊆ V →
        ∃ O ∈ resolutionLocalRings R k Dd hD, RingDominates (O : Set L) (V : Set L)) ∧
    (∀ O ∈ resolutionLocalRings R k Dd hD, IsRegularLocalRing O) ∧
    (∀ (P : Ideal Dd), P.IsPrime → (∃ f : Dd, f ∉ P ∧ Algebra.Smooth k (awaySubalgebra k Dd (f : L))) →
      ∀ O₀ : Subalgebra k L, (O₀ : Set L) = localizationSet k Dd P →
        O₀ ∈ resolutionLocalRings R k Dd hD ∧
        ∀ O ∈ resolutionLocalRings R k Dd hD, RingDominates (O₀ : Set L) (O : Set L) → O = O₀) ∧
    (∀ δ : Derivation k L L, (∀ a ∈ Dd, δ a ∈ Dd) → ∀ O ∈ resolutionLocalRings R k Dd hD, ∀ a ∈ O, δ a ∈ O) ∧
    (∀ σ : L ≃ₐ[k] L, Dd.map σ.toAlgHom = Dd →
        ∀ O ∈ resolutionLocalRings R k Dd hD, O.map σ.toAlgHom ∈ resolutionLocalRings R k Dd hD) ∧
    (∀ H : Subgroup (L ≃ₐ[k] L), Finite H → (∀ σ ∈ H, Dd.map σ.toAlgHom = Dd) →
      ∃ (n : ℕ) (E : Fin n → Subalgebra k L),
        (∀ q, Dd ≤ E q ∧ (E q).FG ∧ Algebra.Smooth k (E q) ∧ (∀ σ ∈ H, (E q).map σ.toAlgHom = E q) ∧
          ∀ δ : Derivation k L L, (∀ a ∈ Dd, δ a ∈ Dd) → ∀ a ∈ E q, δ a ∈ E q) ∧
        ∀ O : Subalgebra k L, O ∈ resolutionLocalRings R k Dd hD ↔ ∃ q, IsLocalRingOfPiece k (E q) O)

def ResolutionLocalRingsEtaleCompatible : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k L L' : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] [Field L'] [Algebra k L'] [Algebra L L']
    [IsScalarTower k L L'] (Dd : Subalgebra k L) (hD : Dd.FG) (Dd' : Subalgebra k L') (hD' : Dd'.FG),
    HasFractionField k Dd → HasFractionField k Dd' →
  ∀ φ : Dd →ₐ[k] Dd', (∀ a : Dd, (φ a : L') = algebraMap L L' a) → φ.toRingHom.Etale →
    (∀ O' ∈ resolutionLocalRings R k Dd' hD',
        O'.comap (IsScalarTower.toAlgHom k L L') ∈ resolutionLocalRings R k Dd hD) ∧
    (∀ O ∈ resolutionLocalRings R k Dd hD, ∀ Q : Ideal Dd', Q.IsPrime →
        (∀ a : Dd, φ a ∈ Q ↔ IsNonunitIn (O : Set L) (a : L)) →
        ∃ O' ∈ resolutionLocalRings R k Dd' hD', O'.comap (IsScalarTower.toAlgHom k L L') = O)

end Foliation.Curves.GaloisCharts
