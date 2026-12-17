import Mathlib
import Foliation.AllRanks.Global.Assembly.TopLayerStatements
import Foliation.Curves.GaloisCharts.PiecesGaloisChartsResolution
import Foliation.Statement.PrincipalizationRule
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealDefinitions

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries

universe u

namespace Foliation.AllRanks.Global.Assembly

section Defs

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def interSubfield (K : IntermediateField k E) (O : Subalgebra k E) : Subalgebra k K := O.comap K.val

def integralClosureInField (K : IntermediateField k E) (A : Subalgebra k K) (L : IntermediateField k E) : Subalgebra k E :=
  (integralClosure (mapToExtension K A) E).restrictScalars k ⊓ L.toSubalgebra

def IsKummerRadicalExtension (K L : IntermediateField k E) : Prop :=
  ∃ (t : ℕ) (h : Fin t → K) (e : Fin t → ℕ), (∀ a, 0 < e a) ∧ (∀ a, h a ≠ 0) ∧
    L = (IntermediateField.adjoin K {z : E | ∃ a, z ^ e a = ((h a : K) : E)}).restrictScalars k

def IsAbelianOverSubfield (K L : IntermediateField k E) : Prop :=
  ∀ (σ τ : E ≃ₐ[K] E), ∀ z ∈ L, σ (τ z) = τ (σ z)

def IsAutomorphismStable (K : IntermediateField k E) (O : Subalgebra k E) : Prop :=
  ∀ σ : E ≃ₐ[K] E, ∀ z ∈ O, σ z ∈ O

noncomputable def principalizedResolutionLocalRings (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u}) (k : Type u)
    [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D) :
    Set (Subalgebra k E) :=
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  let s := R k (Spec (.of D)) (Curves.GaloisCharts.specStructureMap k D)
  {O | ∃ (_ : Smooth (s.topMap ≫ Curves.GaloisCharts.specStructureMap k D)) (_ : LocallyOfFiniteType (s.topMap ≫ Curves.GaloisCharts.specStructureMap k D))
      (_ : QuasiCompact (s.topMap ≫ Curves.GaloisCharts.specStructureMap k D))
      (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {(Scheme.ΓSpecIso (.of D)).inv f})).comap s.topMap)),
      let t := P k s.top (s.topMap ≫ Curves.GaloisCharts.specStructureMap k D) _ hI
      ∃ (_ : AlgebraicGeometry.IsIntegral t.seq.top) (e : t.seq.top.functionField →+* E),
        haveI : Nonempty (⊤ : t.seq.top.Opens) := ⟨⟨genericPoint t.seq.top, trivial⟩⟩
        (∀ d : D, e (t.seq.top.germToFunctionField ⊤
          ((t.seq.topMap ≫ s.topMap).appTop ((Scheme.ΓSpecIso (.of D)).inv d))) = (d : E)) ∧
        ∃ y : t.seq.top, (O : Set E) = e '' Curves.GaloisCharts.stalkImage y}

def KummerChartsCompatible (K : IntermediateField k E) (A : Subalgebra k K) (L : IntermediateField k E) (A' : Subalgebra k K)
    (L' : IntermediateField k E) : Prop :=
  ∀ R ∈ spec A, R ∈ spec A' →
    ∃ (hle : integralClosureInField K R L ≤ integralClosureInField K R (L ⊔ L')) (hle' : integralClosureInField K R L' ≤ integralClosureInField K R (L ⊔ L')),
      (Subalgebra.inclusion hle).toRingHom.Etale ∧ (Subalgebra.inclusion hle').toRingHom.Etale

end Defs

section Props

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def CompleteSmoothModelHypotheses (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) {sX : ℕ}
    (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K) : Prop :=
  (∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) ∧ IsCompleteModel k AX ∧ IsSmoothModel k AX ∧
    (∀ j, Algebra.Smooth k (AX j)) ∧ IsCoherentIdeal (spaceOfAffineCharts AX) π ∧ (∀ R ∈ spaceOfAffineCharts AX, (1 : K) ∈ π R → IsFreeStronglyGoodAtSubring F R)

def IsGoodKummerChart (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) {sX s1 : ℕ}
    (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K) (A1 : Fin s1 → Subalgebra k K) (A : Subalgebra k K) (f : K)
    (L : IntermediateField k E) : Prop :=
  IsAffineChart A ∧ spec A ⊆ spaceOfAffineCharts A1 ∧ f ∈ A ∧ f ≠ 0 ∧ (∀ R ∈ spec A, pullback (spaceOfAffineCharts AX) π R = spanIn R {f}) ∧
  K ≤ L ∧ IsKummerRadicalExtension K L ∧ IsAbelianOverSubfield K L ∧
  ∃ _ : ((f : K) : E) ∈ integralClosureInField K A L,
    IsIntegrallyClosed (integralClosureInField K A L) ∧ (integralClosureInField K A L).FG ∧
    (∀ P : Ideal (mapToExtension K A), P.IsPrime → (∀ a : mapToExtension K A, (a : E) = ((f : K) : E) → a ∉ P) →
      ∃ g : mapToExtension K A, g ∉ P ∧ ∃ hle : mapToExtension K A ≤ integralClosureInField K A L,
        (Localization.awayMap (Subalgebra.inclusion hle).toRingHom g).Etale) ∧
    InvariantIdeals.IsFoliationGood K F (integralClosureInField K A L) {((f : K) : E)}

def ExistsCompatibleGoodKummerCharts : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (sX : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K),
    CompleteSmoothModelHypotheses K F AX π →
  ∃ (s1 : ℕ) (A1 : Fin s1 → Subalgebra k K),
    IsCompleteModel k A1 ∧ IsNormalModel k A1 ∧ ModelDominates k A1 AX ∧ IsIsoOffVanishingLocus π A1 AX ∧
    (∀ R ∈ spaceOfAffineCharts A1, ∃ g : K, g ≠ 0 ∧ pullback (spaceOfAffineCharts AX) π R = spanIn R {g}) ∧
    ∃ (nc : ℕ) (A : Fin nc → Subalgebra k K) (f : Fin nc → K) (L : Fin nc → IntermediateField k E),
      (∀ c, IsGoodKummerChart K F AX π A1 (A c) (f c) (L c)) ∧
      (∀ c c', KummerChartsCompatible K (A c) (L c) (A c') (L c')) ∧
      ∀ R ∈ spaceOfAffineCharts A1, ∃ c, R ∈ spec (A c)

def PrincipalizedResolutionProperties : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E),
    Algebra.IsAlgebraic K E →
  ∀ (D : Subalgebra k E) (hD : D.FG), IsIntegrallyClosed D → IsAutomorphismStable K D →
  ∀ f : D, f ≠ 0 → (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f) →
    (∀ O ∈ principalizedResolutionLocalRings R P k D hD f, D ≤ O) ∧
    (∀ O ∈ principalizedResolutionLocalRings R P k D hD f, ∀ z ∈ O, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z = a / b) ∧
    (∀ V : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ V) →
      ∀ O₁ ∈ principalizedResolutionLocalRings R P k D hD f, ∀ O₂ ∈ principalizedResolutionLocalRings R P k D hD f,
        RingDominates (O₁ : Set E) (V : Set E) → RingDominates (O₂ : Set E) (V : Set E) → O₁ = O₂) ∧
    (∀ V : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ V) → (D : Set E) ⊆ V →
      ∃ O ∈ principalizedResolutionLocalRings R P k D hD f, RingDominates (O : Set E) (V : Set E)) ∧
    (∀ O ∈ principalizedResolutionLocalRings R P k D hD f, IsRegularLocalRing O) ∧
    (∀ Pr : Ideal D, Pr.IsPrime → f ∉ Pr → (∃ g : D, g ∉ Pr ∧ Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k D (g : E))) →
      ∀ O₀ : Subalgebra k E, (O₀ : Set E) = localizationSet k D Pr →
        O₀ ∈ principalizedResolutionLocalRings R P k D hD f ∧
        ∀ O ∈ principalizedResolutionLocalRings R P k D hD f, RingDominates (O₀ : Set E) (O : Set E) → O = O₀) ∧
    (∀ δ : Derivation k E E, (∀ a ∈ D, δ a ∈ D) → (∃ u ∈ D, δ (f : E) = u * f) →
      ∀ O ∈ principalizedResolutionLocalRings R P k D hD f, ∀ a ∈ O, δ a ∈ O) ∧
    (∀ σ : E ≃ₐ[k] E, D.map σ.toAlgHom = D → (∃ u ∈ D, σ (f : E) = u * f) →
      ∀ O ∈ principalizedResolutionLocalRings R P k D hD f, O.map σ.toAlgHom ∈ principalizedResolutionLocalRings R P k D hD f) ∧
    ∃ (n : ℕ) (Eq : Fin n → Subalgebra k E) (r : Fin n → ℕ) (x : ∀ q, Fin (r q) → Eq q),
      (∀ q, D ≤ Eq q ∧ (Eq q).FG ∧ Algebra.Smooth k (Eq q) ∧ IsAutomorphismStable K (Eq q) ∧
        ∀ δ : Derivation k E E, (∀ a ∈ D, δ a ∈ D) → (∃ u ∈ D, δ (f : E) = u * f) →
          (∀ a ∈ Eq q, δ a ∈ Eq q) ∧ ∀ l, ∃ b ∈ Eq q, δ (x q l : E) = b * x q l) ∧
      (∀ O : Subalgebra k E, O ∈ principalizedResolutionLocalRings R P k D hD f ↔ ∃ q, Curves.GaloisCharts.IsLocalRingOfPiece k (Eq q) O) ∧
      ∀ q, (∀ Q : Ideal (Eq q), Q.IsPrime →
          ((∃ a ∈ Q, (a : E) = (f : E)) ↔ ∃ l, x q l ∈ Q)) ∧
        (∀ p : Ideal (Eq q), p.IsMaximal → IsSncAt (x q) p) ∧
        ∀ σ : E ≃ₐ[K] E, ∀ l, ∃ w : Eq q, IsUnit w ∧ σ (x q l : E) = w * x q l

def FreeStronglyGoodTangentModule : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)), (∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) →
  ∀ (L : IntermediateField k E), K ≤ L →
  ∀ (D : Subalgebra k E) (hD : D.FG), IsIntegrallyClosed D → D ≤ L.toSubalgebra →
    (∀ z ∈ L, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z = a / b) → IsAutomorphismStable K D →
  ∀ f : D, f ≠ 0 → (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f) →
    (∀ Pr : Ideal D, Pr.IsPrime → f ∉ Pr → ∃ g : D, g ∉ Pr ∧ Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k D (g : E))) →
    InvariantIdeals.IsFoliationGood K F D {(f : E)} →
    (∀ (p : Ideal D) [p.IsMaximal], f ∉ p → IsStronglyGood (localizeDerivationModule (logFoliationOn K F D (Fin.elim0 : Fin 0 → D)) p)) →
  ∀ (Bq : Subalgebra k E) (r : ℕ) (x : Fin r → Bq), D ≤ Bq → Bq.FG → Algebra.Smooth k Bq →
    (∀ O, Curves.GaloisCharts.IsLocalRingOfPiece k Bq O → O ∈ principalizedResolutionLocalRings R P k D hD f) →
    (∀ Q : Ideal Bq, Q.IsPrime → ((∃ a ∈ Q, (a : E) = (f : E)) ↔ ∃ l, x l ∈ Q)) →
    (∀ p : Ideal Bq, p.IsMaximal → IsSncAt x p) →
    Nonempty (Module.Basis (Fin (Module.finrank K F)) Bq (logFoliationOn K F Bq x)) ∧
      ∀ (p : Ideal Bq) [p.IsMaximal], IsStronglyGood (localizeDerivationModule (logFoliationOn K F Bq x) p)

def KummerDescendedPieceProperties : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K L : IntermediateField k E), Algebra.IsAlgebraic K E → K ≤ L → IsKummerRadicalExtension K L →
  ∀ B : Subalgebra k E, B.FG → B ≤ L.toSubalgebra → (∀ z ∈ L, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b) →
    IsAutomorphismStable K B →
    (interSubfield K B).FG ∧ Curves.GaloisCharts.HasFractionField k (interSubfield K B) ∧
    ∀ Rr : Subalgebra k K, Curves.GaloisCharts.IsLocalRingOfPiece k (interSubfield K B) Rr ↔
      ∃ O, Curves.GaloisCharts.IsLocalRingOfPiece k B O ∧ Rr = interSubfield K O

def KummerQuotientModelComplete : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K)
    (π : IdealSheaf k K) (A1 : Fin s1 → Subalgebra k K) (A : Subalgebra k K) (f : K) (L : IntermediateField k E),
    IsGoodKummerChart K F AX π A1 A f L →
  ∀ (hD : (integralClosureInField K A L).FG) (hf : ((f : K) : E) ∈ integralClosureInField K A L),
  ∀ V : ValuationSubring K, IsValuationRingOver k V → (A : Set K) ⊆ V →
    ∃ O ∈ principalizedResolutionLocalRings R P k (integralClosureInField K A L) hD ⟨_, hf⟩, RingDominates (interSubfield K O : Set K) (V : Set K)

def KummerQuotientModelSeparated : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (A1 : Fin s1 → Subalgebra k K), CompleteSmoothModelHypotheses K F AX π → IsCompleteModel k A1 → ModelDominates k A1 AX →
  ∀ (A : Subalgebra k K) (f : K) (L : IntermediateField k E), IsGoodKummerChart K F AX π A1 A f L →
  ∀ (A' : Subalgebra k K) (f' : K) (L' : IntermediateField k E), IsGoodKummerChart K F AX π A1 A' f' L' →
    KummerChartsCompatible K A L A' L' →
  ∀ (hD : (integralClosureInField K A L).FG) (hf : ((f : K) : E) ∈ integralClosureInField K A L)
    (hD' : (integralClosureInField K A' L').FG) (hf' : ((f' : K) : E) ∈ integralClosureInField K A' L'),
  ∀ O ∈ principalizedResolutionLocalRings R P k (integralClosureInField K A L) hD ⟨_, hf⟩, ∀ O' ∈ principalizedResolutionLocalRings R P k (integralClosureInField K A' L') hD' ⟨_, hf'⟩,
  ∀ V : ValuationSubring K, IsValuationRingOver k V →
    RingDominates (interSubfield K O : Set K) (V : Set K) → RingDominates (interSubfield K O' : Set K) (V : Set K) →
    interSubfield K O = interSubfield K O'

def KummerQuotientModelDominates : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K)
    (π : IdealSheaf k K) (A1 : Fin s1 → Subalgebra k K) (A : Subalgebra k K) (f : K) (L : IntermediateField k E),
    IsGoodKummerChart K F AX π A1 A f L →
  ∀ (hD : (integralClosureInField K A L).FG) (hf : ((f : K) : E) ∈ integralClosureInField K A L),
  ∀ O ∈ principalizedResolutionLocalRings R P k (integralClosureInField K A L) hD ⟨_, hf⟩,
    ∃ Rr : Subalgebra k K, IsLocalRingOfModel k A1 Rr ∧ RingDominates (Rr : Set K) (interSubfield K O : Set K)

def KummerQuotientModelIsoOffZ : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (A1 : Fin s1 → Subalgebra k K), CompleteSmoothModelHypotheses K F AX π → IsIsoOffVanishingLocus π A1 AX →
  ∀ (A : Subalgebra k K) (f : K) (L : IntermediateField k E), IsGoodKummerChart K F AX π A1 A f L →
  ∀ (hD : (integralClosureInField K A L).FG) (hf : ((f : K) : E) ∈ integralClosureInField K A L),
    (∀ OX : Subalgebra k K, IsLocalRingOfModel k AX OX → (1 : K) ∈ π OX → OX ∈ spec A →
      ∃ O ∈ principalizedResolutionLocalRings R P k (integralClosureInField K A L) hD ⟨_, hf⟩, interSubfield K O = OX) ∧
    (∀ O ∈ principalizedResolutionLocalRings R P k (integralClosureInField K A L) hD ⟨_, hf⟩, ∀ OX : Subalgebra k K, IsLocalRingOfModel k AX OX →
      (1 : K) ∈ π OX → RingDominates (OX : Set K) (interSubfield K O : Set K) → interSubfield K O = OX)

def KummerPieceIsAbelianQuotient : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K L : IntermediateField k E), Algebra.IsAlgebraic K E → K ≤ L → IsKummerRadicalExtension K L → IsAbelianOverSubfield K L →
  ∀ (F : Submodule K (Derivation k K K)),
  ∀ B : Subalgebra k E, B.FG → B ≤ L.toSubalgebra → (∀ z ∈ L, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b) →
    IsAutomorphismStable K B →
  ∃ (Γ : Type u) (_ : CommGroup Γ) (_ : Finite Γ) (_ : MulSemiringAction Γ B) (_ : SMulCommClass Γ k B)
    (ψ : interSubfield K B →+* FixedPoints.subring B Γ),
    Function.Bijective ψ ∧
    (∀ a : interSubfield K B, (((ψ a : FixedPoints.subring B Γ) : B) : E) = ((a : K) : E)) ∧
    (∀ g : Γ, ∃ σ : E ≃ₐ[K] E, ∀ b : B, ((g • b : B) : E) = σ (b : E)) ∧
    letI := specFunctionFieldAlgebra B
    letI := specFunctionFieldKAlgebra k B
    ∃ κ : K →+* (Spec (.of B)).functionField,
      (∀ a : interSubfield K B, κ (a : K) = algebraMap B (Spec (.of B)).functionField ((ψ a : FixedPoints.subring B Γ) : B)) ∧
      ∀ (r : ℕ) (x : Fin r → B), logFoliationOnChart κ F x = logFoliationOn K F B x

def StronglyGoodOffBoundaryOnKummerChart : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (A1 : Fin s1 → Subalgebra k K), CompleteSmoothModelHypotheses K F AX π → ModelDominates k A1 AX → IsIsoOffVanishingLocus π A1 AX →
  ∀ (A : Subalgebra k K) (f : K) (L : IntermediateField k E), IsGoodKummerChart K F AX π A1 A f L →
  ∀ (hf : ((f : K) : E) ∈ integralClosureInField K A L) (p : Ideal (integralClosureInField K A L)) [p.IsMaximal],
    (⟨_, hf⟩ : integralClosureInField K A L) ∉ p →
    IsStronglyGood (localizeDerivationModule (logFoliationOn K F (integralClosureInField K A L) (Fin.elim0 : Fin 0 → integralClosureInField K A L)) p)

def ChartSubstepsImplyAbelianOrbifoldCharts : Prop :=
  ExistsGoodPrincipalizationRule.{u} → ExistsCompatibleGoodKummerCharts.{u} → PrincipalizedResolutionProperties.{u} → FreeStronglyGoodTangentModule.{u} → KummerDescendedPieceProperties.{u} →
    KummerQuotientModelComplete.{u} → KummerQuotientModelSeparated.{u} → KummerQuotientModelDominates.{u} → KummerQuotientModelIsoOffZ.{u} → KummerPieceIsAbelianQuotient.{u} → StronglyGoodOffBoundaryOnKummerChart.{u} →
    AbelianOrbifoldChartsExistInAlgClosed.{u}

end Props

section TrivialExtensionCases

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isKummerRadicalExtension_self (K : IntermediateField k E) : IsKummerRadicalExtension K K := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
  have h : {z : E | ∃ a : Fin 0, z ^ (Fin.elim0 a : ℕ) = (((Fin.elim0 a : K) : K) : E)} = ∅ := by
    ext z; simp
  rw [h, IntermediateField.adjoin_empty, IntermediateField.restrictScalars_bot_eq_self]

theorem integralClosureInField_eq_normalizationIn (K : IntermediateField k E) (A : Subalgebra k K) (L : IntermediateField k E) :
    integralClosureInField K A L = InvariantIdeals.normalizationIn (mapToExtension K A) L := rfl

theorem isAbelianOverSubfield_self (K : IntermediateField k E) : IsAbelianOverSubfield K K := by
  intro σ τ z hz
  have hσ : σ z = z := σ.commutes (⟨z, hz⟩ : K)
  have hτ : τ z = z := τ.commutes (⟨z, hz⟩ : K)
  rw [hτ, hσ, hτ]

theorem isAutomorphismStable_top (K : IntermediateField k E) : IsAutomorphismStable K (⊤ : Subalgebra k E) :=
  fun _ _ _ => Algebra.mem_top

end TrivialExtensionCases

end Foliation.AllRanks.Global.Assembly
