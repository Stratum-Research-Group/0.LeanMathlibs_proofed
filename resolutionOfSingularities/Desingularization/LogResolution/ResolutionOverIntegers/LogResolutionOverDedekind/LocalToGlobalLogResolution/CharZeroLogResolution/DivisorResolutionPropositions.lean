import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrongResolution.PrincipalizationWithRadicalCenters
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Classical

noncomputable def strictTransformReduced {W X : Scheme.{u}} (π : W ⟶ X) (Z : Set X) (P : X.IdealSheafData) : W.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure (π.base ⁻¹' ((P.support : Set X) \ Z)), isClosed_closure⟩

def IsReducedPrimeDivisor {X : Scheme.{u}} (P : X.IdealSheafData) : Prop :=
  Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor P ∧ P = Scheme.IdealSheafData.vanishingIdeal P.support ∧ IsIrreducible (P.support : Set X)

def supportUnion {X : Scheme.{u}} (Ex : List X.IdealSheafData) : Set X :=
  ⋃ j : Fin Ex.length, ((Ex.get j).support : Set X)

def SncResolutionOfDivisorsInDimLe (d : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p], (∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ (d : WithBot ℕ∞)) →
    ∀ (ι : Type) [Finite ι] (B : ι → X.IdealSheafData), (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (B i)) →
    ∃ t : BlowupSequenceState X ι, IsReachableByAdmissibleBlowups p (nonSimpleNormalCrossingsLocus B []) (BlowupSequenceState.initial B []) t ∧ ∀ w, IsSimpleNormalCrossingsBoundaryAt t.M t.Ex w

def SncResolutionOfDivisorsInDimZero : Prop := SncResolutionOfDivisorsInDimLe.{u} 0

def BoundedKrullDimOfFiniteType : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [QuasiCompact p],
    ∃ d : ℕ, ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ (d : WithBot ℕ∞)

def AdmissibleSequenceKrullDimLe : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) (ι : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData)
    (t : BlowupSequenceState X ι), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t → ∀ n : ℕ, (∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ (n : WithBot ℕ∞)) →
      ∀ w : t.W, ringKrullDim (t.W.presheaf.stalk w) ≤ (n : WithBot ℕ∞)

def AdmissibleSequenceReindex : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) (ι κ : Type) (g : κ → ι)
    (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) (t : BlowupSequenceState X ι), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t →
      IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial (M ∘ g) Ex) (⟨t.W, t.π, t.M ∘ g, t.Ex⟩ : BlowupSequenceState X κ)

def AdmissibleSequenceBundleExceptional : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) (ι : Type)
    (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) (t : BlowupSequenceState X (ι ⊕ Fin Ex.length)),
    IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial (Sum.elim M (fun e => Ex.get e)) []) t →
      IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex)
        (⟨t.W, t.π, fun i => t.M (Sum.inl i), List.ofFn (fun e => t.M (Sum.inr e)) ++ t.Ex⟩ : BlowupSequenceState X ι)

def AdmissibleSequenceTransformMul : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) (ι : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData)
    (t : BlowupSequenceState X ι), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t → (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (M i)) → ∀ i₀ i₁ i₂ : ι,
      M i₀ = M i₁ * M i₂ → ∃ G : t.W.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor G ∧ (G.support : Set t.W) ⊆ supportUnion t.Ex ∧
        t.M i₀ = t.M i₁ * t.M i₂ * G

def AdmissibleSequencePrimeDivisorTransform : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X), IsClosed Z → ∀ (ι : Type) (M : ι → X.IdealSheafData)
    (Ex : List X.IdealSheafData) (t : BlowupSequenceState X ι), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t → ∀ i₀ : ι, IsReducedPrimeDivisor (M i₀) →
      ¬ ((M i₀).support : Set X) ⊆ Z →
      IsReducedPrimeDivisor (strictTransformReduced t.π Z (M i₀)) ∧ ¬ ((strictTransformReduced t.π Z (M i₀)).support : Set t.W) ⊆ t.π.base ⁻¹' Z ∧
        ∃ G : t.W.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor G ∧ (G.support : Set t.W) ⊆ supportUnion t.Ex ∧
          t.M i₀ = strictTransformReduced t.π Z (M i₀) * G

def StrictTransformComp : Prop :=
  ∀ (k : Type u) [Field k] (X W : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (π : W ⟶ X) (Z : Set X) (Z' : Set W),
    IsClosed Z' → Z' ⊆ π.base ⁻¹' Z → ∀ (ι : Type) (M : ι → W.IdealSheafData) (Ex : List W.IdealSheafData) (t : BlowupSequenceState W ι),
    IsReachableByAdmissibleBlowups (π ≫ p) Z' (BlowupSequenceState.initial M Ex) t → ∀ P : X.IdealSheafData,
      strictTransformReduced (t.π ≫ π) Z P = strictTransformReduced t.π Z' (strictTransformReduced π Z P)

def SncBoundaryOfDivisorsOfMembers : Prop :=
  ∀ (X : Scheme.{u}) (ι κ : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) (N : κ → X.IdealSheafData)
    (g : κ → ι ⊕ Fin Ex.length), Function.Injective g → (∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (N j)) →
    (∀ j, Sum.elim M (fun e => Ex.get e) (g j) ≤ N j) → ∀ x, IsSimpleNormalCrossingsBoundaryAt M Ex x → IsSimpleNormalCrossingsBoundaryAt N [] x

def SncIffRestrictionSnc : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (P : X.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor P →
    (∀ x, IsSimpleNormalCrossingsBoundaryAt (fun _ : Unit => P) [] x) → ∀ (κ : Type) (C : κ → X.IdealSheafData), (∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (C j)) →
    (∀ j, ¬ (P.support : Set X) ⊆ (C j).support) → ∀ y : P.subscheme,
      (IsSimpleNormalCrossingsBoundaryAt (Sum.elim (fun _ : Unit => P) C) [] (P.subschemeι.base y) ↔ IsSimpleNormalCrossingsBoundaryAt (fun j => (C j).comap P.subschemeι) [] y)

def PushForwardAdmissibleSequence : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (P : X.IdealSheafData), IsReducedPrimeDivisor P → (∀ x, IsSimpleNormalCrossingsBoundaryAt (fun _ : Unit => P) [] x) →
    ∀ (κ : Type) (C : κ → X.IdealSheafData), (∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (C j)) →
      (∀ j, ¬ (P.support : Set X) ⊆ (C j).support) →
    ∀ (Zt : Set P.subscheme) (Z : Set X), IsClosed Z → P.subschemeι.base '' Zt ⊆ Z → ¬ (P.support : Set X) ⊆ Z →
    ∀ tt : BlowupSequenceState P.subscheme κ, IsReachableByAdmissibleBlowups (P.subschemeι ≫ p) Zt (BlowupSequenceState.initial (fun j => (C j).comap P.subschemeι) []) tt →
      ∃ (t : BlowupSequenceState X κ) (j : tt.W ⟶ t.W), IsReachableByAdmissibleBlowups p (P.subschemeι.base '' Zt) (BlowupSequenceState.initial C []) t ∧ IsClosedImmersion j ∧
        j ≫ t.π = tt.π ≫ P.subschemeι ∧ Set.range j.base = ((strictTransformReduced t.π Z P).support : Set t.W) ∧
        (∀ c, (t.M c).comap j = tt.M c) ∧ t.Ex.map (fun D => D.comap j) = tt.Ex

def PrincipalizationOfPrimeDivisorCenterDecomposition : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (P : X.IdealSheafData), IsReducedPrimeDivisor P →
    ∀ (hI : Desingularization.LogResolution.CharZeroEmbeddedResolution.NonzeroOnComponents P) (hE : Desingularization.LogResolution.CharZeroEmbeddedResolution.InStrictNormalCrossingPosition p []),
      ∀ i < (Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters k X p P hI [] hE).toSequenceOfBlowups.length,
        ∃ K C' : ((Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters k X p P hI [] hE).toSequenceOfBlowups.schemeAt i).IdealSheafData,
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters k X p P hI [] hE).toSequenceOfBlowups.center i = K * C' ∧ Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor K ∧
          K ⊔ C' = ⊤ ∧
          Smooth (C'.subschemeι ≫ (Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters k X p P hI [] hE).toSequenceOfBlowups.projectionToBase i ≫ p) ∧
          (C'.support : Set _) ⊆
            ((Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters k X p P hI [] hE).toSequenceOfBlowups.projectionToBase i).base ⁻¹' nonSimpleNormalCrossingsLocus (fun _ : Unit => P) []

def ResolutionOfPrimeDivisor : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (P : X.IdealSheafData), IsReducedPrimeDivisor P →
    ∀ (ι : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData), (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (M i)) →
      (∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) →
    ∃ t : BlowupSequenceState X ι, IsReachableByAdmissibleBlowups p (nonSimpleNormalCrossingsLocus (fun _ : Unit => P) []) (BlowupSequenceState.initial M Ex) t ∧
      ∀ w, IsSimpleNormalCrossingsBoundaryAt (fun _ : Unit => strictTransformReduced t.π (nonSimpleNormalCrossingsLocus (fun _ : Unit => P) []) P) [] w

def OuterInnerDecomposition : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (ι : Type) [Finite ι] (B : ι → X.IdealSheafData),
    (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (B i)) →
    ∃ (N : ℕ) (P : Fin N → X.IdealSheafData) (σ : Fin N → ι) (R : ι → X.IdealSheafData),
      (∀ j, IsReducedPrimeDivisor (P j)) ∧ Function.Injective P ∧ (∀ j, ¬ ((P j).support : Set X) ⊆ nonSimpleNormalCrossingsLocus B []) ∧
      (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (R i)) ∧ (∀ i, ((R i).support : Set X) ⊆ nonSimpleNormalCrossingsLocus B []) ∧
      ∀ i, B i = (∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * R i

def PrimeDivisorSncAlongStrictTransform (d : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p], (∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) →
    ∀ (P : X.IdealSheafData) (κ : Type) [Finite κ] (Q : κ → X.IdealSheafData), IsReducedPrimeDivisor P → (∀ j, IsReducedPrimeDivisor (Q j)) →
      Function.Injective Q → (∀ j, Q j ≠ P) →
    ∀ (ι : Type) (F : ι → X.IdealSheafData) (Ex : List X.IdealSheafData), (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (F i)) →
      (∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) →
    ∃ t : BlowupSequenceState X ι, IsReachableByAdmissibleBlowups p (nonSimpleNormalCrossingsLocus (Sum.elim (fun _ : Unit => P) Q) []) (BlowupSequenceState.initial F Ex) t ∧
      ∀ w ∈ ((strictTransformReduced t.π (nonSimpleNormalCrossingsLocus (Sum.elim (fun _ : Unit => P) Q) []) P).support : Set t.W),
        IsSimpleNormalCrossingsBoundaryAt (Sum.elim (fun _ : Unit => strictTransformReduced t.π (nonSimpleNormalCrossingsLocus (Sum.elim (fun _ : Unit => P) Q) []) P)
          (fun j => strictTransformReduced t.π (nonSimpleNormalCrossingsLocus (Sum.elim (fun _ : Unit => P) Q) []) (Q j))) [] w

def PrimeDivisorsSncInDimSucc (d : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p], (∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) →
    ∀ (N : ℕ) (Q : Fin N → X.IdealSheafData), (∀ j, IsReducedPrimeDivisor (Q j)) → Function.Injective Q →
    ∀ (ι : Type) (F : ι → X.IdealSheafData) (Ex : List X.IdealSheafData), (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (F i)) →
      (∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) →
    ∃ t : BlowupSequenceState X ι, IsReachableByAdmissibleBlowups p (nonSimpleNormalCrossingsLocus Q []) (BlowupSequenceState.initial F Ex) t ∧ ∀ w, IsSimpleNormalCrossingsBoundaryAt (fun j => strictTransformReduced t.π (nonSimpleNormalCrossingsLocus Q []) (Q j)) [] w

def PrincipalizeInnerDivisor : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X), IsClosed Z →
    ∀ (N : ℕ) (P : Fin N → X.IdealSheafData) (ι : Type) [Finite ι] (σ : Fin N → ι) (M R : ι → X.IdealSheafData)
      (Ex : List X.IdealSheafData),
      (∀ j, IsReducedPrimeDivisor (P j)) → (∀ j, ¬ ((P j).support : Set X) ⊆ Z) → (∀ w, IsSimpleNormalCrossingsBoundaryAt P [] w) →
      (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (R i)) → (∀ i, ((R i).support : Set X) ⊆ Z) →
      (∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) → (∀ D ∈ Ex, (D.support : Set X) ⊆ Z) →
      (∀ i, M i = (∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * R i) →
    ∃ (t : BlowupSequenceState X ι) (X' : ι → t.W.IdealSheafData), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t ∧
      (∀ w, IsSimpleNormalCrossingsBoundaryAt (fun j => strictTransformReduced t.π Z (P j)) t.Ex w) ∧ (∀ D ∈ t.Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) ∧
      (∀ D ∈ t.Ex, (D.support : Set t.W) ⊆ t.π.base ⁻¹' Z) ∧
      (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (X' i)) ∧ (∀ i, ((X' i).support : Set t.W) ⊆ supportUnion t.Ex) ∧
      ∀ i, t.M i = (∏ j ∈ Finset.univ.filter (fun j => σ j = i), strictTransformReduced t.π Z (P j)) * X' i

def SeparatePrimesOfSameMember : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X), IsClosed Z →
    ∀ (N : ℕ) (P : Fin N → X.IdealSheafData) (ι : Type) [Finite ι] (σ : Fin N → ι) (M X' : ι → X.IdealSheafData)
      (Ex : List X.IdealSheafData),
      (∀ j, IsReducedPrimeDivisor (P j)) → (∀ j, ¬ ((P j).support : Set X) ⊆ Z) → (∀ w, IsSimpleNormalCrossingsBoundaryAt P Ex w) →
      (∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) → (∀ D ∈ Ex, (D.support : Set X) ⊆ Z) →
      (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (X' i)) → (∀ i, ((X' i).support : Set X) ⊆ supportUnion Ex) →
      (∀ i, M i = (∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * X' i) →
      (∀ a b, a ≠ b → σ a = σ b → ((P a).support : Set X) ∩ (P b).support ⊆ Z) →
    ∃ (t : BlowupSequenceState X ι) (X'' : ι → t.W.IdealSheafData), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t ∧
      (∀ w, IsSimpleNormalCrossingsBoundaryAt (fun j => strictTransformReduced t.π Z (P j)) t.Ex w) ∧ (∀ D ∈ t.Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) ∧
      (∀ D ∈ t.Ex, (D.support : Set t.W) ⊆ t.π.base ⁻¹' Z) ∧
      (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (X'' i)) ∧ (∀ i, ((X'' i).support : Set t.W) ⊆ supportUnion t.Ex) ∧
      (∀ i, t.M i = (∏ j ∈ Finset.univ.filter (fun j => σ j = i), strictTransformReduced t.π Z (P j)) * X'' i) ∧
      ∀ a b, a ≠ b → σ a = σ b → strictTransformReduced t.π Z (P a) ⊔ strictTransformReduced t.π Z (P b) = ⊤

def RemoveExceptionalExcess : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X),
    ∀ (N : ℕ) (P : Fin N → X.IdealSheafData) (ι : Type) [Finite ι] (σ : Fin N → ι) (M X' : ι → X.IdealSheafData)
      (Ex : List X.IdealSheafData),
      (∀ j, IsReducedPrimeDivisor (P j)) → (∀ w, IsSimpleNormalCrossingsBoundaryAt P Ex w) →
      (∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) → (∀ D ∈ Ex, (D.support : Set X) ⊆ Z) →
      (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (X' i)) → (∀ i, ((X' i).support : Set X) ⊆ supportUnion Ex) →
      (∀ i, M i = (∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * X' i) →
      (∀ a b, a ≠ b → σ a = σ b → P a ⊔ P b = ⊤) →
    ∃ t : BlowupSequenceState X ι, IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t ∧ ∀ w, IsSimpleNormalCrossingsBoundaryAt t.M t.Ex w

def OuterDecompositionSnc : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (ι : Type) (B : ι → X.IdealSheafData) (N : ℕ) (P : Fin N → X.IdealSheafData)
    (σ : Fin N → ι) (R : ι → X.IdealSheafData), (∀ j, IsReducedPrimeDivisor (P j)) → Function.Injective P →
    (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (R i)) → (∀ i, B i = (∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * R i) →
      (∀ x, IsSimpleNormalCrossingsBoundaryAt B [] x → IsSimpleNormalCrossingsBoundaryAt P [] x) ∧
      ∀ a b, a ≠ b → σ a = σ b → ((P a).support : Set X) ∩ (P b).support ⊆ nonSimpleNormalCrossingsLocus B []

def SncResolutionOfDivisorsInDimSucc : Prop := ∀ d : ℕ, SncResolutionOfDivisorsInDimLe.{u} d → SncResolutionOfDivisorsInDimLe.{u} (d + 1)

def DivisorialPreimage : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Bd N : Set X), IsClosed Bd → interior Bd = ∅ → IsClosed N → N ⊆ Bd →
    (∀ x, x ∉ N → IsSimpleNormalCrossingsAt X Bd x) →
    ∃ t : BlowupSequenceState X PEmpty, IsReachableByAdmissibleBlowups p N (BlowupSequenceState.initial (fun e => PEmpty.elim e) []) t ∧
      ∃ D : t.W.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D ∧ (D.support : Set t.W) = t.π.base ⁻¹' Bd

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
