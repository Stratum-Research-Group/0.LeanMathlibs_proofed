import Foliation.AllRanks.Global.LocalGoodness.FramesAndListedPieces

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def FoliationSetting (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) : Prop :=
  IsAlgClosed k ∧ CharZero k ∧ IsAlgClosed E ∧ Algebra.IsAlgebraic K E ∧ IsNormalVariety X ∧
    (∀ R ∈ X, IsRegularLocalRing R) ∧ IsCoherentIdeal X π ∧ (∀ R ∈ X, radical R (π R) = π R) ∧ (∃ R ∈ X, (1 : K) ∈ π R) ∧
    (∀ R ∈ X, (1 : K) ∈ π R → IsFreeStronglyGoodAt K F (Statement.mapToExtension K R) (fun i : Fin 0 => i.elim0)) ∧
    (∃ (s : ℕ) (AX : Fin s → Subalgebra k K), X = spaceOfAffineCharts AX ∧ Statement.CompleteModels.IsCompleteModel k AX ∧
      Statement.CompleteModels.IsSmoothModel k AX) ∧
    (∀ Y ∈ F, ∀ Z ∈ F, ⁅Y, Z⁆ ∈ F) ∧
    (∃ nd : ℕ, Algebra.trdeg k K = nd) ∧
    F.FG

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def OpenSubsetOfAdaptedNbhdIsFrameOpen : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K), IsOpenSubspace V ff.Vξ → ff.IsFrameOpen V

def ListedPieceOfGoodStarCover : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K), IsFrameList ff V La →
    (∀ R ∈ V, ∃ A h, IsTrivializedAffine V La A h ∧ R ∈ spec A ∧
      InvariantIdeals.IsFoliationGoodProjective K F (frameKummerChart ff A La h) (piGens K X π A)) →
    IsListedPiece ff V La

def ListedPieceLocallyGoodCover : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K), IsListedPiece ff V La →
    ∀ R ∈ V, ∃ A h, IsTrivializedAffine V La A h ∧ R ∈ spec A ∧
      InvariantIdeals.IsGoodAdmissibleCover K F (Statement.mapToExtension K A) (frameKummerChart ff A La h) (piGens K X π A)

def ListedPieceIsPreGood : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K), IsListedPiece ff V La →
    InvariantIdeals.IsPreGood K F (pullback X π) V

def ListedPieceIffLocallyGood : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K), IsFrameList ff V La →
    (IsListedPiece ff V La ↔
      ∀ R ∈ V, ∃ A h, IsTrivializedAffine V La A h ∧ R ∈ spec A ∧
        InvariantIdeals.IsFoliationGood K F (frameKummerChart ff A La h) (piGens K X π A))

def ListPullbackAlongDominant : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V V' : Model k K) (La : DivisorList k K), IsFrameList ff V La →
    ff.IsFrameOpen V' → (∀ R' ∈ V', ∃ R ∈ V, Dominates R' R) →
    IsFrameList ff V' (La.pullback V) ∧
    ∀ (A : Subalgebra k K) (h : Fin La.length → K) (A' : Subalgebra k K), IsTrivializedAffine V La A h → IsAffineChart A' →
      spec A' ⊆ V' → A ≤ A' →
      IsTrivializedAffine V' (La.pullback V) A' h ∧ frameKummerChart ff A La h ≤ frameKummerChart ff A' (La.pullback V) h

def ListedPieceOfListLE : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La La' : DivisorList k K),
    IsListedPiece ff V La → IsFrameList ff V La' → DivisorList.LeOn V La La' → IsListedPiece ff V La'

def KummerFieldLEOfDomination : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La La' : DivisorList k K), IsFrameList ff V La →
    IsFrameList ff V La' → ∀ (A : Subalgebra k K) (h : Fin La.length → K) (h' : Fin La'.length → K),
    IsTrivializedAffine V La A h → IsTrivializedAffine V La' A h' →
    ∀ (M : Fin La.length → ℕ) (c : Fin La.length → Fin La'.length → ℤ), (∀ a, 1 ≤ M a) →
      (∀ a, ∀ R ∈ spec A, spanIn R {h a ^ M a} = spanIn R {∏ b, h' b ^ c a b}) →
      (∀ a b, ((La.order a * M a : ℕ) : ℤ) ∣ c a b * (La'.order b : ℤ)) →
      ∃ u : Fin La.length → K, (∀ a, u a ∈ A ∧ u a ≠ 0 ∧ (u a)⁻¹ ∈ A ∧ h a ^ M a = u a * ∏ b, h' b ^ c a b) ∧
        frameKummerField ff La h ≤
          KummerCharts.kummerField K (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.append h' u)) (Fin.append La'.order (fun a => La.order a * M a))

def ListedPieceOfDominates : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La La' : DivisorList k K),
    IsListedPiece ff V La → IsFrameList ff V La' → (∀ y ∈ V, ListDominatesAt V La La' y) → IsListedPiece ff V La'

def DominatesOfListLE : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La La' : DivisorList k K),
    IsFrameList ff V La → IsFrameList ff V La' → DivisorList.LeOn V La La' → ∀ y ∈ V, ListDominatesAt V La La' y

def effectiveList {K : IntermediateField k E} (La : DivisorList k K) (D₀ : IdealSheaf k K) (C : ℕ) : DivisorList k K :=
  ⟨La.length + La.length, Fin.append (fun a => divisorAdd (La.divisor a) (divisorNsmul D₀ C)) (fun _ => D₀), Fin.append La.order La.order⟩

def EffectiveListIsListedPiece : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K), IsListedPiece ff V La →
    (∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback ff.model ff.β R = spanIn R {g}) →
    ∃ C₀ : ℕ, ∀ C, C₀ ≤ C →
      IsFrameList ff V (effectiveList La (pullback ff.model ff.β) C) ∧ (effectiveList La (pullback ff.model ff.β) C).IsEffective V ∧
      (∀ y ∈ V, ListDominatesAt V La (effectiveList La (pullback ff.model ff.β) C) y) ∧
      IsListedPiece ff V (effectiveList La (pullback ff.model ff.β) C)

def NormalizedBlowupOfListedPiece : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (c : IdealSheaf k K),
    ff.residualLocus.Nonempty → IsListedPiece ff V La → IsCoherentIdeal V c → IsCosupportedIn V c (pullback ff.model ff.β) →
    InvariantIdeals.IsInvariantIdeal K F (pullback X π) V c →
    IsListedPiece ff (normalizedBlowup V c) (La.pullback V) ∧
    {R | R ∈ normalizedBlowup V c ∧ ¬ ff.IsOverResidualLocus R} = {R | R ∈ V ∧ ¬ ff.IsOverResidualLocus R} ∧
    tube ff.model ff.β (normalizedBlowup V c) = tube ff.model ff.β V ∧
    ∀ (A : Subalgebra k K) (h : Fin La.length → K) (A' : Subalgebra k K), IsTrivializedAffine V La A h →
      IsAffineChart A' → spec A' ⊆ normalizedBlowup V c → A ≤ A' →
      InvariantIdeals.foliationLogDerivationExtensions K F (frameKummerChart ff A' (La.pullback V) h) (piGens K X π A') =
        InvariantIdeals.derivationSpan (frameKummerChart ff A' (La.pullback V) h : Set E)
          (InvariantIdeals.foliationLogDerivationExtensions K F (frameKummerChart ff A La h) (piGens K X π A))

def ListedPieceRestrictOpen : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V V₁ : Model k K) (La : DivisorList k K),
    IsListedPiece ff V La → IsOpenSubspace V₁ V → IsListedPiece ff V₁ La

def ListedPieceUnion : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (W' Va Vb : Model k K) (La : DivisorList k K),
    ff.residualLocus.Nonempty → IsFrameBlowupModel ff.model ff.β W' → IsOpenSubspace Va W' → IsOpenSubspace Vb W' → IsFrameList ff (Va ∪ Vb) La →
    IsListedPiece ff Va La → IsListedPiece ff Vb La → IsListedPiece ff (Va ∪ Vb) La

def ListedPieceExtendByZero : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (W' Va Vb : Model k K) (La : DivisorList k K),
    ff.residualLocus.Nonempty → IsFrameBlowupModel ff.model ff.β W' → IsOpenSubspace Va W' → IsOpenSubspace Vb ff.Vξ → IsListedPiece ff Va La →
    ∃ D₀ : Fin La.length → IdealSheaf k K,
      (∀ a, IsCartierOn (Va ∪ Vb) (D₀ a) ∧ (∀ R ∈ Va, D₀ a R = La.divisor a R) ∧ ∀ R ∈ Vb, IsDivisorZeroAt (D₀ a) R) ∧
      (∀ D₁ : Fin La.length → IdealSheaf k K, (∀ a, IsCartierOn (Va ∪ Vb) (D₁ a) ∧ (∀ R ∈ Va, D₁ a R = La.divisor a R) ∧
          ∀ R ∈ Vb, IsDivisorZeroAt (D₁ a) R) → ∀ a, ∀ R ∈ Va ∪ Vb, D₁ a R = D₀ a R) ∧
      IsListedPiece ff (Va ∪ Vb) ⟨La.length, D₀, La.order⟩

def EmptyListIsListedPiece : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K), IsOpenSubspace V ff.Vξ → IsListedPiece ff V DivisorList.empty

def KummerChartGoodStarOffBoundary : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (A : Subalgebra k K)
    (h : Fin La.length → K), IsFrameList ff V La → IsTrivializedAffine V La A h → (∀ R ∈ spec A, ¬ ff.IsOverResidualLocus R) →
    InvariantIdeals.IsFoliationGoodProjective K F (frameKummerChart ff A La h) (piGens K X π A)

def TrivializedAffineKummerData : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (A : Subalgebra k K)
    (h : Fin La.length → K), IsFrameList ff V La → IsTrivializedAffine V La A h →
    KummerCharts.IsKummerDatum K (Statement.mapToExtension K A) (InvariantIdeals.boundaryIdeal (Statement.mapToExtension K A) (piGens K X π A)) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order

def GoodStarLocal : Prop :=
  FoliationSetting K F X π → ∀ (V : Model k K), (∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g}) →
    ∀ (N : InvariantIdeals.EtaleNeighborhood K V) (C' : Subalgebra k E),
    InvariantIdeals.IsAdmissibleCover N.etaleRing C' (piGens K X π N.piece) →
    (InvariantIdeals.IsFoliationGoodProjective K F C' (piGens K X π N.piece) →
      ∀ P : Ideal N.etaleRing, P.IsPrime → ∃ g : N.etaleRing, g ∉ P ∧
        (∃ p : InvariantIdeals.awayIn N.etaleRing (g : E),
          InvariantIdeals.boundaryIdeal (InvariantIdeals.awayIn N.etaleRing (g : E)) (piGens K X π N.piece) = Ideal.span {p}) ∧
        InvariantIdeals.IsFoliationGood K F (InvariantIdeals.awayIn C' (g : E)) (piGens K X π N.piece)) ∧
    ((∀ P : Ideal N.etaleRing, P.IsPrime → ∃ g : N.etaleRing, g ∉ P ∧
        InvariantIdeals.IsFoliationGoodProjective K F (InvariantIdeals.awayIn C' (g : E)) (piGens K X π N.piece)) →
      InvariantIdeals.IsFoliationGoodProjective K F C' (piGens K X π N.piece)) ∧
    (InvariantIdeals.IsFoliationGoodProjective K F C' (piGens K X π N.piece) → ∀ g : N.etaleRing, g ≠ 0 →
      InvariantIdeals.IsFoliationGoodProjective K F (InvariantIdeals.awayIn C' (g : E)) (piGens K X π N.piece))

def GoodStarFinerCover : Prop :=
  FoliationSetting K F X π → ∀ (V : Model k K), (∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g}) →
    ∀ (N : InvariantIdeals.EtaleNeighborhood K V) (C₁ C₂ : Subalgebra k E),
    InvariantIdeals.IsAdmissibleCover N.etaleRing C₁ (piGens K X π N.piece) → InvariantIdeals.IsAdmissibleCover N.etaleRing C₂ (piGens K X π N.piece) →
    InvariantIdeals.fractionFieldIn C₁ ≤ InvariantIdeals.fractionFieldIn C₂ →
    InvariantIdeals.IsFoliationGoodProjective K F C₁ (piGens K X π N.piece) →
    InvariantIdeals.IsFoliationGoodProjective K F C₂ (piGens K X π N.piece) ∧
      InvariantIdeals.foliationLogDerivationExtensions K F C₂ (piGens K X π N.piece) =
        InvariantIdeals.derivationSpan (C₂ : Set E) (InvariantIdeals.foliationLogDerivationExtensions K F C₁ (piGens K X π N.piece))

def GoodStarEtaleDescent : Prop :=
  FoliationSetting K F X π → ∀ (V : Model k K), (∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g}) →
    ∀ (N : InvariantIdeals.EtaleNeighborhood K V) (C' Cc : Subalgebra k E),
    InvariantIdeals.IsAdmissibleCover N.etaleRing C' (piGens K X π N.piece) → IsIntegrallyClosed Cc → InvariantIdeals.IsEtaleOver C' Cc →
    InvariantIdeals.foliationLogDerivationExtensions K F Cc (piGens K X π N.piece) =
        InvariantIdeals.derivationSpan (Cc : Set E) (InvariantIdeals.foliationLogDerivationExtensions K F C' (piGens K X π N.piece)) ∧
    (Module.Projective Cc (InvariantIdeals.foliationLogDerivations K F Cc (piGens K X π N.piece)) → InvariantIdeals.LatticesInValuationSpans K F Cc (piGens K X π N.piece) →
      (∀ Q : Ideal Cc, Q.IsPrime → ∃ g : C', (∀ hg : (g : E) ∈ Cc, (⟨g, hg⟩ : Cc) ∉ Q) ∧
        Module.Free (InvariantIdeals.awayIn C' (g : E)) (InvariantIdeals.foliationLogDerivations K F (InvariantIdeals.awayIn C' (g : E)) (piGens K X π N.piece)) ∧
        Module.Finite (InvariantIdeals.awayIn C' (g : E)) (InvariantIdeals.foliationLogDerivations K F (InvariantIdeals.awayIn C' (g : E)) (piGens K X π N.piece))) ∧
      ∀ μ : AddValuation (InvariantIdeals.fractionFieldIn C') (WithTop ℤ),
        InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn C') C' (piGens K X π N.piece) μ →
        (∃ Q : Ideal Cc, Q.IsPrime ∧ ∀ a ∈ C', ((∃ ha : a ∈ Cc, (⟨a, ha⟩ : Cc) ∈ Q) ↔
            a ∈ InvariantIdeals.valuationMaximalIdealIn (InvariantIdeals.fractionFieldIn C') μ)) →
        InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn C') μ ⊆
          InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C') μ) (InvariantIdeals.foliationLogDerivationExtensions K F C' (piGens K X π N.piece)))

structure FrameChangeData (ff ff₁ : FrameData K F X π) where
  ξT : Subalgebra k K
  nonunitIndices : Finset (Fin ff.numEquations)
  numCoords : ℕ
  coords : Fin numCoords → E
  σ : nonunitIndices → E
  normalizedRoots : nonunitIndices → E
  unitFactor : nonunitIndices → K
  exponents : nonunitIndices → Fin numCoords → ℤ
  innerRootDegree : ℕ
  innerRootDegree_eq : ff₁.rootDegree = innerRootDegree
  innerNumEquations_eq : ff₁.numEquations = numCoords + nonunitIndices.card
  mem_nonunitIndices_iff : ∀ i, i ∈ nonunitIndices ↔ ff.equations i ∈ nonUnits ξT
  hξT : ξT ∈ ff.Vξ ∧ ¬ ff.IsOverResidualLocus ξT ∧ ξT ∈ ff₁.Vξ ∧ ff₁.ξ ≤ ξT
  unitFactor_spec : ∀ i, IsUnitIn ξT (unitFactor i) ∧ normalizedRoots i ^ ff.rootDegree = ((unitFactor i * ff.equations i : K) : E)
  kummerRatio_eq_monomial : ∀ i, σ i = normalizedRoots i * ∏ l, coords l ^ (-(exponents i l))
  innerEquation_eq_pow_coords : ∀ l : Fin numCoords, ((ff₁.equations (Fin.cast innerNumEquations_eq.symm (Fin.castAdd nonunitIndices.card l)) : K) : E) = coords l ^ innerRootDegree
  hG₁σ : ∀ i : nonunitIndices, ((ff₁.equations (Fin.cast innerNumEquations_eq.symm (Fin.natAdd numCoords (nonunitIndices.equivFin i))) : K) : E) = σ i ^ innerRootDegree
  pull_β_eq_spanIn : ∃ Sβ : Finset K, pullback ff.model ff.β ff₁.ξ = spanIn ff₁.ξ (Sβ : Set K) ∧
    ∀ s ∈ Sβ, ∀ l : Fin numCoords, s ^ innerRootDegree / ff₁.equations (Fin.cast innerNumEquations_eq.symm (Fin.castAdd nonunitIndices.card l)) ∈ ff₁.ξ
  isFrameBlowupModel_innerModel : IsFrameBlowupModel ff.model ff.β ff₁.model
  mem_adaptedNbhd_of_not_isOverResidualLocus : ∀ R ∈ ff₁.Vξ, ¬ ff.IsOverResidualLocus R → R ∈ ff.Vξ
  isOverResidualLocus_of_inner_isOverResidualLocus : ∀ R ∈ ff₁.model, ff₁.IsOverResidualLocus R → ff.IsOverResidualLocus R

noncomputable def frameChangeList {ff ff₁ : FrameData K F X π} (S : FrameChangeData K F X π ff ff₁) (La₂ : DivisorList k K) :
    DivisorList k K :=
  La₂.concat (DivisorList.concat
    ⟨S.numCoords, fun l => principalDivisor (ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.castAdd S.nonunitIndices.card l))), fun _ => S.innerRootDegree⟩
    ⟨S.nonunitIndices.card, fun j => principalDivisor (ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.natAdd S.numCoords j)) ^ ff.rootDegree /
        ff.equations (S.nonunitIndices.equivFin.symm j) ^ S.innerRootDegree), fun _ => ff.rootDegree * S.innerRootDegree⟩)

def ListedPieceChangeOfFrame : Prop :=
  FoliationSetting K F X π → ∀ (ff ff₁ : FrameData K F X π) (S : FrameChangeData K F X π ff ff₁) (W₂ V₂ : Model k K)
    (La₂ : DivisorList k K), ff₁.IsFrameOpenIn W₂ V₂ → IsListedPiece ff₁ V₂ La₂ →
    IsFrameBlowupModel ff.model ff.β W₂ → (∀ R ∈ V₂, ¬ ff.IsOverResidualLocus R → R ∈ ff.Vξ) →
    ff.IsFrameOpen V₂ ∧ IsFrameList ff V₂ (frameChangeList K F X π S La₂) ∧
      IsListedPiece ff V₂ (frameChangeList K F X π S La₂)

end Foliation.AllRanks.Global.LocalGoodness
