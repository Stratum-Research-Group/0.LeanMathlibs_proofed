import Mathlib
import Foliation.Statement.RationalCharts

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

section Val

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def valuationRingIn (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) : Set E :=
  {x | ∃ h : x ∈ K', 0 ≤ μ ⟨x, h⟩}

def valuationMaximalIdealIn (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) : Set E :=
  {x | ∃ h : x ∈ K', 0 < μ ⟨x, h⟩}

def derivationsPreserving (K' : IntermediateField k E) : Set (Derivation k E E) :=
  {θ | ∀ a ∈ K', θ a ∈ K'}

def valuationLogDerivations (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) : Set (Derivation k E E) :=
  {θ | θ ∈ derivationsPreserving K' ∧ (∀ x ∈ valuationRingIn K' μ, θ x ∈ valuationRingIn K' μ) ∧ ∀ x ∈ valuationMaximalIdealIn K' μ, θ x ∈ valuationMaximalIdealIn K' μ}

def foliationValuationLattice (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (K' : IntermediateField k E)
    (μ : AddValuation K' (WithTop ℤ)) : Set (Derivation k E E) :=
  {θ | θ ∈ extendedFoliation K F ∧ θ ∈ valuationLogDerivations K' μ}

def derivationSpan (O : Set E) (S : Set (Derivation k E E)) : Set (Derivation k E E) :=
  {θ | ∃ (n : ℕ) (c : Fin n → E) (δ : Fin n → Derivation k E E), (∀ i, c i ∈ O) ∧ (∀ i, δ i ∈ S) ∧
    θ = ∑ i, c i • δ i}

def IsDivisorialCenteredOver (K' : IntermediateField k E) (C : Subalgebra k E) (P : Set E)
    (μ : AddValuation K' (WithTop ℤ)) : Prop :=
  Statement.CompleteModels.IsDivisorial k μ ∧ (∀ x ∈ C, x ∈ valuationRingIn K' μ) ∧ ∀ x ∈ P, x ∈ valuationMaximalIdealIn K' μ

def DualVectorMemLogFormSpan (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) {r : ℕ} (δ : Fin r → Derivation k E E)
    (j : Fin r) : Prop :=
  ∃ (n : ℕ) (c : Fin n → E) (f : Fin n → E), (∀ l, c l ∈ valuationRingIn K' μ) ∧ (∀ l, f l ∈ K' ∧ f l ≠ 0) ∧
    ∀ i, ∑ l, c l * (δ i (f l) / f l) = if i = j then 1 else 0

end Val

section Chart

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def fractionFieldIn (C : Subalgebra k E) : IntermediateField k E := IntermediateField.adjoin k (C : Set E)

def normalizationIn (C : Subalgebra k E) (L : IntermediateField k E) : Subalgebra k E :=
  (integralClosure C E).restrictScalars k ⊓ L.toSubalgebra

def awayIn (C : Subalgebra k E) (f : E) : Subalgebra k E := Algebra.adjoin k ((C : Set E) ∪ {f⁻¹})

def IsEtaleInclusion {C C' : Subalgebra k E} (h : C ≤ C') : Prop :=
  @Algebra.Etale C C' _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra

def IsEtaleOver (C C' : Subalgebra k E) : Prop := ∃ h : C ≤ C', IsEtaleInclusion h

def IsEtaleAwayFrom (C C' : Subalgebra k E) (P : Set E) : Prop :=
  ∀ f ∈ P, f ≠ 0 → IsEtaleOver (awayIn C f) (awayIn C' f)

def IsAdmissibleCover (A A' : Subalgebra k E) (P : Set E) : Prop :=
  IsIntegrallyClosed A ∧ ∃ L : IntermediateField k E, ∃ h : fractionFieldIn A ≤ L,
    FiniteDimensional (fractionFieldIn A) (IntermediateField.extendScalars h) ∧ A' = normalizationIn A L ∧ IsEtaleAwayFrom A A' P

def boundaryIdeal (C : Subalgebra k E) (P : Set E) : Ideal C := Ideal.span {c : C | (c : E) ∈ P}

theorem mem_boundaryIdeal_iff (C : Subalgebra k E) (P : Set E) (hP : P ⊆ C) (x : C) :
    x ∈ boundaryIdeal C P ↔ (x : E) ∈ spanIn C P := by
  have himg : (Algebra.linearMap C E) '' {c : C | (c : E) ∈ P} = P := by
    ext y
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact hc
    · intro hy
      exact ⟨⟨y, hP hy⟩, hy, rfl⟩
  have hmap : (Submodule.span C P : Submodule C E) =
      Submodule.map (Algebra.linearMap C E) (boundaryIdeal C P) := by
    rw [show boundaryIdeal C P = Submodule.span C {c : C | (c : E) ∈ P} from rfl, Submodule.map_span, himg]
  show x ∈ boundaryIdeal C P ↔ (x : E) ∈ ((Submodule.span C P : Submodule C E) : Set E)
  rw [SetLike.mem_coe, hmap, Submodule.mem_map]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext (by simpa using hyx)
    rwa [this] at hy

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

def foliationLogDerivations (C : Subalgebra k E) (P : Set E) : Submodule C (Derivation k C C) where
  carrier := {V | V ∈ foliationOn K F C ∧ ∀ x : C, (x : E) ∈ spanIn C P → ((V x : C) : E) ∈ spanIn C P}
  add_mem' := by
    rintro V W ⟨hV, hVP⟩ ⟨hW, hWP⟩
    refine ⟨(foliationOn K F C).add_mem hV hW, fun x hx => ?_⟩
    have h := (Submodule.span C P).add_mem (hVP x hx) (hWP x hx)
    simpa [spanIn] using h
  zero_mem' := ⟨(foliationOn K F C).zero_mem, fun x _ => by simp [spanIn]⟩
  smul_mem' := by
    rintro c V ⟨hV, hVP⟩
    refine ⟨(foliationOn K F C).smul_mem c hV, fun x hx => ?_⟩
    have h := (Submodule.span C P).smul_mem c (hVP x hx)
    simpa [spanIn, Subalgebra.smul_def] using h

def derivationExtensions (C : Subalgebra k E) (T : Submodule C (Derivation k C C)) : Set (Derivation k E E) :=
  {θ | θ ∈ extendedFoliation K F ∧ ∃ δ ∈ T, ∀ c : C, θ c = ((δ c : C) : E)}

def foliationLogDerivationExtensions (C : Subalgebra k E) (P : Set E) : Set (Derivation k E E) := derivationExtensions K F C (foliationLogDerivations K F C P)

def LogDerivationsFreeOfRank (C : Subalgebra k E) (P : Set E) : Prop :=
  Module.Free C (foliationLogDerivations K F C P) ∧ Module.Finite C (foliationLogDerivations K F C P) ∧
    Module.finrank C (foliationLogDerivations K F C P) = Module.finrank K F

def LatticesInValuationSpans (C : Subalgebra k E) (P : Set E) : Prop :=
  ∀ μ : AddValuation (fractionFieldIn C) (WithTop ℤ), IsDivisorialCenteredOver (fractionFieldIn C) C P μ →
    foliationValuationLattice K F (fractionFieldIn C) μ ⊆ derivationSpan (valuationRingIn (fractionFieldIn C) μ) (foliationLogDerivationExtensions K F C P)

def IsFoliationGood (C : Subalgebra k E) (P : Set E) : Prop :=
  LogDerivationsFreeOfRank K F C P ∧ LatticesInValuationSpans K F C P

def IsGoodAdmissibleCover (A A' : Subalgebra k E) (P : Set E) : Prop :=
  IsAdmissibleCover A A' P ∧ IsFoliationGood K F A' P

def IsFoliationGoodProjective (C : Subalgebra k E) (P : Set E) : Prop :=
  Module.Projective C (foliationLogDerivations K F C P) ∧ Module.Finite C (foliationLogDerivations K F C P) ∧ LatticesInValuationSpans K F C P

def IsGoodProjectiveAdmissibleCover (A A' : Subalgebra k E) (P : Set E) : Prop :=
  IsAdmissibleCover A A' P ∧ IsFoliationGoodProjective K F A' P

def IsHeightOneBoundaryValuation (C : Subalgebra k E) (P : Set E) (μ : AddValuation (fractionFieldIn C) (WithTop ℤ)) : Prop :=
  Statement.CompleteModels.IsDivisorial k μ ∧ ∃ Q : Ideal C, Q.IsPrime ∧ Q.height = 1 ∧
    (∀ f (hf : f ∈ C), f ∈ P → (⟨f, hf⟩ : C) ∈ Q) ∧ valuationRingIn (fractionFieldIn C) μ = (Statement.RationalCharts.localizationAt C Q : Set E)

def blowupChart (C : Subalgebra k E) (I : Set E) (a : E) : Subalgebra k E :=
  Algebra.adjoin k ((C : Set E) ∪ (fun x => x / a) '' I)

def normalizedBlowupChart (C : Subalgebra k E) (I : Set E) (a : E) : Subalgebra k E := normalizationIn (blowupChart C I a) (fractionFieldIn C)

def IsReesValuation (C : Subalgebra k E) (I : Set E) (μ : AddValuation (fractionFieldIn C) (WithTop ℤ)) : Prop :=
  Statement.CompleteModels.IsDivisorial k μ ∧ ∃ a ∈ spanIn C I, a ≠ 0 ∧ ∃ Q : Ideal (normalizedBlowupChart C I a), Q.IsPrime ∧
    Q.height = 1 ∧ (∀ y : normalizedBlowupChart C I a, (y : E) = a → y ∈ Q) ∧
    valuationRingIn (fractionFieldIn C) μ = (Statement.RationalCharts.localizationAt (normalizedBlowupChart C I a) Q : Set E)

def IsIntegralClosureStable (C : Subalgebra k E) (P I : Set E) : Prop :=
  ∀ θ ∈ foliationLogDerivationExtensions K F C P, ∀ x ∈ C, x ∈ Desingularization.LogRegularModels.integralClosureIdeal C I → θ x ∈ Desingularization.LogRegularModels.integralClosureIdeal C I

def IsIdealSpanStable (C : Subalgebra k E) (P S : Set E) : Prop :=
  ∀ θ ∈ foliationLogDerivationExtensions K F C P, ∀ x ∈ spanIn C S, θ x ∈ spanIn C S

def idealPowSet (C : Subalgebra k E) (I : Set E) (n : ℕ) : Set E :=
  ((Submodule.span C I ^ n : Submodule C E) : Set E)

end Chart

section Space

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

structure EtaleNeighborhood (K : IntermediateField k E) (V : Model k K) where
  piece : Subalgebra k K
  etaleRing : Subalgebra k E
  isChart_piece : IsAffineChart piece
  spec_piece_subset : spec piece ⊆ V
  piece_le_etaleRing : Statement.mapToExtension K piece ≤ etaleRing
  etale : IsEtaleInclusion piece_le_etaleRing
  isIntegrallyClosed : IsIntegrallyClosed etaleRing

def EtaleNeighborhood.LiesOver {K : IntermediateField k E} {V : Model k K} (N : EtaleNeighborhood K V) (R : Subalgebra k K) : Prop :=
  R ∈ spec N.piece ∧ ∃ q : Ideal N.etaleRing, q.IsPrime ∧ ∀ b : K, ∀ hb : b ∈ N.piece,
    ((⟨(b : E), N.piece_le_etaleRing (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩)⟩ : N.etaleRing) ∈ q ↔ b ∈ nonUnits R)

def sectionsOnPiece (K : IntermediateField k E) (J : IdealSheaf k K) (B : Subalgebra k K) : Set E :=
  {x | ∃ f : K, f ∈ B ∧ (∀ R ∈ spec B, f ∈ J R) ∧ x = (f : E)}

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

def IsPreGood (πW : IdealSheaf k K) (V : Model k K) : Prop :=
  ∀ R ∈ V, ∃ N : EtaleNeighborhood K V, N.LiesOver R ∧ ∃ A' : Subalgebra k E, IsGoodAdmissibleCover K F N.etaleRing A' (sectionsOnPiece K πW N.piece)

def IsInvariantIdeal (πW : IdealSheaf k K) (V : Model k K) (c : IdealSheaf k K) : Prop :=
  IsCosupportedIn V c πW ∧ ∀ R ∈ V, ∃ N : EtaleNeighborhood K V, N.LiesOver R ∧ ∃ A' : Subalgebra k E,
    IsGoodAdmissibleCover K F N.etaleRing A' (sectionsOnPiece K πW N.piece) ∧ IsIntegralClosureStable K F A' (sectionsOnPiece K πW N.piece) (sectionsOnPiece K c N.piece)

def sumIdeal (c₁ c₂ : IdealSheaf k K) : IdealSheaf k K := fun R => spanIn R (c₁ R ∪ c₂ R)

def IsOpenInVarietyWithInvertibleBoundary (W : Model k K) (πW : IdealSheaf k K) (V : Model k K) : Prop :=
  IsNormalVariety W ∧ IsCoherentIdeal W πW ∧ (∀ R ∈ W, ∃ g : K, g ≠ 0 ∧ πW R = spanIn R {g}) ∧ IsOpenSubspace V W

end Space

section EmptyAndZeroCases

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem zero_mem_derivationSpan (O : Set E) (S : Set (Derivation k E E)) : (0 : Derivation k E E) ∈ derivationSpan O S :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem foliationLogDerivations_empty (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) :
    foliationLogDerivations K F C ∅ = foliationOn K F C := by
  ext V
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun x hx => ?_⟩
    have hx0 : (x : E) = 0 := by simpa [spanIn] using hx
    have : x = 0 := Subtype.ext hx0
    subst this
    simp [spanIn]

end EmptyAndZeroCases

section Statements

open Statement.CompleteModels

def LatticeFreeDirectSummand : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ K' : IntermediateField k E, K ≤ K' → ∀ μ : AddValuation K' (WithTop ℤ), IsDivisorial k μ →
  ∃ n' : ℕ, ∃ δ : Fin (Module.finrank K F) ⊕ Fin n' → Derivation k E E,
    LinearIndependent E δ ∧ (∀ i, δ i ∈ valuationLogDerivations K' μ) ∧ valuationLogDerivations K' μ ⊆ derivationSpan (valuationRingIn K' μ) (Set.range δ) ∧
    (∀ i, δ (Sum.inl i) ∈ foliationValuationLattice K F K' μ) ∧ foliationValuationLattice K F K' μ ⊆ derivationSpan (valuationRingIn K' μ) (Set.range (δ ∘ Sum.inl))

def LatticeFiniteExtension : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ K' K'' : IntermediateField k E, K ≤ K' → ∀ h' : K' ≤ K'',
  ∀ (μ : AddValuation K' (WithTop ℤ)) (μ'' : AddValuation K'' (WithTop ℤ)), IsDivisorial k μ → IsDivisorial k μ'' →
    (∃ e : ℕ, 0 < e ∧ ∀ x : K', μ'' (IntermediateField.inclusion h' x) = e • μ x) →
    foliationValuationLattice K F K'' μ'' = derivationSpan (valuationRingIn K'' μ'') (foliationValuationLattice K F K' μ) ∧ foliationValuationLattice K F K'' μ'' ∩ derivationsPreserving K' = foliationValuationLattice K F K' μ

def MemValuationLogDerivationsIff : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)), IsDivisorial k μ →
  ∀ θ ∈ derivationsPreserving K', (θ ∈ valuationLogDerivations K' μ ↔ ∀ f ∈ K', f ≠ 0 → θ f / f ∈ valuationRingIn K' μ)

def LatticeDualInLogForms : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ K' : IntermediateField k E, K ≤ K' → ∀ μ : AddValuation K' (WithTop ℤ), IsDivisorial k μ →
    foliationValuationLattice K F K' μ = {θ | θ ∈ extendedFoliation K F ∧ θ ∈ derivationsPreserving K' ∧ ∀ f ∈ K', f ≠ 0 → θ f / f ∈ valuationRingIn K' μ} ∧
    ∀ δ : Fin (Module.finrank K F) → Derivation k E E, (∀ i, δ i ∈ foliationValuationLattice K F K' μ) → LinearIndependent E δ →
      foliationValuationLattice K F K' μ ⊆ derivationSpan (valuationRingIn K' μ) (Set.range δ) → ∀ j, DualVectorMemLogFormSpan K' μ δ j

def LatticeInSpanIffDualInLogForms : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ K' : IntermediateField k E, K ≤ K' → ∀ μ : AddValuation K' (WithTop ℤ), IsDivisorial k μ →
  ∀ δ : Fin (Module.finrank K F) → Derivation k E E, (∀ i, δ i ∈ extendedFoliation K F ∧ δ i ∈ derivationsPreserving K') →
    LinearIndependent E δ → (foliationValuationLattice K F K' μ ⊆ derivationSpan (valuationRingIn K' μ) (Set.range δ) ↔ ∀ j, DualVectorMemLogFormSpan K' μ δ j)

def FreeSubmoduleEqLogDerivations : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (C : Subalgebra k E) (P : Set E), C.FG → IsIntegrallyClosed C → K ≤ fractionFieldIn C → P ⊆ C → (∃ f ∈ P, f ≠ 0) →
  ∀ T₁ : Submodule C (Derivation k C C), T₁ ≤ foliationLogDerivations K F C P → Module.Free C T₁ → Module.Finite C T₁ →
    Module.finrank C T₁ = Module.finrank K F →
    (∀ δ ∈ foliationLogDerivations K F C P, ∀ f (hf : f ∈ C), f ∈ P → ∃ N : ℕ, (⟨f, hf⟩ : C) ^ N • δ ∈ T₁) →
    (∀ μ : AddValuation (fractionFieldIn C) (WithTop ℤ), IsHeightOneBoundaryValuation C P μ →
      foliationValuationLattice K F (fractionFieldIn C) μ ⊆ derivationSpan (valuationRingIn (fractionFieldIn C) μ) (derivationExtensions K F C T₁)) →
    T₁ = foliationLogDerivations K F C P

def FinerCoverGood : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (A A₁ : Subalgebra k E) (P : Set E), A.FG → K ≤ fractionFieldIn A → P ⊆ A → (∃ f ∈ P, f ≠ 0) →
    IsGoodAdmissibleCover K F A A₁ P →
  ∀ A₂ : Subalgebra k E, IsAdmissibleCover A A₂ P → fractionFieldIn A₁ ≤ fractionFieldIn A₂ →
    (∀ θ ∈ foliationLogDerivationExtensions K F A₁ P, ∀ x ∈ A₂, θ x ∈ A₂) ∧ foliationLogDerivationExtensions K F A₂ P = derivationSpan (A₂ : Set E) (foliationLogDerivationExtensions K F A₁ P) ∧
    IsGoodAdmissibleCover K F A A₂ P

def PreGoodOpenSubset : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (W : Model k K) (πW : IdealSheaf k K) (V V' : Model k K), IsOpenInVarietyWithInvertibleBoundary K W πW V → IsOpenSubspace V' V →
    IsPreGood K F πW V → IsPreGood K F πW V'

def PreGoodUnion : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (W : Model k K) (πW : IdealSheaf k K) (ι : Type u) (Vs : ι → Model k K), (∀ i, IsOpenInVarietyWithInvertibleBoundary K W πW (Vs i)) →
    (∀ i, IsPreGood K F πW (Vs i)) → IsPreGood K F πW (⋃ i, Vs i)

def GoodCoverOfEtale : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (A A₁ : Subalgebra k E) (P : Set E), A.FG → K ≤ fractionFieldIn A → P ⊆ A → (∃ f ∈ P, f ≠ 0) →
    IsGoodAdmissibleCover K F A A₁ P →
  ∀ A' : Subalgebra k E, IsEtaleOver A A' → IsIntegrallyClosed A' →
    IsGoodAdmissibleCover K F A' (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁)) P

def StableIdealBlowupLogDerivations : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (A A₁ : Subalgebra k E) (P : Set E), A.FG → K ≤ fractionFieldIn A → P ⊆ A → (∃ f ∈ P, f ≠ 0) →
    IsGoodAdmissibleCover K F A A₁ P →
  ∀ I : Set E, I ⊆ A₁ → (∀ f ∈ P, ∃ n : ℕ, f ^ n ∈ spanIn A₁ I) → IsIdealSpanStable K F A₁ P I →
    (∀ a ∈ spanIn A₁ I, a ≠ 0 → ∀ θ ∈ foliationLogDerivationExtensions K F A₁ P,
      (∀ y ∈ normalizedBlowupChart A₁ I a, θ y ∈ normalizedBlowupChart A₁ I a) ∧
      ∀ y ∈ spanIn (normalizedBlowupChart A₁ I a) P, θ y ∈ spanIn (normalizedBlowupChart A₁ I a) P) ∧
    (∀ μ : AddValuation (fractionFieldIn A₁) (WithTop ℤ), IsReesValuation A₁ I μ → foliationLogDerivationExtensions K F A₁ P ⊆ valuationLogDerivations (fractionFieldIn A₁) μ) ∧
    ∀ n : ℕ, 0 < n → IsIntegralClosureStable K F A₁ P (idealPowSet A₁ I n)

def IntegralClosureStableIffRees : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (A A₁ : Subalgebra k E) (P : Set E), A.FG → K ≤ fractionFieldIn A → P ⊆ A → (∃ f ∈ P, f ≠ 0) →
    IsGoodAdmissibleCover K F A A₁ P →
  ∀ c : Set E, c ⊆ A → (∀ f ∈ P, ∃ n : ℕ, f ^ n ∈ spanIn A c) →
    (IsIntegralClosureStable K F A₁ P c ↔
      ∀ μ : AddValuation (fractionFieldIn A₁) (WithTop ℤ), IsReesValuation A₁ c μ → foliationLogDerivationExtensions K F A₁ P ⊆ valuationLogDerivations (fractionFieldIn A₁) μ)

def IntegralClosureStableOfPowerEq : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (A A₁ : Subalgebra k E) (P : Set E), A.FG → K ≤ fractionFieldIn A → P ⊆ A → (∃ f ∈ P, f ≠ 0) →
    IsGoodAdmissibleCover K F A A₁ P →
  ∀ c : Set E, c ⊆ A → (∀ f ∈ P, ∃ n : ℕ, f ^ n ∈ spanIn A c) →
  ∀ (cs : Set E) (N N' : ℕ), cs ⊆ A₁ → IsIdealSpanStable K F A₁ P cs → 0 < N → 0 < N' →
    (∀ x ∈ A₁, x ∈ Desingularization.LogRegularModels.integralClosureIdeal A₁ (idealPowSet A₁ cs N') ↔ x ∈ Desingularization.LogRegularModels.integralClosureIdeal A₁ (idealPowSet A₁ c N)) → IsIntegralClosureStable K F A₁ P c

def IntegralClosureStableIffFinerCover : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (A A₁ : Subalgebra k E) (P : Set E), A.FG → K ≤ fractionFieldIn A → P ⊆ A → (∃ f ∈ P, f ≠ 0) →
    IsGoodAdmissibleCover K F A A₁ P →
  ∀ c : Set E, c ⊆ A → (∀ f ∈ P, ∃ n : ℕ, f ^ n ∈ spanIn A c) →
  ∀ A₂ : Subalgebra k E, IsAdmissibleCover A A₂ P → fractionFieldIn A₁ ≤ fractionFieldIn A₂ →
    (IsIntegralClosureStable K F A₁ P c ↔ IsIntegralClosureStable K F A₂ P c)

def EtaleBaseChangeGoodCoverStable : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (A A₁ : Subalgebra k E) (P : Set E), A.FG → K ≤ fractionFieldIn A → P ⊆ A → (∃ f ∈ P, f ≠ 0) →
    IsGoodAdmissibleCover K F A A₁ P →
  ∀ c : Set E, c ⊆ A → (∀ f ∈ P, ∃ n : ℕ, f ^ n ∈ spanIn A c) →
  ∀ A' : Subalgebra k E, IsEtaleOver A A' → IsIntegrallyClosed A' →
    IsEtaleOver A₁ (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁)) ∧ IsGoodAdmissibleCover K F A' (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁)) P ∧
    foliationLogDerivationExtensions K F (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁)) P =
      derivationSpan (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁) : Set E) (foliationLogDerivationExtensions K F A₁ P) ∧
    (IsIntegralClosureStable K F A₁ P c → IsIntegralClosureStable K F (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁)) P c)

def IntegralClosureStableDescent : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (A A₁ : Subalgebra k E) (P : Set E), A.FG → K ≤ fractionFieldIn A → P ⊆ A → (∃ f ∈ P, f ≠ 0) →
    IsGoodAdmissibleCover K F A A₁ P →
  ∀ c : Set E, c ⊆ A → (∀ f ∈ P, ∃ n : ℕ, f ^ n ∈ spanIn A c) →
  ∀ (ι : Type u) (A' : ι → Subalgebra k E), (∀ b, IsEtaleOver A (A' b) ∧ IsIntegrallyClosed (A' b)) →
    (∀ p : Ideal A, p.IsPrime → ∃ b, ∃ q : Ideal (A' b), q.IsPrime ∧
      ∀ x : A, (x ∈ p ↔ ∀ hx : (x : E) ∈ A' b, (⟨x, hx⟩ : A' b) ∈ q)) →
    (∀ b, ∀ τ : E ≃ₐ[fractionFieldIn A] E,
      IsIntegralClosureStable K F (normalizationIn (A' b) (fractionFieldIn (A' b) ⊔ (fractionFieldIn A₁).map (τ.toAlgHom.restrictScalars k))) P c) →
    IsIntegralClosureStable K F A₁ P c

def LogDerivationsEtaleBaseChange : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (C C' : Subalgebra k E) (P : Set E), C.FG → K ≤ fractionFieldIn C → P ⊆ C → IsEtaleOver C C' →
    foliationLogDerivationExtensions K F C' P = derivationSpan (C' : Set E) (foliationLogDerivationExtensions K F C P) ∧
    (∀ r : ℕ, Module.Free C (foliationLogDerivations K F C P) ∧ Module.Finite C (foliationLogDerivations K F C P) ∧
        Module.finrank C (foliationLogDerivations K F C P) = r →
      Module.Free C' (foliationLogDerivations K F C' P) ∧ Module.Finite C' (foliationLogDerivations K F C' P) ∧
        Module.finrank C' (foliationLogDerivations K F C' P) = r) ∧
    (Module.Projective C (foliationLogDerivations K F C P) ∧ Module.Finite C (foliationLogDerivations K F C P) →
      Module.Projective C' (foliationLogDerivations K F C' P) ∧ Module.Finite C' (foliationLogDerivations K F C' P))

def InvariantIdealStableOnEveryCover : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (W : Model k K) (πW : IdealSheaf k K) (V : Model k K) (c : IdealSheaf k K), IsOpenInVarietyWithInvertibleBoundary K W πW V →
    IsPreGood K F πW V → IsCoherentIdeal V c → IsInvariantIdeal K F πW V c →
  ∀ (N : EtaleNeighborhood K V) (A₁ : Subalgebra k E), IsGoodAdmissibleCover K F N.etaleRing A₁ (sectionsOnPiece K πW N.piece) →
    IsIntegralClosureStable K F A₁ (sectionsOnPiece K πW N.piece) (sectionsOnPiece K c N.piece)

def InvertibleIdealInvariant : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (W : Model k K) (πW : IdealSheaf k K) (V : Model k K) (c : IdealSheaf k K), IsOpenInVarietyWithInvertibleBoundary K W πW V →
    IsPreGood K F πW V → IsCoherentIdeal V c → IsCosupportedIn V c πW → (∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ c R = spanIn R {g}) →
    IsInvariantIdeal K F πW V c

def InvariantIdealSumMul : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (W : Model k K) (πW : IdealSheaf k K) (V : Model k K) (c₁ c₂ : IdealSheaf k K), IsOpenInVarietyWithInvertibleBoundary K W πW V →
    IsPreGood K F πW V → IsCoherentIdeal V c₁ → IsCoherentIdeal V c₂ → IsInvariantIdeal K F πW V c₁ → IsInvariantIdeal K F πW V c₂ →
    IsInvariantIdeal K F πW V (sumIdeal K c₁ c₂) ∧ IsInvariantIdeal K F πW V (mulIdeal c₁ c₂)

def NormalizedBlowupOfInvariantPreGood : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (W : Model k K) (πW : IdealSheaf k K) (V : Model k K) (c : IdealSheaf k K), IsOpenInVarietyWithInvertibleBoundary K W πW V →
    IsPreGood K F πW V → IsCoherentIdeal V c → IsInvariantIdeal K F πW V c →
    IsPreGood K F (pullback V πW) (normalizedBlowup V c) ∧
    ∀ (N : EtaleNeighborhood K V) (A₁ : Subalgebra k E), IsGoodAdmissibleCover K F N.etaleRing A₁ (sectionsOnPiece K πW N.piece) →
    ∀ a ∈ spanIn N.etaleRing (sectionsOnPiece K c N.piece), a ≠ 0 → ∀ g ∈ normalizedBlowupChart N.etaleRing (sectionsOnPiece K c N.piece) a, g ≠ 0 →
      IsGoodAdmissibleCover K F (awayIn (normalizedBlowupChart N.etaleRing (sectionsOnPiece K c N.piece) a) g)
        (normalizationIn (awayIn (normalizedBlowupChart N.etaleRing (sectionsOnPiece K c N.piece) a) g) (fractionFieldIn A₁)) (sectionsOnPiece K πW N.piece) ∧
      foliationLogDerivationExtensions K F (normalizationIn (awayIn (normalizedBlowupChart N.etaleRing (sectionsOnPiece K c N.piece) a) g) (fractionFieldIn A₁)) (sectionsOnPiece K πW N.piece) =
        derivationSpan (normalizationIn (awayIn (normalizedBlowupChart N.etaleRing (sectionsOnPiece K c N.piece) a) g) (fractionFieldIn A₁) : Set E)
          (foliationLogDerivationExtensions K F A₁ (sectionsOnPiece K πW N.piece))

end Statements

section ReflexiveEtaleInclusions

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isEtaleInclusion_refl (C : Subalgebra k E) : IsEtaleInclusion (le_refl C) := by
  unfold IsEtaleInclusion
  have h : (Subalgebra.inclusion (le_refl C)).toRingHom.toAlgebra = Algebra.id C :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [h]
  infer_instance

theorem isEtaleAwayFrom_self (C : Subalgebra k E) (P : Set E) : IsEtaleAwayFrom C C P :=
  fun _ _ _ => ⟨le_refl _, isEtaleInclusion_refl _⟩

end ReflexiveEtaleInclusions

end Foliation.AllRanks.Global.InvariantIdeals
