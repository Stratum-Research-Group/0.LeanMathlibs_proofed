import Mathlib
import Foliation.Statement.RationalCharts

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification

universe u

section Basic

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def idealSet {B : Subalgebra k E} (Q : Ideal B) : Set E := Subtype.val '' (Q : Set B)

def awayE (B : Subalgebra k E) (g : E) : Subalgebra k E := Algebra.adjoin k ((B : Set E) ∪ {g⁻¹})

def fracE (B : Subalgebra k E) : Set E := {x | ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b}

def IsNormalDomE (B : Subalgebra k E) : Prop :=
  B.FG ∧ ∀ x : E, x ∈ fracE B → IsIntegral B x → x ∈ B

def IsEtaleOver (A C : Subalgebra k E) : Prop :=
  ∃ h : A ≤ C, @Algebra.Etale A C _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra

def IsEtaleOverAt (A C : Subalgebra k E) (P : Set E) : Prop :=
  A ≤ C ∧ ∃ g ∈ C, g ∉ P ∧ IsEtaleOver A (awayE C g)

def locE (B : Subalgebra k E) (Q : Ideal B) : Subalgebra k E := localizationAt B Q

def rootChart (B : Subalgebra k E) (J : Set E) (ph s : E) : Subalgebra k E :=
  (integralClosure (Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J)) E).restrictScalars k ⊓
    (IntermediateField.adjoin k ((B : Set E) ∪ {s})).toSubalgebra

structure ChartFamily (k E : Type u) [Field k] [Field E] [Algebra k E] where
  ι : Type
  [fin : Fintype ι]
  chart : ι → Subalgebra k E

end Basic

section WithK

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

def autImage (σ : E ≃ₐ[K] E) (B : Subalgebra k E) : Subalgebra k E := B.map (σ.toAlgHom.restrictScalars k)

def LiesOverPoint (B : Subalgebra k E) (Q : Ideal B) (R : Subalgebra k K) : Prop :=
  Dominates (locE B Q) (Statement.mapToExtension K R)

def PointOffZ (X : Model k K) (π : IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  ∃ R₀ ∈ X, Dominates R R₀ ∧ (1 : K) ∈ π R₀

def PrimeOffZ (X : Model k K) (π : IdealSheaf k K) (B : Subalgebra k E) (Q : Ideal B) : Prop :=
  ∃ R ∈ X, LiesOverPoint K B Q R ∧ (1 : K) ∈ π R

def idealOnChart (W : Model k K) (J : IdealSheaf k K) (B : Subalgebra k E) : Set E :=
  {b | b ∈ B ∧ ∀ Q : Ideal B, Q.IsPrime →
    b ∈ spanIn (locE B Q) ((fun f : K => (f : E)) '' {f | ∃ R ∈ W, LiesOverPoint K B Q R ∧ f ∈ J R})}

def foliationLogTangent (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (B : Subalgebra k E) :
    Set (Derivation k E E) :=
  {θ | θ ∈ Statement.RationalCharts.extendedFoliation K F ∧ (∀ b ∈ B, θ b ∈ B) ∧ ∀ f ∈ idealOnChart K X π B, θ f ∈ idealOnChart K X π B}

def IsAdmissibleCoverE (X : Model k K) (π : IdealSheaf k K) (A₀ A : Subalgebra k E) : Prop :=
  A₀ ≤ A ∧ IsNormalDomE A ∧ (∀ x ∈ A, IsIntegral A₀ x) ∧
    ∀ Q : Ideal A, Q.IsPrime → PrimeOffZ K X π A Q → IsEtaleOverAt A₀ A (idealSet Q)

def EtaleOverCoarseAt (Y : Model k K) (B : Subalgebra k E) (P : Set E) : Prop :=
  ∃ A₀ : Subalgebra k K, IsAffineChart A₀ ∧ spec A₀ ⊆ Y ∧ ∃ g ∈ B, g ∉ P ∧
    Statement.mapToExtension K A₀ ≤ awayE B g ∧ IsEtaleOver (Statement.mapToExtension K A₀) (awayE B g)

def normE (C : Subalgebra k E) : Subalgebra k E :=
  (integralClosure C E).restrictScalars k ⊓ (IntermediateField.adjoin k (C : Set E)).toSubalgebra

def integralClosureIn (R : Subalgebra k K) (L : IntermediateField k E) : Subalgebra k E :=
  (integralClosure (Statement.mapToExtension K R) E).restrictScalars k ⊓ L.toSubalgebra

def fixedSubalgebra (B : Subalgebra k E) (S : Subgroup (E ≃ₐ[K] E)) : Subalgebra k E :=
  B ⊓ (IntermediateField.fixedField S).toSubalgebra.restrictScalars k

def IsEtaleChart (CS : ChartFamily k E) (B : Subalgebra k E) : Prop :=
  IsNormalDomE B ∧ (∀ a : K, (a : E) ∈ fracE B) ∧
  ∀ Q : Ideal B, Q.IsPrime → ∃ c : CS.ι, ∃ σ : E ≃ₐ[K] E, ∃ B'' : Subalgebra k E,
    ∃ Q'' : Ideal B'', Q''.IsPrime ∧ B ≤ B'' ∧ autImage K σ (CS.chart c) ≤ B'' ∧ IsNormalDomE B'' ∧
      idealSet Q'' ∩ (B : Set E) = idealSet Q ∧ IsEtaleOverAt B B'' (idealSet Q'') ∧ IsEtaleOverAt (autImage K σ (CS.chart c)) B'' (idealSet Q'')

def IsSystemChart (CS : ChartFamily k E) (B : Subalgebra k E) : Prop :=
  ∃ c : CS.ι, ∃ σ : E ≃ₐ[K] E, ∃ g ∈ CS.chart c, g ≠ 0 ∧ B = autImage K σ (awayE (CS.chart c) g)

def CoversCoarse (Y : Model k K) (CS : ChartFamily k E) : Prop :=
  (∀ c (Q : Ideal (CS.chart c)), Q.IsPrime → ∃ R ∈ Y, LiesOverPoint K (CS.chart c) Q R) ∧
  ∀ R ∈ Y, ∃ c, ∃ Q : Ideal (CS.chart c), Q.IsPrime ∧ LiesOverPoint K (CS.chart c) Q R

def IsIdealSheaf (CS : ChartFamily k E) (j : Subalgebra k E → Set E) : Prop :=
  (∀ B, IsEtaleChart K CS B → IsSystemChart K CS B → (∃ I : Ideal B, j B = idealSet I) ∧ ∃ f ∈ j B, f ≠ 0) ∧
  ((∀ B, IsEtaleChart K CS B → IsSystemChart K CS B → ∀ g ∈ B, g ≠ 0 → j (awayE B g) = spanIn (awayE B g) (j B)) ∧
    ∀ B B', IsEtaleChart K CS B → IsEtaleChart K CS B' → IsSystemChart K CS B → IsSystemChart K CS B' →
      ∀ (B'' : Subalgebra k E) (Q'' : Ideal B''), Q''.IsPrime → IsNormalDomE B'' → IsEtaleOverAt B B'' (idealSet Q'') →
        IsEtaleOverAt B' B'' (idealSet Q'') →
        spanIn (locE B'' Q'') (j B) = spanIn (locE B'' Q'') (j B')) ∧
  ∀ (σ : E ≃ₐ[K] E) B, IsEtaleChart K CS B → IsSystemChart K CS B → j (autImage K σ B) = σ '' j B

abbrev CoverGoodness (k E : Type u) [Field k] [Field E] [Algebra k E] : Type u :=
  (K : IntermediateField k E) → Submodule K (Derivation k K K) → Model k K → IdealSheaf k K → Subalgebra k E → Prop

structure ChartSystem (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    extends ChartFamily k E where
  admissibleCover : ι → Subalgebra k E
  base : ι → Subalgebra k K

def IsCoveredPair (Good : CoverGoodness k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (V Y : Model k K) (CS : ChartSystem k E K) : Prop :=
  (∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) ∧ IsNormalVariety X ∧ IsCoherentIdeal X π ∧
  (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace V W) ∧ (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) ∧
  (∀ R ∈ Y, ∃ R' ∈ V, Dominates R R') ∧ (∀ R ∈ Y, PointOffZ K X π R → R ∈ V) ∧ (∀ R ∈ V, PointOffZ K X π R → R ∈ Y) ∧
  (∀ c, IsAffineChart (CS.base c) ∧ spec (CS.base c) ⊆ V ∧
    IsAdmissibleCoverE K X π (Statement.mapToExtension K (CS.base c)) (CS.admissibleCover c) ∧ Good K F X π (CS.admissibleCover c) ∧
    True ∧
    CS.admissibleCover c ≤ CS.chart c ∧ IsNormalDomE (CS.chart c) ∧
    ∀ Q : Ideal (CS.chart c), Q.IsPrime → PrimeOffZ K X π (CS.chart c) Q → IsEtaleOverAt (CS.admissibleCover c) (CS.chart c) (idealSet Q)) ∧
  CoversCoarse K Y CS.toChartFamily ∧
  (∀ c c' (σ : E ≃ₐ[K] E),
    (∀ P : Ideal (normE (Algebra.adjoin k ((CS.chart c : Set E) ∪ autImage K σ (CS.chart c')))), P.IsPrime →
      IsEtaleOverAt (CS.chart c) (normE (Algebra.adjoin k ((CS.chart c : Set E) ∪ autImage K σ (CS.chart c')))) (idealSet P) ∧
      IsEtaleOverAt (autImage K σ (CS.chart c')) (normE (Algebra.adjoin k ((CS.chart c : Set E) ∪ autImage K σ (CS.chart c')))) (idealSet P)) ∧
    ∀ P : Ideal (normE (Algebra.adjoin k ((CS.admissibleCover c : Set E) ∪ autImage K σ (CS.admissibleCover c')))), P.IsPrime →
      IsEtaleOverAt (CS.admissibleCover c) (normE (Algebra.adjoin k ((CS.admissibleCover c : Set E) ∪ autImage K σ (CS.admissibleCover c')))) (idealSet P) ∧
      IsEtaleOverAt (autImage K σ (CS.admissibleCover c')) (normE (Algebra.adjoin k ((CS.admissibleCover c : Set E) ∪ autImage K σ (CS.admissibleCover c')))) (idealSet P)) ∧
  (∀ c c' (Q : Ideal (CS.chart c)) (Q' : Ideal (CS.chart c')), Q.IsPrime → Q'.IsPrime → ∀ R ∈ Y,
    LiesOverPoint K (CS.chart c) Q R → LiesOverPoint K (CS.chart c') Q' R →
    ∃ σ : E ≃ₐ[K] E, ∃ A'' B'' : Subalgebra k E, ∃ Q'' : Ideal B'', Q''.IsPrime ∧
      CS.admissibleCover c ≤ A'' ∧ autImage K σ (CS.admissibleCover c') ≤ A'' ∧ A'' ≤ B'' ∧ CS.chart c ≤ B'' ∧ autImage K σ (CS.chart c') ≤ B'' ∧
      IsNormalDomE A'' ∧ IsNormalDomE B'' ∧
      idealSet Q'' ∩ (CS.chart c : Set E) = idealSet Q ∧ idealSet Q'' ∩ (autImage K σ (CS.chart c') : Set E) = σ '' idealSet Q' ∧
      IsEtaleOverAt (CS.chart c) B'' (idealSet Q'') ∧ IsEtaleOverAt (autImage K σ (CS.chart c')) B'' (idealSet Q'') ∧
      IsEtaleOverAt (CS.admissibleCover c) A'' (idealSet Q'' ∩ (A'' : Set E)) ∧ IsEtaleOverAt (autImage K σ (CS.admissibleCover c')) A'' (idealSet Q'' ∩ (A'' : Set E))) ∧
  ∀ c (Q : Ideal (CS.chart c)), Q.IsPrime → ∀ R ∈ Y, LiesOverPoint K (CS.chart c) Q R →
    ∃ M : Ideal (integralClosureIn K R (IntermediateField.adjoin k (CS.chart c : Set E))), M.IsMaximal ∧
      locE (CS.chart c) Q = locE (integralClosureIn K R (IntermediateField.adjoin k (CS.chart c : Set E))) M

structure ResolutionSequence (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E) where
  length : ℕ
  coarseSpace : ℕ → Model k K
  coarseIdeal : ℕ → IdealSheaf k K
  rootOrder : ℕ → ℕ
  integralClosureExponent : ℕ → ℕ
  charts : ℕ → ChartFamily k E
  center : ℕ → Subalgebra k E → Set E

def IsRootStep (CS CS' : ChartFamily k E) (j : Subalgebra k E → Set E) (e : ℕ) : Prop :=
  0 < e ∧
  (∀ c', ∃ B, IsEtaleChart K CS B ∧ IsSystemChart K CS B ∧ ∃ ph ∈ j B, ph ≠ 0 ∧ ∃ s : E, s ^ e = ph ∧
    CS'.chart c' = rootChart B (j B) ph s) ∧
  ∀ B, IsEtaleChart K CS B → IsSystemChart K CS B → ∀ ph ∈ j B, ph ≠ 0 → ∀ s : E, s ^ e = ph →
    IsEtaleChart K CS' (rootChart B (j B) ph s)

def LastStageGoodPointCharts (Good : CoverGoodness k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (S : ResolutionSequence k E K) : Prop :=
  ∀ x ∈ S.coarseSpace S.length, ∃ Bx : Subalgebra k E, ∃ Sx : Subgroup (E ≃ₐ[K] E),
    IsEtaleChart K (S.charts S.length) Bx ∧ (∀ σ ∈ Sx, autImage K σ Bx = Bx) ∧
    (∃! Q : Ideal Bx, Q.IsPrime ∧ LiesOverPoint K Bx Q x) ∧
    (∀ P : Ideal (fixedSubalgebra K Bx Sx), P.IsPrime → EtaleOverCoarseAt K (S.coarseSpace S.length) (fixedSubalgebra K Bx Sx) (idealSet P)) ∧
    IsAdmissibleCoverE K X π (fixedSubalgebra K Bx Sx) Bx ∧ Good K F X π Bx

def StagesAreNormalizedBlowups (X : Model k K) (π : IdealSheaf k K) (S : ResolutionSequence k E K) : Prop :=
  (∀ i ≤ S.length, (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace (S.coarseSpace i) W) ∧
    (∀ c, IsNormalDomE ((S.charts i).chart c)) ∧ CoversCoarse K (S.coarseSpace i) (S.charts i) ∧
    ∀ c (Q : Ideal ((S.charts i).chart c)), Q.IsPrime → PrimeOffZ K X π ((S.charts i).chart c) Q →
      EtaleOverCoarseAt K (S.coarseSpace i) ((S.charts i).chart c) (idealSet Q)) ∧
  ∀ i < S.length, IsIdealSheaf K (S.charts i) (S.center i) ∧ IsCoherentIdeal (S.coarseSpace i) (S.coarseIdeal i) ∧ S.coarseSpace (i + 1) = normalizedBlowup (S.coarseSpace i) (S.coarseIdeal i) ∧
    0 < S.integralClosureExponent i ∧
    (∀ B, IsEtaleChart K (S.charts i) B → IsSystemChart K (S.charts i) B →
      integralClosureIdeal B (idealOnChart K (S.coarseSpace i) (S.coarseIdeal i) B) ∩ (B : Set E) =
        integralClosureIdeal B (((Submodule.span B (S.center i B)) ^ (S.integralClosureExponent i) : Submodule B E) : Set E) ∩ (B : Set E)) ∧
    ∀ R ∈ S.coarseSpace i, ((1 : K) ∉ S.coarseIdeal i R ↔
      ∃ c, ∃ Q : Ideal ((S.charts i).chart c), Q.IsPrime ∧ LiesOverPoint K ((S.charts i).chart c) Q R ∧ S.center i ((S.charts i).chart c) ⊆ idealSet Q)

def nonEtaleLocus (CS : ChartSystem k E K) (Y : Model k K) : Set (Subalgebra k K) :=
  {R | R ∈ Y ∧ ∃ c, ∃ Q : Ideal (CS.chart c), Q.IsPrime ∧ LiesOverPoint K (CS.chart c) Q R ∧ ¬ IsEtaleOverAt (CS.admissibleCover c) (CS.chart c) (idealSet Q)}

def CenterOverNonEtaleLocus (X : Model k K) (π : IdealSheaf k K) (CS : ChartSystem k E K) (S : ResolutionSequence k E K) : Prop :=
  (∀ i < S.length, ∀ B, IsEtaleChart K (S.charts i) B → IsSystemChart K (S.charts i) B → ∀ Q : Ideal B, Q.IsPrime → S.center i B ⊆ idealSet Q →
    ∀ R₀ ∈ S.coarseSpace 0, LiesOverPoint K B Q R₀ → R₀ ∈ nonEtaleLocus K CS (S.coarseSpace 0)) ∧
  ∀ R ∈ nonEtaleLocus K CS (S.coarseSpace 0), ¬ PointOffZ K X π R

def StepIsoWhereCenterUnit (S : ResolutionSequence k E K) : Prop :=
  ∀ i < S.length, ∀ B, IsEtaleChart K (S.charts i) B → IsSystemChart K (S.charts i) B → ∀ g ∈ B, g ≠ 0 → (1 : E) ∈ spanIn (awayE B g) (S.center i B) →
    IsEtaleChart K (S.charts (i + 1)) (awayE B g)

def LogTangentPreservesStages (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (S : ResolutionSequence k E K) : Prop :=
  ∀ B, IsEtaleChart K (S.charts 0) B → ∀ θ ∈ foliationLogTangent K F X π B, ∀ i ≤ S.length, ∀ Bi, IsEtaleChart K (S.charts i) Bi → B ≤ Bi →
    (∀ b ∈ Bi, θ b ∈ Bi) ∧ (∀ f ∈ idealOnChart K X π Bi, θ f ∈ idealOnChart K X π Bi) ∧
    (i < S.length → IsSystemChart K (S.charts i) Bi → ∀ f ∈ S.center i Bi, θ f ∈ S.center i Bi)

def ChartsQuasiFiniteSeparated (Y : Model k K) (C : ChartFamily k E) : Prop :=
  (∀ c (Q : Ideal (C.chart c)), Q.IsPrime → ∀ R ∈ Y, LiesOverPoint K (C.chart c) Q R →
    ∃ M : Ideal (integralClosureIn K R (IntermediateField.adjoin k (C.chart c : Set E))), M.IsMaximal ∧
      locE (C.chart c) Q = locE (integralClosureIn K R (IntermediateField.adjoin k (C.chart c : Set E))) M) ∧
  ∀ c c' (σ : E ≃ₐ[K] E) (P : Ideal (normE (Algebra.adjoin k ((C.chart c : Set E) ∪ autImage K σ (C.chart c'))))), P.IsPrime →
    IsEtaleOverAt (C.chart c) (normE (Algebra.adjoin k ((C.chart c : Set E) ∪ autImage K σ (C.chart c')))) (idealSet P) ∧
    IsEtaleOverAt (autImage K σ (C.chart c')) (normE (Algebra.adjoin k ((C.chart c : Set E) ∪ autImage K σ (C.chart c')))) (idealSet P)

def StagesQuasiFiniteSeparated (S : ResolutionSequence k E K) : Prop :=
  ∀ i ≤ S.length, ChartsQuasiFiniteSeparated K (S.coarseSpace i) (S.charts i)

end WithK

def RootStackResolutionInCharts (k E : Type u) [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS →
    ∃ S : ResolutionSequence k E K, S.coarseSpace 0 = Y ∧ S.charts 0 = CS.toChartFamily ∧
      (∀ i < S.length, IsRootStep K (S.charts i) (S.charts (i + 1)) (S.center i) (S.rootOrder i)) ∧
      LastStageGoodPointCharts K Good F X π S ∧ StagesAreNormalizedBlowups K X π S ∧ CenterOverNonEtaleLocus K X π CS S ∧ StepIsoWhereCenterUnit K S ∧ LogTangentPreservesStages K F X π S ∧
      StagesQuasiFiniteSeparated K S

end Foliation.AllRanks.Global.Stages
