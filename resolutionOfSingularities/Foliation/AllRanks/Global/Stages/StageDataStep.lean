import Foliation.AllRanks.Global.Stages.PresentationsAndZigzags

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Polynomial

structure StageDatum (E : Type u) [Field E] (A : Type v) [CommRing A] (n : ℕ) where
  M : Type v
  [ring : CommRing M]
  Δ : DerivationDatum M
  σ0 : MvPolynomial (Fin n) A →+* M
  π : M →+* E
  rootProduct : M

attribute [instance] StageDatum.ring

variable {E : Type u} [Field E]

def StageDatum.IsStage {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (D : StageDatum E A n) (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)) (pi : Ideal A)
    (b : Fin n → B) (jB : B →+* E) : Prop :=
  D.Δ.IsLieDatum ∧
  (∃ hr : D.Δ.rank = ρ + n,
    (∃ g : Matrix (Fin (ρ + n)) (Fin (ρ + n)) (Localization.Away D.rootProduct), IsUnit g.det ∧
      ∀ i f, algebraMap D.M (Localization.Away D.rootProduct) (D.Δ.derivation (Fin.cast hr.symm i) (D.σ0 f)) =
        ∑ j, g i j * algebraMap D.M (Localization.Away D.rootProduct) (D.σ0 (D0 j f)))) ∧
  @Algebra.FiniteType (MvPolynomial (Fin n) A) D.M _ _ D.σ0.toAlgebra ∧
  D.π D.rootProduct ≠ 0 ∧
  (∀ i, ∀ f ∈ pi.map (D.σ0.comp MvPolynomial.C), D.Δ.derivation i f ∈ pi.map (D.σ0.comp MvPolynomial.C)) ∧
  D.π.comp D.σ0 = jB.comp (MvPolynomial.aeval (R := A) b).toRingHom ∧
  D.Δ.ideal ≤ RingHom.ker D.π ∧
  (∀ m, IsAlgebraic (Subfield.closure (Set.range jB)) (D.π m)) ∧
  (∃ g : D.M, g ∉ RingHom.ker D.π ∧
    @Algebra.Etale (MvPolynomial (Fin n) A) (Localization.Away g) _ _
      ((algebraMap D.M (Localization.Away g)).comp D.σ0).toAlgebra) ∧
  (∀ y ∈ RingHom.ker D.π, ∃ u ∉ RingHom.ker D.π, u * y ∈ D.Δ.ideal)

def StageInvAllOnes : Prop :=
  ∀ {E : Type u} [Field E] {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (δ : Fin ρ → IntDerivation A) (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A) (b : Fin n → B) (jB : B →+* E),
    IsLogDerivationPair δ cT pi b → Function.Injective jB →
    ∀ D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A), IsPresentationAction δ D0 →
    ∀ D : StageDatum E A n, D.IsStage D0 pi b jB →
      D.Δ.invariantAt (RingHom.ker D.π) = List.replicate n 1

def initialStage {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (cT : Fin ρ → Fin ρ → Fin ρ → A) (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)) (b : Fin n → B)
    (jB : B →+* E) : StageDatum E A n :=
  ⟨MvPolynomial (Fin n) A, presentationDatum cT D0 b, RingHom.id _, jB.comp (MvPolynomial.aeval (R := A) b).toRingHom, 1⟩

def InitialStageIsStage : Prop :=
  ∀ {E : Type u} [Field E] {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (δ : Fin ρ → IntDerivation A) (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A) (b : Fin n → B) (jB : B →+* E),
    IsLogDerivationPair δ cT pi b → Function.Injective jB →
    ∀ D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A), IsPresentationAction δ D0 →
      (initialStage cT D0 b jB).IsStage D0 pi b jB

def StageLocalizationIsStage : Prop :=
  ∀ {E : Type u} [Field E] {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (pi : Ideal A) (b : Fin n → B) (jB : B →+* E) (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A))
    (D : StageDatum E A n), D.IsStage D0 pi b jB → ∀ h : D.M, ∀ hh : D.π h ≠ 0,
    ∀ Dh : Fin D.Δ.rank → IntDerivation (Localization.Away h), D.Δ.CompatibleDerivations (algebraMap D.M (Localization.Away h)) Dh →
      (⟨Localization.Away h, D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh,
        (algebraMap D.M (Localization.Away h)).comp D.σ0,
        IsLocalization.Away.lift h (g := D.π) (isUnit_iff_ne_zero.mpr hh),
        algebraMap D.M (Localization.Away h) D.rootProduct⟩ : StageDatum E A n).IsStage D0 pi b jB

def ExistsChartInputCover : Prop :=
  ∀ v : List ℚ, ∃ w N : ℕ, 1 ≤ w ∧ 1 ≤ N ∧
    ∀ {M : Type v} [CommRing M] (Δ : DerivationDatum M), Δ.IsLieDatum →
      ∀ q : Ideal M, q.IsPrime → ¬ (Δ.ideal ≤ q ∧ InvariantLexLt v (Δ.invariantAt q)) →
        (∃ h ∉ q, ∀ P : Ideal M, P.IsPrime → Δ.ideal ≤ P → h ∉ P → InvariantLexLt (Δ.invariantAt P) v) ∨
        (Δ.ideal ≤ q ∧ Δ.invariantAt q = v ∧ ∃ h ∉ q, ∃ Dh : Fin Δ.rank → IntDerivation (Localization.Away h),
          Δ.CompatibleDerivations (algebraMap M (Localization.Away h)) Dh ∧
          ∃ ci : BlowupChartData (Localization.Away h) Δ.rank,
            ci.ChartHypotheses (Δ.baseChange (algebraMap M (Localization.Away h)) Dh) rfl v ∧ ci.denominator = w ∧ ci.exponent = N)

def adjoinRootAndQuotients {M : Type v} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (π : M →+* E) (t : E) : Subalgebra ℤ E :=
  Algebra.adjoin ℤ (Set.range π ∪ {t} ∪ {z | ∃ f ∈ ci.reesIdeal ci.exponent, z = π f * (π ci.radicand)⁻¹})

def StepOnContactChart : Prop :=
  ∀ {E : Type u} [Field E] {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (δ : Fin ρ → IntDerivation A) (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A) (b : Fin n → B) (jB : B →+* E),
    IsLogDerivationPair δ cT pi b → Function.Injective jB →
    ∀ D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A), IsPresentationAction δ D0 →
    ∀ D : StageDatum E A n, D.IsStage D0 pi b jB →
    ∀ {r : ℕ} (hr : D.Δ.rank = r) (ci : BlowupChartData D.M r) (v : List ℚ), ci.ChartHypotheses D.Δ hr v →
    D.π ci.radicand ≠ 0 → ∀ t : E, t ^ (ci.denominator * ci.exponent) = D.π ci.radicand →
    ∃ π1 : ci.chartRing →+* E, (∀ f, π1 (algebraMap D.M ci.chartRing f) = D.π f) ∧ π1 ci.radicalInChart = t ∧
      (∀ π1' : ci.chartRing →+* E, (∀ f, π1' (algebraMap D.M ci.chartRing f) = D.π f) → π1' ci.radicalInChart = t → π1' = π1) ∧
      (∀ (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway), ci.IsActionExtension D.Δ hr Dt → ∀ D1 : DerivationDatum ci.chartRing, ci.IsChartDatum D.Δ hr Dt D1 →
        (⟨ci.chartRing, D1, (algebraMap D.M ci.chartRing).comp D.σ0, π1, algebraMap D.M ci.chartRing D.rootProduct * ci.radicalInChart⟩ :
          StageDatum E A n).IsStage D0 pi b jB ∧
        ∀ q1 : Ideal ci.chartRing, q1.IsPrime → RingHom.ker π1 ≤ q1 → InvariantLexLt (D1.invariantAt q1) v) ∧
      (Set.range D.π ∪ {t} ∪ {z | ∃ f ∈ ci.reesIdeal ci.exponent, z = D.π f * (D.π ci.radicand)⁻¹}) ⊆ Set.range π1 ∧
      ∀ m, IsIntegral (adjoinRootAndQuotients ci D.π t) (π1 m)

def StepOnTrivialChart : Prop :=
  ∀ {E : Type u} [Field E] {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (δ : Fin ρ → IntDerivation A) (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A) (b : Fin n → B) (jB : B →+* E),
    IsLogDerivationPair δ cT pi b → Function.Injective jB →
    ∀ D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A), IsPresentationAction δ D0 →
    ∀ D : StageDatum E A n, D.IsStage D0 pi b jB → ∀ (v : List ℚ) (e : ℕ), 1 ≤ e →
    (∀ P : Ideal D.M, P.IsPrime → D.Δ.ideal ≤ P → InvariantLexLt (D.Δ.invariantAt P) v) →
    ∀ D1 : Fin D.Δ.rank → IntDerivation (RootAdjoinedRing e (1 : D.M)), D.Δ.CompatibleDerivations (algebraMap D.M (RootAdjoinedRing e (1 : D.M))) D1 →
    ∃ π1 : RootAdjoinedRing e (1 : D.M) →+* E, (∀ f, π1 (algebraMap D.M _ f) = D.π f) ∧ π1 (adjoinedRoot e (1 : D.M)) = 1 ∧
      (⟨RootAdjoinedRing e (1 : D.M), D.Δ.baseChange (algebraMap D.M (RootAdjoinedRing e (1 : D.M))) D1,
        (algebraMap D.M (RootAdjoinedRing e (1 : D.M))).comp D.σ0, π1, algebraMap D.M _ D.rootProduct⟩ :
          StageDatum E A n).IsStage D0 pi b jB ∧
      ∀ q1 : Ideal (RootAdjoinedRing e (1 : D.M)), q1.IsPrime →
        (D.Δ.baseChange (algebraMap D.M (RootAdjoinedRing e (1 : D.M))) D1).ideal ≤ q1 →
        InvariantLexLt ((D.Δ.baseChange (algebraMap D.M (RootAdjoinedRing e (1 : D.M))) D1).invariantAt q1) v

def LiftInValuationSpan {M : Type v} [CommRing M] (Δ : DerivationDatum M) (π : M →+* E) (θ : Derivation ℤ E E)
    (Ov : ValuationSubring E) : Prop :=
  ∃ η : Fin Δ.rank → E, (∀ j, η j ∈ Ov) ∧ ∀ f : M, ∑ j, η j * π (Δ.derivation j f) = θ (π f)

def LiftInValuationSpanStep : Prop :=
  ∀ {E : Type u} [Field E] {M : Type v} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r)
    (ci : BlowupChartData M r) (v : List ℚ), ci.ChartHypotheses Δ hr v →
    ∀ (π : M →+* E) (π1 : ci.chartRing →+* E), (∀ f, π1 (algebraMap M ci.chartRing f) = π f) → π1 ci.radicalInChart ≠ 0 →
    ∀ (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway), ci.IsActionExtension Δ hr Dt → ∀ D1 : DerivationDatum ci.chartRing, ci.IsChartDatum Δ hr Dt D1 →
    ∀ (Ov : ValuationSubring E), (∀ m, π1 m ∈ Ov) →
    ∀ θ : Derivation ℤ E E, (∀ g ∈ Ov, ∃ h ∈ Ov, θ g = g * h) →
      LiftInValuationSpan Δ π θ Ov → LiftInValuationSpan D1 π1 θ Ov

def FinishedFieldsPreserveKernel : Prop :=
  ∀ {E : Type u} [Field E] {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (δ : Fin ρ → IntDerivation A) (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A) (b : Fin n → B) (jB : B →+* E),
    IsLogDerivationPair δ cT pi b → Function.Injective jB →
    ∀ D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A), IsPresentationAction δ D0 →
    ∀ D : StageDatum E A n, D.IsStage D0 pi b jB →
    ∀ xs, D.Δ.IsCompleteContactSystem (RingHom.ker D.π) xs →
      xs.length = n ∧ (∀ x ∈ xs, x ∈ D.Δ.ideal) ∧
      ∀ η ∈ D.Δ.fieldsVanishingOn xs, ∀ f ∈ RingHom.ker D.π, D.Δ.action η f ∈ RingHom.ker D.π

end Foliation.AllRanks.Global.Stages

end
