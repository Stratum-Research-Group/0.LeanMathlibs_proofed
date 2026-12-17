import Foliation.AllRanks.Resolution.DatumInvariant
namespace Foliation.AllRanks.Resolution end Foliation.AllRanks.Resolution

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.AnyUniverse

open Polynomial

def ContactsLeRankAndRunExists : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M), Δ.IsLieDatum → q.IsPrime → Δ.ideal ≤ q →
    (∀ xs, Δ.IsContactSystem q xs → xs.length ≤ Δ.rank ∧
      ∃ u ∉ q, ∃ Y : Fin xs.length → Fin Δ.rank → M,
        ∀ l i, Δ.action (Y l) (xs.get i) = if l = i then u else 0) ∧
    ∃ xs, Δ.IsCompleteContactSystem q xs ∧ xs.length ≤ Δ.rank

def ReesClosureFG : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M), Δ.IsLieDatum → q.IsPrime → Δ.ideal ≤ q →
    ∀ xs, Δ.IsContactSystem q xs → ∀ a : WithTop ℚ, 0 < a →
      ∃ T : Finset (M × ℚ), PositiveDegreeGens (T : Set (M × ℚ)) ∧ ∀ e, reesOfGens (T : Set (M × ℚ)) e = Δ.stageCoeffRees q xs a e

def FreeBasisAdaptedToContacts : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M), Δ.IsLieDatum → q.IsPrime → Δ.ideal ≤ q →
    ∀ xs, Δ.IsContactSystem q xs →
      ∃ u ∉ q, ∃ Y : Fin xs.length → Fin Δ.rank → M, ∃ β : Fin (Δ.rank - xs.length) → Fin Δ.rank → M,
        (∀ l i, Δ.action (Y l) (xs.get i) = if l = i then u else 0) ∧
        (∀ t, β t ∈ Δ.fieldsVanishingOn xs) ∧
        (∀ η ∈ Δ.fieldsVanishingOn xs, ∃ n : ℕ, ∃ c : Fin (Δ.rank - xs.length) → M, u ^ n • η = ∑ t, c t • β t) ∧
        (∀ η : Fin Δ.rank → M, ∃ n : ℕ, ∃ c : Fin xs.length → M, ∃ d : Fin (Δ.rank - xs.length) → M,
          u ^ n • η = ∑ l, c l • Y l + ∑ t, d t • β t) ∧
        (∀ c : Fin xs.length → M, ∀ d : Fin (Δ.rank - xs.length) → M,
          ∑ l, c l • Y l + ∑ t, d t • β t = 0 → ∃ n : ℕ, (∀ l, u ^ n * c l = 0) ∧ ∀ t, u ^ n * d t = 0)

def ReesClosureIsLeastStable : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M), Δ.IsLieDatum → q.IsPrime → Δ.ideal ≤ q →
    ∀ xs, Δ.IsContactSystem q xs → ∀ a : WithTop ℚ, 0 < a →
      (IsReesFiltration (Δ.stageCoeffRees q xs a) ∧ (∀ e, Δ.stageRees q xs e ≤ Δ.stageCoeffRees q xs a e) ∧
        (∀ η ∈ Δ.fieldsVanishingOn xs, Δ.HasDegree (Δ.stageCoeffRees q xs a) η (recipWithTop a)) ∧
        ∀ C' : ℚ → Ideal M, IsReesFiltration C' → (∀ e, Δ.stageRees q xs e ≤ C' e) →
          (∀ η ∈ Δ.fieldsVanishingOn xs, Δ.HasDegree C' η (recipWithTop a)) → ∀ e, Δ.stageCoeffRees q xs a e ≤ C' e) ∧
      (∀ a' : WithTop ℚ, a ≤ a' → ∀ e, Δ.stageCoeffRees q xs a e ≤ Δ.stageCoeffRees q xs a' e) ∧
      (Δ.stageInvariant q xs ≤ a → ∀ k < xs.length,
        Δ.StableAt q (Δ.stageCoeffRees q xs a) (Δ.fieldsVanishingOn (xs.drop (k + 1))) (recipWithTop (Δ.stageInvariant q (xs.drop k))))

def _root_.Foliation.AllRanks.Resolution.NextOrderAndContactExist' : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M), Δ.IsLieDatum → q.IsPrime → Δ.ideal ≤ q →
    ∀ xs, Δ.IsContactSystem q xs →
      (Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q = ∅ ∨ ∃ ρ, IsLeast (Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q) ρ) ∧
      Δ.NontrivialStableAt q xs (Δ.stageRees q xs) ∧
      (∀ a : WithTop ℚ, 0 < a → (FiltrationNontrivialAt q (Δ.stageCoeffRees q xs a) ↔ a ≤ Δ.nextStageInvariant q xs)) ∧
      max (Δ.stageInvariant q xs) 1 ≤ Δ.nextStageInvariant q xs ∧
      (Δ.nextStageInvariant q xs ≠ ⊤ → ∃ x, Δ.IsContactSystem q (x :: xs)) ∧
      Δ.NontrivialStableAt q xs (Δ.stageCoeffRees q xs (Δ.nextStageInvariant q xs)) ∧
      Δ.StableAt q (Δ.stageCoeffRees q xs (Δ.nextStageInvariant q xs)) (Δ.fieldsVanishingOn xs) (recipWithTop (Δ.nextStageInvariant q xs))

def StageAlgebraEqInitialOfOrdersEqOne : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M), Δ.IsLieDatum → q.IsPrime → Δ.ideal ≤ q →
    ∀ xs, Δ.IsContactSystem q xs → (∀ b ∈ Δ.invariantList q xs, b = 1) → ∀ e, Δ.stageRees q xs e = Δ.stageRees q [] e

def InvariantIndependentOfContacts : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M), Δ.IsLieDatum → q.IsPrime → Δ.ideal ≤ q →
    (∀ xs xs', Δ.IsContactSystem q xs → Δ.IsContactSystem q xs' → xs.length = xs'.length →
      Δ.invariantList q xs = Δ.invariantList q xs' ∧ FiltrationEqAt q (Δ.stageRees q xs) (Δ.stageRees q xs') ∧ Δ.nextStageInvariant q xs = Δ.nextStageInvariant q xs' ∧
      ∀ a : WithTop ℚ, Δ.stageInvariant q xs ≤ a → FiltrationEqAt q (Δ.stageCoeffRees q xs a) (Δ.stageCoeffRees q xs' a)) ∧
    (∀ xs, Δ.IsCompleteContactSystem q xs → Δ.invariantAt q = Δ.invariantList q xs ∧ FiltrationEqAt q (Δ.terminalReesAt q) (Δ.terminalRees q xs))

def InvariantIndependentOfGenerators : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M) (G : Set (Fin Δ.rank → M))
    (S S' : Set (M × ℚ)), q.IsPrime → PositiveDegreeGens S → PositiveDegreeGens S' →
    (Prod.snd '' S).Finite → (Prod.snd '' S').Finite → (∀ e, reesOfGens S e = reesOfGens S' e) →
    Δ.nextInvariant G S q = Δ.nextInvariant G S' q ∧
      ∀ ι : ℚ, 0 ≤ ι → ∀ e, reesOfGens (Δ.coeffGens G S ι) e = reesOfGens (Δ.coeffGens G S' ι) e

def InvariantBaseChange : Prop :=
  ∀ {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (σ : M →+* M') (D' : Fin Δ.rank → IntDerivation M')
    (q : Ideal M) (q' : Ideal M'),
    Δ.IsLieDatum → (Δ.baseChange σ D').IsLieDatum → Δ.CompatibleDerivations σ D' → q.IsPrime → Δ.ideal ≤ q →
    q'.IsPrime → q'.comap σ = q →
    (∀ xs, Δ.IsCompleteContactSystem q xs → (Δ.baseChange σ D').IsCompleteContactSystem q' (xs.map σ) ∧
      (Δ.baseChange σ D').invariantList q' (xs.map σ) = Δ.invariantList q xs) ∧
    (Δ.baseChange σ D').invariantAt q' = Δ.invariantAt q ∧
    FiltrationEqAt q' ((Δ.baseChange σ D').terminalReesAt q') (fun e => (Δ.terminalReesAt q e).map σ)

def _root_.Foliation.AllRanks.Resolution.InvariantEqOneConsOfRestriction' : Prop :=
  ∀ {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (x : M) (Y : Fin Δ.rank → M)
    (Δ' : DerivationDatum M') (π : M →+* M') (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M')) (q : Ideal M),
    Δ.IsLieDatum → Δ'.IsLieDatum → IsRestrictionDatum Δ x Y Δ' π ρ → q.IsPrime → Δ.ideal ≤ q →
    Δ.nextStageInvariant q [] = 1 ∧ Δ.IsContactSystem q [x] ∧ (∀ e, Δ.stageRees q [x] e = Δ.stageRees q [] e) ∧
    Δ.invariantAt q = 1 :: Δ'.invariantAt (q.map π) ∧
    FiltrationEqAt (q.map π) (Δ'.terminalReesAt (q.map π)) (fun e => (Δ.terminalReesAt q e).map π)

def PolynomialExtensionRestrictsToBase : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (g : M), Δ.IsLieDatum →
    (polynomialDatum Δ g).IsLieDatum ∧
    IsRestrictionDatum (polynomialDatum Δ g) (X - Polynomial.C g) (Pi.single (Fin.last Δ.rank) 1) Δ
      (Polynomial.evalRingHom g) (polynomialDatumRestrict Δ g)

def LocalizedHypersurfaceRestrictsToEtale : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (h : M[X]) (Db : Fin (Δ.rank + 1) → IntDerivation (AwayDerivative h))
    (Dq : Fin Δ.rank → IntDerivation (StandardEtaleQuotient h)),
    Δ.IsLieDatum →
    (∀ p : M[X], Db (Fin.last Δ.rank) (algebraMap M[X] (AwayDerivative h) p) =
      algebraMap M[X] (AwayDerivative h) (derivative p)) →
    (∀ (i : Fin Δ.rank) (p : M[X]), Db i.castSucc (algebraMap M[X] (AwayDerivative h) p) =
      algebraMap M[X] (AwayDerivative h) (derivationCoeffwise (Δ.derivation i) p)) →
    Δ.CompatibleDerivations (algebraMap M (StandardEtaleQuotient h)) Dq →
    (standardEtaleDatum Δ h Db).IsLieDatum ∧ (Δ.baseChange (algebraMap M (StandardEtaleQuotient h)) Dq).IsLieDatum ∧
    IsRestrictionDatum (standardEtaleDatum Δ h Db) (algebraMap M[X] (AwayDerivative h) h) (standardEtaleTransversalField Δ h)
      (Δ.baseChange (algebraMap M (StandardEtaleQuotient h)) Dq) (Ideal.Quotient.mk _) (standardEtaleRestrict Δ h)

def SymmetryHasDegreeZero : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M), Δ.IsLieDatum → q.IsPrime → Δ.ideal ≤ q →
    ∀ Θ : Fin Δ.rank → M, (∀ f ∈ Δ.ideal, Δ.action Θ f ∈ Δ.ideal) →
      (∀ xs, Δ.IsContactSystem q xs → Δ.HasDegreeAt q (Δ.stageRees q xs) Θ 0 ∧
        (Δ.nextStageInvariant q xs = ⊤ → Δ.HasDegreeAt q (Δ.terminalRees q xs) Θ 0)) ∧ Δ.HasDegreeAt q (Δ.terminalReesAt q) Θ 0

def InvariantUpperSemicontinuous : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M), Δ.IsLieDatum →
    (∀ I : Ideal M, Δ.ideal ≤ I → (∃ P : Ideal M, P.IsPrime ∧ I ≤ P) →
      ∃ v, (∃ P : Ideal M, P.IsPrime ∧ I ≤ P ∧ Δ.invariantAt P = v) ∧
        ∀ P : Ideal M, P.IsPrime → I ≤ P → InvariantLexLe (Δ.invariantAt P) v) ∧
    (∀ v, IsClosed {P : PrimeSpectrum M | Δ.ideal ≤ P.asIdeal ∧ InvariantLexLe v (Δ.invariantAt P.asIdeal)}) ∧
    (∀ q : Ideal M, q.IsPrime → Δ.ideal ≤ q → ∀ xs, Δ.IsCompleteContactSystem q xs →
      ∃ h ∉ q, ∀ P : Ideal M, P.IsPrime → Δ.ideal ≤ P → h ∉ P →
        InvariantLexLe (Δ.invariantAt P) (Δ.invariantAt q) ∧
        (Δ.invariantAt P = Δ.invariantAt q → Δ.IsCompleteContactSystem P xs ∧ Δ.stageGens P xs = Δ.stageGens q xs ∧ FiltrationEqAt P (Δ.terminalRees q xs) (Δ.terminalReesAt P)) ∧
        (InvariantLexLt (Δ.invariantAt P) (Δ.invariantAt q) → FiltrationTrivialAt P (Δ.terminalRees q xs)))

def InvariantValuesWellOrdered : Prop :=
  ∀ r : ℕ, ∃ W : Set (List ℚ), W.WellFoundedOn InvariantLexLt ∧
    ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M), Δ.rank = r → Δ.IsLieDatum → q.IsPrime →
      Δ.ideal ≤ q → Δ.invariantAt q ∈ W

def PointwiseNearPrimeUniform : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M), Δ.IsLieDatum → q.IsPrime →
    (∀ (T : Finset (M × ℚ)) (T' : Set (M × ℚ)), FiltrationLeAt q (reesOfGens (T : Set (M × ℚ))) (reesOfGens T') →
      ∃ u ∉ q, ∀ e, ∀ y ∈ reesOfGens (T : Set (M × ℚ)) e, ∃ n : ℕ, u ^ n * y ∈ reesOfGens T' e) ∧
    (∀ (T : Finset (M × ℚ)) (ys : List M) (d : ℚ), 0 ≤ d →
      Δ.StableAt q (reesOfGens (T : Set (M × ℚ))) (Δ.fieldsVanishingOn ys) d →
      ∃ u ∉ q, ∀ η ∈ Δ.fieldsVanishingOn ys, ∀ e, ∀ y ∈ reesOfGens (T : Set (M × ℚ)) e,
        ∃ n : ℕ, u ^ n * Δ.action η y ∈ reesOfGens (T : Set (M × ℚ)) (e - d))

def FieldsExtendUniquelyToChart : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r) (v : List ℚ),
    ci.ChartHypotheses Δ hr v →
    (∃ Dt : Fin r → IntDerivation ci.AdjoinRadicalAway, ci.IsActionExtension Δ hr Dt) ∧
    (∀ Dt Dt' : Fin r → IntDerivation ci.AdjoinRadicalAway, ci.IsActionExtension Δ hr Dt → ci.IsActionExtension Δ hr Dt' → Dt = Dt') ∧
    (∀ Dt : Fin r → IntDerivation ci.AdjoinRadicalAway, ci.IsActionExtension Δ hr Dt → ∀ i,
      ((ci.denominator * ci.exponent : ℕ) : ci.AdjoinRadicalAway) * ci.toAdjoinRadicalAway ci.radicand * Dt i ci.radical = ci.radical * Dt i (ci.toAdjoinRadicalAway ci.radicand))

def BlowupChartIsDatum : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r) (v : List ℚ),
    ci.ChartHypotheses Δ hr v → ∀ Dt : Fin r → IntDerivation ci.AdjoinRadicalAway, ci.IsActionExtension Δ hr Dt →
    (∃ D1 : DerivationDatum ci.chartRing, ci.IsChartDatum Δ hr Dt D1 ∧ D1.IsLieDatum) ∧
    (∀ η ∈ ci.chartFields, ∃ m ∈ ci.chartRing, ci.actionLocal Dt η ci.radical = ci.radical * m) ∧
    (∀ j : Fin ci.numContacts, ∀ η ∈ Δ.fieldsVanishingOn ((List.ofFn ci.contact).take j).reverse,
      (fun i => ci.radical ^ ci.scaledWeight j * ci.toAdjoinRadicalAway (η (Fin.cast hr.symm i))) ∈ ci.chartFields) ∧
    (∀ η ∈ Δ.fieldsVanishingOn ci.contactList, (fun i => ci.toAdjoinRadicalAway (η (Fin.cast hr.symm i))) ∈ ci.chartFields) ∧
    (∀ c : Fin ci.numContacts → ci.AdjoinRadicalAway, ∀ θ ∈ ci.complementSpan,
      ((∑ l, c l • ci.fieldToLocal (ci.transversalField l)) + θ ∈ ci.chartFields ↔ ∀ l, ∃ m ∈ ci.chartRing, c l = ci.radical ^ ci.scaledWeight l * m)) ∧
    (∀ l, ci.chartContact l ∈ ci.chartRing)

def BlowupChartIndependentOfChoices : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r) (v : List ℚ),
    ci.ChartHypotheses Δ hr v →
    ci.chartRing = Algebra.adjoin M ({ci.radical} ∪ ci.weightedTransforms) ∧
    ∀ (x' : Fin ci.numContacts → M) (Y' : Fin ci.numContacts → Fin r → M) (β' : Fin ci.complementRank → Fin r → M)
      (SJ' : List (M × ℕ)),
      ({ci with contact := x', transversalField := Y', β := β', idealGens := SJ'} : BlowupChartData M r).ChartHypotheses Δ hr v →
      (∀ e, ({ci with contact := x', transversalField := Y', β := β', idealGens := SJ'} : BlowupChartData M r).reesIdeal e = ci.reesIdeal e) →
      (SetLike.coe ({ci with contact := x', transversalField := Y', β := β', idealGens := SJ'} : BlowupChartData M r).chartRing : Set ci.AdjoinRadicalAway) = ci.chartRing ∧
      (SetLike.coe ({ci with contact := x', transversalField := Y', β := β', idealGens := SJ'} : BlowupChartData M r).chartFields : Set (Fin r → ci.AdjoinRadicalAway))
        = ci.chartFields

def InvariantDropsOnBlowupChart : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r) (v : List ℚ),
    ci.ChartHypotheses Δ hr v → ∀ Dt : Fin r → IntDerivation ci.AdjoinRadicalAway, ci.IsActionExtension Δ hr Dt →
    ∀ D1 : DerivationDatum ci.chartRing, ci.IsChartDatum Δ hr Dt D1 →
      ∀ q1 : Ideal ci.chartRing, q1.IsPrime → D1.ideal ≤ q1 → InvariantLexLt (D1.invariantAt q1) v

def BlowupChartLocalizationWhereInvariantLess : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r) (v : List ℚ),
    ci.ChartHypotheses Δ hr v → ∀ q1 : Ideal ci.chartRing, q1.IsPrime → ci.chartIdeal Δ ≤ q1 →
      InvariantLexLt (Δ.invariantAt (q1.comap (algebraMap M ci.chartRing))) v →
      (∀ hs : ci.radical ∈ ci.chartRing, (⟨ci.radical, hs⟩ : ci.chartRing) ∉ q1) ∧
      (∃ u : ci.chartRing, u ∉ q1 ∧ ∃ m : ci.chartRing, (u : ci.AdjoinRadicalAway) * ci.radicalInv = m) ∧
      (∀ i : Fin r, ∃ u : ci.chartRing, u ∉ q1 ∧ (u : ci.AdjoinRadicalAway) • (Pi.single i 1 : Fin r → ci.AdjoinRadicalAway) ∈ ci.chartFields) ∧
      Δ.ideal.map (algebraMap M ci.chartRing) ≤ ci.chartIdeal Δ ∧
      (∀ y ∈ ci.chartIdeal Δ, ∃ u : ci.chartRing, u ∉ q1 ∧ u * y ∈ Δ.ideal.map (algebraMap M ci.chartRing))

def SymmetryLiftsToBlowupChart : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r) (v : List ℚ),
    ci.ChartHypotheses Δ hr v → ∀ Dt : Fin r → IntDerivation ci.AdjoinRadicalAway, ci.IsActionExtension Δ hr Dt →
    ∀ Θ : Fin Δ.rank → M, (∀ f ∈ Δ.ideal, Δ.action Θ f ∈ Δ.ideal) →
      (fun i => ci.toAdjoinRadicalAway (Θ (Fin.cast hr.symm i))) ∈ ci.chartFields ∧
      ∀ y ∈ ci.chartIdeal Δ, ∃ z ∈ ci.chartIdeal Δ,
        (z : ci.AdjoinRadicalAway) = ci.actionLocal Dt (fun i => ci.toAdjoinRadicalAway (Θ (Fin.cast hr.symm i))) (y : ci.AdjoinRadicalAway)

def BlowupChartBaseChange : Prop :=
  ∀ {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (σ : M →+* M') (D' : Fin Δ.rank → IntDerivation M')
    {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r) (v : List ℚ),
    ci.ChartHypotheses Δ hr v → (Δ.baseChange σ D').IsLieDatum → Δ.CompatibleDerivations σ D' →
    let ci' : BlowupChartData M' r := ⟨ci.numContacts, ci.complementRank, ci.invariant, σ ∘ ci.contact, fun l i => σ (ci.transversalField l i),
      fun t i => σ (ci.β t i), ci.denominator, ci.exponent, ci.scaledWeight, ci.idealGens.map (fun g => (σ g.1, g.2)), σ ci.radicand⟩
    ci'.ChartHypotheses (Δ.baseChange σ D') hr v ∧
    ∃ τL : ci.AdjoinRadicalAway →+* ci'.AdjoinRadicalAway, (∀ f, τL (ci.toAdjoinRadicalAway f) = ci'.toAdjoinRadicalAway (σ f)) ∧ τL ci.radical = ci'.radical ∧
      (∀ m ∈ ci.chartRing, τL m ∈ ci'.chartRing) ∧
      ∀ (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (Dt' : Fin r → IntDerivation ci'.AdjoinRadicalAway), ci.IsActionExtension Δ hr Dt →
        ci'.IsActionExtension (Δ.baseChange σ D') hr Dt' →
        ∀ (D1 : DerivationDatum ci.chartRing) (D1' : DerivationDatum ci'.chartRing), ci.IsChartDatum Δ hr Dt D1 →
          ci'.IsChartDatum (Δ.baseChange σ D') hr Dt' D1' →
          ∃ τ : ci.chartRing →+* ci'.chartRing, (∀ m, (τ m : ci'.AdjoinRadicalAway) = τL m) ∧
            ∃ h1 : D1'.rank = D1.rank, (∀ i f, D1'.derivation (Fin.cast h1.symm i) (τ f) = τ (D1.derivation i f)) ∧
              (∀ i j l, D1'.structConst (Fin.cast h1.symm i) (Fin.cast h1.symm j) (Fin.cast h1.symm l)
                = τ (D1.structConst i j l)) ∧ D1'.ideal = D1.ideal.map τ

def BlowupChartRestriction : Prop :=
  ∀ {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r)
    (ci : BlowupChartData M r) (v : List ℚ) (h0 : 0 < ci.numContacts),
    ci.ChartHypotheses Δ hr v → ci.contact ⟨0, h0⟩ ∈ Δ.ideal → ci.invariant ⟨0, h0⟩ = 1 →
    (∀ Dt : Fin r → IntDerivation ci.AdjoinRadicalAway, ci.IsActionExtension Δ hr Dt → ∀ D1 : DerivationDatum ci.chartRing, ci.IsChartDatum Δ hr Dt D1 →
      ∀ hx : ci.chartContact ⟨0, h0⟩ ∈ ci.chartRing, ∀ q1 : Ideal ci.chartRing, q1.IsPrime → D1.ideal ≤ q1 →
        (⟨ci.chartContact ⟨0, h0⟩, hx⟩ : ci.chartRing) ∈ q1 →
        (⟨ci.chartContact ⟨0, h0⟩, hx⟩ : ci.chartRing) ∈ D1.ideal ∧ D1.nextStageInvariant q1 [] = 1 ∧ D1.IsContactSystem q1 [⟨ci.chartContact ⟨0, h0⟩, hx⟩]) ∧
    ∀ (Δ' : DerivationDatum M') (π : M →+* M') (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M')) {r' : ℕ} (hr' : Δ'.rank = r')
      (ciM : BlowupChartData M' r'),
      Δ'.IsLieDatum → IsRestrictionDatum Δ (ci.contact ⟨0, h0⟩) (fun j => ci.transversalField ⟨0, h0⟩ (Fin.cast hr j)) Δ' π ρ →
      ciM.ChartHypotheses Δ' hr' v.tail → ciM.denominator = ci.denominator → ciM.exponent = ci.exponent → ciM.radicand = π ci.radicand →
      (∀ e, ciM.reesIdeal e = (ci.reesIdeal e).map π) →
      ∃ τL : ci.AdjoinRadicalAway →+* ciM.AdjoinRadicalAway, (∀ f, τL (ci.toAdjoinRadicalAway f) = ciM.toAdjoinRadicalAway (π f)) ∧ τL ci.radical = ciM.radical ∧
        (∀ m ∈ ci.chartRing, τL m ∈ ciM.chartRing) ∧ (∀ m' ∈ ciM.chartRing, ∃ m ∈ ci.chartRing, τL m = m') ∧
        (∀ m ∈ ci.chartRing, (τL m = 0 ↔ ∃ n : ℕ, ∃ y ∈ ci.chartRing, ci.radical ^ n * m = ci.chartContact ⟨0, h0⟩ * y)) ∧
        ∀ (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway), ci.IsActionExtension Δ hr Dt → ∀ D1 : DerivationDatum ci.chartRing, ci.IsChartDatum Δ hr Dt D1 →
        ∀ (DtM : Fin r' → IntDerivation ciM.AdjoinRadicalAway), ciM.IsActionExtension Δ' hr' DtM → ∀ D1M : DerivationDatum ciM.chartRing,
          ciM.IsChartDatum Δ' hr' DtM D1M → ∀ hx : ci.chartContact ⟨0, h0⟩ ∈ ci.chartRing,
          ∃ τ : ci.chartRing →+* ciM.chartRing, (∀ m, (τ m : ciM.AdjoinRadicalAway) = τL m) ∧ D1M.ideal = D1.ideal.map τ ∧
            ∃ ρ1 : (Fin D1.rank → ci.chartRing) → (Fin D1M.rank → ciM.chartRing),
              (∀ η', ∃ η ∈ D1.fieldsVanishingOn [⟨ci.chartContact ⟨0, h0⟩, hx⟩], ρ1 η = η') ∧
              (∀ η ∈ D1.fieldsVanishingOn [⟨ci.chartContact ⟨0, h0⟩, hx⟩], ∀ ζ ∈ D1.fieldsVanishingOn [⟨ci.chartContact ⟨0, h0⟩, hx⟩], ∀ f : ci.chartRing,
                ρ1 (fun i => f * η i + ζ i) = fun i => τ f * ρ1 η i + ρ1 ζ i) ∧
              (∀ η ∈ D1.fieldsVanishingOn [⟨ci.chartContact ⟨0, h0⟩, hx⟩], ∀ f : ci.chartRing, D1M.action (ρ1 η) (τ f) = τ (D1.action η f)) ∧
              (∀ η ∈ D1.fieldsVanishingOn [⟨ci.chartContact ⟨0, h0⟩, hx⟩], ρ1 η = 0 ↔
                ∃ n : ℕ, ∃ ζ ∈ D1.fieldsVanishingOn [⟨ci.chartContact ⟨0, h0⟩, hx⟩],
                  ∀ i, ci.radicalInChart ^ n * η i = (⟨ci.chartContact ⟨0, h0⟩, hx⟩ : ci.chartRing) * ζ i) ∧
              (∀ η ∈ D1.fieldsVanishingOn [⟨ci.chartContact ⟨0, h0⟩, hx⟩], ∀ ζ ∈ D1.fieldsVanishingOn [⟨ci.chartContact ⟨0, h0⟩, hx⟩],
                ρ1 (D1.bracket η ζ) = D1M.bracket (ρ1 η) (ρ1 ζ))

def BlowupChartsCommonRootExtension : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r)
    (v : List ℚ) (F' : M),
    ci.ChartHypotheses Δ hr v → ({ci with radicand := F'} : BlowupChartData M r).ChartHypotheses Δ hr v →
    ∀ u : ci.chartRing, (u : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway F' * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ)) →
    ∀ q1 : Ideal ci.chartRing, q1.IsPrime → u ∉ q1 →
    ∃ (φ1' : ({ci with radicand := F'} : BlowupChartData M r).chartRing →+* ci.UnitRootAlgebra u) (tinv : ci.UnitRootAlgebra u),
      (∃ Q : Ideal (ci.UnitRootAlgebra u), Q.IsPrime ∧ Q.comap (ci.unitRootAlgebraMap u) = q1) ∧
      ci.unitRoot u * tinv = 1 ∧ ci.unitRoot u ^ (ci.denominator * ci.exponent) = (ci.unitRootAlgebraMap u) u ∧
      (∀ f, (ci.unitRootAlgebraMap u) (algebraMap M ci.chartRing f) = φ1' (algebraMap M ({ci with radicand := F'} : BlowupChartData M r).chartRing f)) ∧
      φ1' ({ci with radicand := F'} : BlowupChartData M r).radicalInChart = (ci.unitRootAlgebraMap u) ci.radicalInChart * ci.unitRoot u ∧
      Subring.closure (Set.range (ci.unitRootAlgebraMap u) ∪ {ci.unitRoot u, tinv}) = Subring.closure (Set.range φ1' ∪ {ci.unitRoot u, tinv}) ∧
      Submodule.span (ci.UnitRootAlgebra u) {ζ : Fin r → ci.UnitRootAlgebra u | ∃ η : Fin r → ci.chartRing,
          (fun i => (η i : ci.AdjoinRadicalAway)) ∈ ci.chartFields ∧ ζ = fun i => (ci.unitRootAlgebraMap u) (η i)} =
        Submodule.span (ci.UnitRootAlgebra u) {ζ : Fin r → ci.UnitRootAlgebra u | ∃ η : Fin r → ({ci with radicand := F'} : BlowupChartData M r).chartRing,
          (fun i => (η i : ({ci with radicand := F'} : BlowupChartData M r).AdjoinRadicalAway)) ∈
            ({ci with radicand := F'} : BlowupChartData M r).chartFields ∧ ζ = fun i => φ1' (η i)} ∧
      (ci.chartIdeal Δ).map (ci.unitRootAlgebraMap u) = (({ci with radicand := F'} : BlowupChartData M r).chartIdeal Δ).map φ1' ∧
      ∀ (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (Dt' : Fin r → IntDerivation ({ci with radicand := F'} : BlowupChartData M r).AdjoinRadicalAway),
        ci.IsActionExtension Δ hr Dt → ({ci with radicand := F'} : BlowupChartData M r).IsActionExtension Δ hr Dt' →
        ∀ (D1 : DerivationDatum ci.chartRing) (D1' : DerivationDatum ({ci with radicand := F'} : BlowupChartData M r).chartRing),
          ci.IsChartDatum Δ hr Dt D1 → ({ci with radicand := F'} : BlowupChartData M r).IsChartDatum Δ hr Dt' D1' →
          ∀ (h : D1.rank = ci.numContacts + ci.complementRank) (h' : D1'.rank = ci.numContacts + ci.complementRank),
          ∃ DB : Fin (ci.numContacts + ci.complementRank) → IntDerivation (ci.UnitRootAlgebra u), ∀ i : Fin (ci.numContacts + ci.complementRank),
            (∀ m, DB i ((ci.unitRootAlgebraMap u) m) = (ci.unitRootAlgebraMap u) (D1.derivation (Fin.cast h.symm i) m)) ∧
            (∀ m', φ1' (D1'.derivation (Fin.cast h'.symm i) m') =
              Fin.addCases (motive := fun _ => ci.UnitRootAlgebra u) (fun l => ci.unitRoot u ^ ci.scaledWeight l) (fun _ => 1) i * DB i (φ1' m'))

def BlowupChartScaleWeight : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r)
    (v : List ℚ) (c : ℕ), 1 ≤ c → ci.ChartHypotheses Δ hr v →
    let ci' : BlowupChartData M r := {ci with denominator := c * ci.denominator, scaledWeight := (fun l => c * ci.scaledWeight l), idealGens := ci.idealGens.map (fun g => (g.1, c * g.2))}
    ci'.ChartHypotheses Δ hr v ∧
    ∃ τL : ci.AdjoinRadicalAway →+* ci'.AdjoinRadicalAway, (∀ f, τL (ci.toAdjoinRadicalAway f) = ci'.toAdjoinRadicalAway f) ∧ τL ci.radical = ci'.radical ^ c ∧
      (∀ m ∈ ci.chartRing, τL m ∈ ci'.chartRing) ∧
      ci'.chartRing = Algebra.adjoin M (τL '' (ci.chartRing : Set ci.AdjoinRadicalAway) ∪ {ci'.radical}) ∧
      Submodule.span ci'.chartRing ((fun η i => τL (η i)) '' (ci.chartFields : Set (Fin r → ci.AdjoinRadicalAway))) = ci'.chartFields ∧
      ci'.chartIdeal Δ = Ideal.span {m' : ci'.chartRing | ∃ m ∈ ci.chartIdeal Δ, (m' : ci'.AdjoinRadicalAway) = τL m} ∧
      ∀ (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (Dt' : Fin r → IntDerivation ci'.AdjoinRadicalAway), ci.IsActionExtension Δ hr Dt → ci'.IsActionExtension Δ hr Dt' →
        ∀ (D1 : DerivationDatum ci.chartRing) (D1' : DerivationDatum ci'.chartRing), ci.IsChartDatum Δ hr Dt D1 →
          ci'.IsChartDatum Δ hr Dt' D1' →
          ∃ τ : ci.chartRing →+* ci'.chartRing, (∀ m, (τ m : ci'.AdjoinRadicalAway) = τL m) ∧
            ∃ h1 : D1'.rank = D1.rank, (∀ i f, D1'.derivation (Fin.cast h1.symm i) (τ f) = τ (D1.derivation i f)) ∧
              (∀ i j l, D1'.structConst (Fin.cast h1.symm i) (Fin.cast h1.symm j) (Fin.cast h1.symm l)
                = τ (D1.structConst i j l)) ∧ D1'.ideal = D1.ideal.map τ

def ReesComponentIntegralOverPower : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r) (ci : BlowupChartData M r)
    (v : List ℚ), ci.ChartHypotheses Δ hr v → ∀ c : ℕ, 1 ≤ c → ∀ f ∈ ci.reesIdeal (c * ci.exponent),
      ∃ n : ℕ, 1 ≤ n ∧ ∃ b : ℕ → M, (∀ j, 1 ≤ j → j ≤ n → b j ∈ (ci.reesIdeal ci.exponent ^ c) ^ j) ∧
        f ^ n + ∑ j ∈ Finset.range n, b (j + 1) * f ^ (n - (j + 1)) = 0

def _root_.Foliation.AllRanks.Resolution.AdjoinUnitRootIsDatum' : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (n : ℕ), Δ.IsLieDatum → 1 ≤ n → ∀ F : M, IsUnit F →
    ∃ D1 : Fin Δ.rank → IntDerivation (AdjoinRoot (X ^ n - Polynomial.C F : M[X])),
      Δ.CompatibleDerivations (algebraMap M (AdjoinRoot (X ^ n - Polynomial.C F : M[X]))) D1 ∧
      (∀ D1' : Fin Δ.rank → IntDerivation (AdjoinRoot (X ^ n - Polynomial.C F : M[X])),
        Δ.CompatibleDerivations (algebraMap M (AdjoinRoot (X ^ n - Polynomial.C F : M[X]))) D1' → D1' = D1) ∧
      (Δ.baseChange (algebraMap M (AdjoinRoot (X ^ n - Polynomial.C F : M[X]))) D1).IsLieDatum

end Foliation.AllRanks.Resolution.AnyUniverse

end
