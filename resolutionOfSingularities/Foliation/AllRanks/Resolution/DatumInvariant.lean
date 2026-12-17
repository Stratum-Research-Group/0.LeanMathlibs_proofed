import Mathlib

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial

structure DerivationDatum (M : Type*) [CommRing M] where
  rank : ℕ
  derivation : Fin rank → Derivation ℤ M M
  structConst : Fin rank → Fin rank → Fin rank → M
  ideal : Ideal M

abbrev IntDerivation (A : Type*) [CommRing A] := Derivation ℤ A A

def recipWithTop : WithTop ℚ → ℚ
  | ⊤ => 0
  | (a : ℚ) => 1 / a

def untopOrZero : WithTop ℚ → ℚ
  | ⊤ => 0
  | (a : ℚ) => a

def reesOfGens {M : Type*} [CommRing M] (S : Set (M × ℚ)) (e : ℚ) : Ideal M :=
  Ideal.span {y | ∃ l : List (M × ℚ), (∀ p ∈ l, p ∈ S) ∧ e ≤ (l.map Prod.snd).sum ∧
    y = (l.map Prod.fst).prod}

def PositiveDegreeGens {M : Type*} (S : Set (M × ℚ)) : Prop := ∀ p ∈ S, 0 < p.2

def IsReesFiltration {M : Type*} [CommRing M] (C : ℚ → Ideal M) : Prop :=
  (∀ e ≤ 0, C e = ⊤) ∧ Antitone C ∧ ∀ e f, C e * C f ≤ C (e + f)

def FiltrationLeAt {M : Type*} [CommRing M] (q : Ideal M) (C C' : ℚ → Ideal M) : Prop :=
  ∀ e, ∀ y ∈ C e, ∃ u ∉ q, u * y ∈ C' e

def FiltrationEqAt {M : Type*} [CommRing M] (q : Ideal M) (C C' : ℚ → Ideal M) : Prop :=
  FiltrationLeAt q C C' ∧ FiltrationLeAt q C' C

def FiltrationNontrivialAt {M : Type*} [CommRing M] (q : Ideal M) (C : ℚ → Ideal M) : Prop :=
  ∀ e, 0 < e → C e ≤ q

def FiltrationTrivialAt {M : Type*} [CommRing M] (q : Ideal M) (C : ℚ → Ideal M) : Prop :=
  ∀ e, ¬ C e ≤ q

def InvariantLexLt (v w : List ℚ) : Prop :=
  (v.map ((↑) : ℚ → WithTop ℚ) ++ [⊤]) < (w.map ((↑) : ℚ → WithTop ℚ) ++ [⊤])

def InvariantLexLe (v w : List ℚ) : Prop := v = w ∨ InvariantLexLt v w

namespace DerivationDatum

variable {M : Type*} [CommRing M] (Δ : DerivationDatum M)

def action (η : Fin Δ.rank → M) (f : M) : M := ∑ i, η i * Δ.derivation i f

def bracket (η ζ : Fin Δ.rank → M) : Fin Δ.rank → M :=
  fun k => (∑ i, ∑ j, η i * ζ j * Δ.structConst i j k) + Δ.action η (ζ k) - Δ.action ζ (η k)

def IsLieDatum : Prop :=
  IsNoetherianRing M ∧ (∀ n : ℕ, n ≠ 0 → IsUnit (n : M)) ∧
  (∀ a b f, Δ.action (Δ.bracket a b) f = Δ.action a (Δ.action b f) - Δ.action b (Δ.action a f))

def HasDegree (C : ℚ → Ideal M) (η : Fin Δ.rank → M) (d : ℚ) : Prop :=
  ∀ e, ∀ y ∈ C e, Δ.action η y ∈ C (e - d)

def HasDegreeAt (q : Ideal M) (C : ℚ → Ideal M) (η : Fin Δ.rank → M) (d : ℚ) : Prop :=
  ∀ e, ∀ y ∈ C e, ∃ u ∉ q, u * Δ.action η y ∈ C (e - d)

def StableAt (q : Ideal M) (C : ℚ → Ideal M) (G : Set (Fin Δ.rank → M)) (d : ℚ) : Prop :=
  ∀ η ∈ G, Δ.HasDegreeAt q C η d

def fieldsVanishingOn (xs : List M) : Set (Fin Δ.rank → M) := {η | ∀ x ∈ xs, Δ.action η x = 0}

def iteratedActions (G : Set (Fin Δ.rank → M)) (g : M) : ℕ → Set M
  | 0 => {g}
  | m + 1 => {y | ∃ θ ∈ G, ∃ z ∈ iteratedActions G g m, y = Δ.action θ z}

def coeffGens (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (ι : ℚ) : Set (M × ℚ) :=
  {p | ∃ g b, ∃ m : ℕ, (g, b) ∈ S ∧ p.1 ∈ Δ.iteratedActions G g m ∧ p.2 = b - m * ι ∧ 0 < p.2}

def orderRatios (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (q : Ideal M) : Set ℚ :=
  {ρ | ∃ g b, ∃ m : ℕ, (g, b) ∈ S ∧ (∃ y ∈ Δ.iteratedActions G g m, y ∉ q) ∧ ρ = m / b}

noncomputable def nextInvariant (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (q : Ideal M) : WithTop ℚ := by
  classical
  exact if h : ∃ ρ, IsLeast (Δ.orderRatios G S q) ρ then ((Classical.choose h : ℚ) : WithTop ℚ) else ⊤

noncomputable def stageGens (q : Ideal M) : List M → Set (M × ℚ)
  | [] => {p | p.1 ∈ Δ.ideal ∧ p.2 = 1}
  | _ :: xs => Δ.coeffGens (Δ.fieldsVanishingOn xs) (stageGens q xs) (recipWithTop (Δ.nextInvariant (Δ.fieldsVanishingOn xs) (stageGens q xs) q))

noncomputable def stageInvariant (q : Ideal M) : List M → WithTop ℚ
  | [] => 1
  | _ :: xs => Δ.nextInvariant (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q

noncomputable def stageRees (q : Ideal M) (xs : List M) : ℚ → Ideal M := reesOfGens (Δ.stageGens q xs)

noncomputable def stageCoeffRees (q : Ideal M) (xs : List M) (a : WithTop ℚ) : ℚ → Ideal M :=
  reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop a))

noncomputable def nextStageInvariant (q : Ideal M) (xs : List M) : WithTop ℚ := Δ.nextInvariant (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q

def IsContactSystem (q : Ideal M) : List M → Prop
  | [] => True
  | x :: xs => IsContactSystem q xs ∧ Δ.nextStageInvariant q xs ≠ ⊤ ∧ x ∈ Δ.stageCoeffRees q xs (Δ.nextStageInvariant q xs) (recipWithTop (Δ.nextStageInvariant q xs)) ∧
      ∃ θ ∈ Δ.fieldsVanishingOn xs, Δ.action θ x ∉ q

def IsCompleteContactSystem (q : Ideal M) (xs : List M) : Prop := Δ.IsContactSystem q xs ∧ Δ.nextStageInvariant q xs = ⊤

noncomputable def invariantList (q : Ideal M) : List M → List ℚ
  | [] => []
  | _ :: xs => invariantList q xs ++ [untopOrZero (Δ.nextStageInvariant q xs)]

noncomputable def terminalRees (q : Ideal M) (xs : List M) : ℚ → Ideal M := Δ.stageCoeffRees q xs ⊤

noncomputable def invariantAt (q : Ideal M) : List ℚ := by
  classical
  exact if h : ∃ xs, Δ.IsCompleteContactSystem q xs then Δ.invariantList q (Classical.choose h) else []

noncomputable def terminalReesAt (q : Ideal M) : ℚ → Ideal M := by
  classical
  exact if h : ∃ xs, Δ.IsCompleteContactSystem q xs then Δ.terminalRees q (Classical.choose h) else fun _ => ⊤

def NontrivialStableAt (q : Ideal M) (xs : List M) (C : ℚ → Ideal M) : Prop :=
  FiltrationNontrivialAt q C ∧ ∀ k < xs.length, Δ.StableAt q C (Δ.fieldsVanishingOn (xs.drop (k + 1))) (recipWithTop (Δ.stageInvariant q (xs.drop k)))

def baseChange {M' : Type*} [CommRing M'] (σ : M →+* M') (D' : Fin Δ.rank → Derivation ℤ M' M') :
    DerivationDatum M' := ⟨Δ.rank, D', fun i j k => σ (Δ.structConst i j k), Δ.ideal.map σ⟩

def CompatibleDerivations {M' : Type*} [CommRing M'] (σ : M →+* M') (D' : Fin Δ.rank → Derivation ℤ M' M') : Prop :=
  ∀ i f, D' i (σ f) = σ (Δ.derivation i f)

end DerivationDatum

def IsRestrictionDatum {M M' : Type*} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (x : M)
    (Y : Fin Δ.rank → M) (Δ' : DerivationDatum M') (π : M →+* M') (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M')) : Prop :=
  x ∈ Δ.ideal ∧ Δ.action Y x = 1 ∧ Function.Surjective π ∧ RingHom.ker π = Ideal.span {x} ∧
  (∀ η' : Fin Δ'.rank → M', ∃ η ∈ Δ.fieldsVanishingOn [x], ρ η = η') ∧
  (∀ η ∈ Δ.fieldsVanishingOn [x], ∀ ζ ∈ Δ.fieldsVanishingOn [x], ∀ f : M, ρ (f • η + ζ) = π f • ρ η + ρ ζ) ∧
  (∀ η ∈ Δ.fieldsVanishingOn [x], ρ η = 0 ↔ ∃ ζ ∈ Δ.fieldsVanishingOn [x], η = x • ζ) ∧
  (∀ η ∈ Δ.fieldsVanishingOn [x], ∀ f, Δ'.action (ρ η) (π f) = π (Δ.action η f)) ∧
  (∀ η ∈ Δ.fieldsVanishingOn [x], ∀ ζ ∈ Δ.fieldsVanishingOn [x], ρ (Δ.bracket η ζ) = Δ'.bracket (ρ η) (ρ ζ)) ∧
  Δ'.ideal = Δ.ideal.map π

set_option backward.isDefEq.respectTransparency false in

def derivationCoeffwise {M : Type*} [CommRing M] (D : Derivation ℤ M M) : Derivation ℤ M[X] M[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

noncomputable def polynomialDatum {M : Type*} [CommRing M] (Δ : DerivationDatum M) (g : M) : DerivationDatum M[X] where
  rank := Δ.rank + 1
  derivation := Fin.lastCases (Derivation.restrictScalars ℤ (derivative' (R := M)))
             (fun i => derivationCoeffwise (Δ.derivation i))
  structConst := fun i j k => Fin.lastCases 0 (fun i' => Fin.lastCases 0 (fun j' =>
              Fin.lastCases 0 (fun k' => Polynomial.C (Δ.structConst i' j' k')) k) j) i
  ideal := Δ.ideal.map Polynomial.C ⊔ Ideal.span {X - Polynomial.C g}

noncomputable def polynomialDatumRestrict {M : Type*} [CommRing M] (Δ : DerivationDatum M) (g : M) :
    (Fin (Δ.rank + 1) → M[X]) → (Fin Δ.rank → M) := fun η i => (η (Fin.castSucc i)).eval g

abbrev AwayDerivative {M : Type*} [CommRing M] (h : M[X]) := Localization.Away (derivative h)

abbrev StandardEtaleQuotient {M : Type*} [CommRing M] (h : M[X]) := AwayDerivative h ⧸ Ideal.span {algebraMap M[X] (AwayDerivative h) h}

def standardEtaleDatum {M : Type*} [CommRing M] (Δ : DerivationDatum M) (h : M[X])
    (Db : Fin (Δ.rank + 1) → IntDerivation (AwayDerivative h)) : DerivationDatum (AwayDerivative h) where
  rank := Δ.rank + 1
  derivation := Db
  structConst := fun i j k => Fin.lastCases 0 (fun i' => Fin.lastCases 0 (fun j' =>
              Fin.lastCases 0 (fun k' => algebraMap M (AwayDerivative h) (Δ.structConst i' j' k')) k) j) i
  ideal := Δ.ideal.map (algebraMap M (AwayDerivative h)) ⊔ Ideal.span {algebraMap M[X] (AwayDerivative h) h}

def standardEtaleTransversalField {M : Type*} [CommRing M] (Δ : DerivationDatum M) (h : M[X]) : Fin (Δ.rank + 1) → AwayDerivative h :=
  Pi.single (Fin.last Δ.rank)
    (IsLocalization.mk' (AwayDerivative h) (1 : M[X]) ⟨derivative h, Submonoid.mem_powers _⟩)

def standardEtaleRestrict {M : Type*} [CommRing M] (Δ : DerivationDatum M) (h : M[X]) :
    (Fin (Δ.rank + 1) → AwayDerivative h) → (Fin Δ.rank → StandardEtaleQuotient h) := fun η i => Ideal.Quotient.mk _ (η (Fin.castSucc i))

structure BlowupChartData (M : Type*) [CommRing M] (r : ℕ) where
  numContacts : ℕ
  complementRank : ℕ
  invariant : Fin numContacts → ℚ
  contact : Fin numContacts → M
  transversalField : Fin numContacts → Fin r → M
  β : Fin complementRank → Fin r → M
  denominator : ℕ
  exponent : ℕ
  scaledWeight : Fin numContacts → ℕ
  idealGens : List (M × ℕ)
  radicand : M

namespace BlowupChartData

variable {M : Type*} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

def reesGens : Set (M × ℚ) := {q | ∃ g n, (g, n) ∈ ci.idealGens ∧ q = (g, (n : ℚ) / ci.denominator)}

noncomputable def reesIdeal : ℚ → Ideal M := reesOfGens ci.reesGens

def contactList : List M := (List.ofFn ci.contact).reverse

noncomputable def radicalPolynomial : M[X] := X ^ (ci.denominator * ci.exponent) - Polynomial.C ci.radicand

abbrev AdjoinRadical := AdjoinRoot ci.radicalPolynomial

abbrev AdjoinRadicalAway := Localization.Away (AdjoinRoot.root ci.radicalPolynomial)

noncomputable def toAdjoinRadicalAway : M →+* ci.AdjoinRadicalAway := algebraMap M ci.AdjoinRadicalAway

noncomputable def radical : ci.AdjoinRadicalAway := algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.root ci.radicalPolynomial)

noncomputable def radicalInv : ci.AdjoinRadicalAway :=
  IsLocalization.mk' ci.AdjoinRadicalAway (1 : ci.AdjoinRadical) ⟨AdjoinRoot.root ci.radicalPolynomial, Submonoid.mem_powers _⟩

noncomputable def radicalZpow (n : ℤ) : ci.AdjoinRadicalAway := if 0 ≤ n then ci.radical ^ n.toNat else ci.radicalInv ^ (-n).toNat

noncomputable def chartRing : Subalgebra M ci.AdjoinRadicalAway :=
  Algebra.adjoin M ({ci.radical} ∪ {y | ∃ q ∈ ci.idealGens, y = ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ))})

theorem radical_mem_chartRing : ci.radical ∈ ci.chartRing :=
  Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_singleton _))

noncomputable def radicalInChart : ci.chartRing := ⟨ci.radical, ci.radical_mem_chartRing⟩

def weightedTransforms : Set ci.AdjoinRadicalAway :=
  {y | ∃ n : ℤ, ∃ f ∈ ci.reesIdeal ((n : ℚ) / ci.denominator), y = ci.toAdjoinRadicalAway f * ci.radicalZpow (-n)}

def IsActionExtension (Δ : DerivationDatum M) (hr : Δ.rank = r) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) : Prop :=
  ∀ i f, Dt (Fin.cast hr i) (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f)

def actionLocal (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway) (η : Fin r → ci.AdjoinRadicalAway) (g : ci.AdjoinRadicalAway) : ci.AdjoinRadicalAway :=
  ∑ i, η i * Dt i g

def bracketLocal (Δ : DerivationDatum M) (hr : Δ.rank = r) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway)
    (η ζ : Fin r → ci.AdjoinRadicalAway) : Fin r → ci.AdjoinRadicalAway :=
  fun k => (∑ i, ∑ j, η i * ζ j * ci.toAdjoinRadicalAway (Δ.structConst (Fin.cast hr.symm i) (Fin.cast hr.symm j)
    (Fin.cast hr.symm k))) + ci.actionLocal Dt η (ζ k) - ci.actionLocal Dt ζ (η k)

noncomputable def chartBasis : Fin (ci.numContacts + ci.complementRank) → Fin r → ci.AdjoinRadicalAway :=
  Fin.addCases (fun l i => ci.radical ^ ci.scaledWeight l * ci.toAdjoinRadicalAway (ci.transversalField l i)) (fun t i => ci.toAdjoinRadicalAway (ci.β t i))

noncomputable def fieldToLocal (η : Fin r → M) : Fin r → ci.AdjoinRadicalAway := fun i => ci.toAdjoinRadicalAway (η i)

noncomputable def chartFields : Submodule ci.chartRing (Fin r → ci.AdjoinRadicalAway) := Submodule.span ci.chartRing (Set.range ci.chartBasis)

noncomputable def complementSpan : Submodule ci.chartRing (Fin r → ci.AdjoinRadicalAway) :=
  Submodule.span ci.chartRing (Set.range (fun t => ci.fieldToLocal (ci.β t)))

noncomputable def chartIdeal (Δ : DerivationDatum M) : Ideal ci.chartRing :=
  Ideal.span {m | ∃ f ∈ Δ.ideal, (m : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway f * ci.radicalZpow (-(ci.denominator : ℤ))}

noncomputable def chartContact (l : Fin ci.numContacts) : ci.AdjoinRadicalAway := ci.toAdjoinRadicalAway (ci.contact l) * ci.radicalZpow (-(ci.scaledWeight l : ℤ))

abbrev ChartAway (u : ci.chartRing) := Localization.Away u

noncomputable def unitRootPolynomial (u : ci.chartRing) : (ci.ChartAway u)[X] :=
  X ^ (ci.denominator * ci.exponent) - Polynomial.C (algebraMap ci.chartRing (ci.ChartAway u) u)

abbrev UnitRootAlgebra (u : ci.chartRing) := AdjoinRoot (ci.unitRootPolynomial u)

noncomputable def unitRootAlgebraMap (u : ci.chartRing) : ci.chartRing →+* ci.UnitRootAlgebra u :=
  (algebraMap (ci.ChartAway u) (ci.UnitRootAlgebra u)).comp (algebraMap ci.chartRing (ci.ChartAway u))

noncomputable def unitRoot (u : ci.chartRing) : ci.UnitRootAlgebra u := AdjoinRoot.root (ci.unitRootPolynomial u)

def IsChartDatum (Δ : DerivationDatum M) (hr : Δ.rank = r) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway)
    (D1 : DerivationDatum ci.chartRing) : Prop :=
  ∃ h : D1.rank = ci.numContacts + ci.complementRank,
    (∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway)) ∧
    (∀ i j, ci.bracketLocal Δ hr Dt (ci.chartBasis (Fin.cast h i)) (ci.chartBasis (Fin.cast h j)) =
      ∑ l, ((D1.structConst i j l : ci.chartRing) : ci.AdjoinRadicalAway) • ci.chartBasis (Fin.cast h l)) ∧
    D1.ideal = ci.chartIdeal Δ

def ChartHypotheses (Δ : DerivationDatum M) (hr : Δ.rank = r) (v : List ℚ) : Prop :=
  Δ.IsLieDatum ∧ 1 ≤ ci.denominator ∧ 1 ≤ ci.exponent ∧ v = List.ofFn ci.invariant ∧ ci.numContacts + ci.complementRank = r ∧
  (∀ l i, Δ.action (fun j => ci.transversalField l (Fin.cast hr j)) (ci.contact i)
      = if l = i then 1 else 0) ∧
  (∀ t i, Δ.action (fun j => ci.β t (Fin.cast hr j)) (ci.contact i) = 0) ∧
  (∀ η : Fin r → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t) ∧
  (∀ l, (ci.scaledWeight l : ℚ) = ci.denominator / ci.invariant l) ∧
  (∀ q ∈ ci.idealGens, 0 < q.2 ∧ ∃ m : ℕ, ci.exponent * ci.denominator = m * q.2) ∧
  ci.radicand ∈ ci.reesIdeal ci.exponent ∧
  (∀ l, ci.contact l ∈ ci.reesIdeal (1 / ci.invariant l)) ∧
  (∀ f ∈ Δ.ideal, f ∈ ci.reesIdeal 1) ∧
  (∀ i : Fin ci.numContacts, ∀ η ∈ Δ.fieldsVanishingOn ((List.ofFn ci.contact).take i).reverse, Δ.HasDegree ci.reesIdeal η (1 / ci.invariant i)) ∧
  (∀ η ∈ Δ.fieldsVanishingOn ci.contactList, Δ.HasDegree ci.reesIdeal η 0) ∧
  (∀ P : Ideal M, P.IsPrime → Δ.ideal ≤ P →
    InvariantLexLe (Δ.invariantAt P) v ∧
    (Δ.invariantAt P = v → FiltrationEqAt P ci.reesIdeal (Δ.terminalReesAt P) ∧ Δ.IsCompleteContactSystem P ci.contactList) ∧
    (InvariantLexLt (Δ.invariantAt P) v → FiltrationTrivialAt P ci.reesIdeal))

end BlowupChartData

end Foliation.AllRanks.Resolution

end
