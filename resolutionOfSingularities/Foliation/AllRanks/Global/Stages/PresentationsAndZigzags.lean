import Foliation.AllRanks.Resolution.InvariantChartStatements

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Polynomial

def EquivInvariantPair (a b : ℕ × List ℚ) : Prop :=
  ∃ k k' : ℕ, a.1 + k = b.1 + k' ∧ List.replicate k (1 : ℚ) ++ a.2 = List.replicate k' (1 : ℚ) ++ b.2

def IsFinishedValue (n : ℕ) (v : List ℚ) : Prop := List.replicate n (1 : ℚ) <+: v

def FinishedValueLtUnfinished : Prop :=
  (∀ (n n' : ℕ) (v v' : List ℚ), EquivInvariantPair (n, v) (n', v') → (IsFinishedValue n v ↔ IsFinishedValue n' v')) ∧
  ∀ {M : Type v} [CommRing M] (Δ : DerivationDatum M) (n : ℕ) (q q' : Ideal M), Δ.IsLieDatum →
    q.IsPrime → Δ.ideal ≤ q → q'.IsPrime → Δ.ideal ≤ q' →
    IsFinishedValue n (Δ.invariantAt q) → ¬ IsFinishedValue n (Δ.invariantAt q') → InvariantLexLt (Δ.invariantAt q) (Δ.invariantAt q')

def ReesAlgebrasGlueAtMaxValue : Prop :=
  ∀ {M : Type v} [CommRing M] (Δ : DerivationDatum M), Δ.IsLieDatum →
    ∀ (I : Ideal M) (v : List ℚ), Δ.ideal ≤ I →
      (∃ P : Ideal M, P.IsPrime ∧ I ≤ P ∧ Δ.invariantAt P = v) →
      (∀ P : Ideal M, P.IsPrime → I ≤ P → InvariantLexLe (Δ.invariantAt P) v) →
      IsClosed {P : PrimeSpectrum M | Δ.ideal ≤ P.asIdeal ∧ InvariantLexLt v (Δ.invariantAt P.asIdeal)} ∧
      (∀ P : PrimeSpectrum M, I ≤ P.asIdeal → ¬ InvariantLexLt v (Δ.invariantAt P.asIdeal)) ∧
      ∃ Js : ℚ → Ideal M, IsReesFiltration Js ∧
        ∀ P : Ideal M, P.IsPrime → ¬ (Δ.ideal ≤ P ∧ InvariantLexLt v (Δ.invariantAt P)) →
          ((Δ.ideal ≤ P ∧ Δ.invariantAt P = v) → FiltrationEqAt P Js (Δ.terminalReesAt P) ∧ FiltrationNontrivialAt P Js) ∧
          (¬ (Δ.ideal ≤ P ∧ Δ.invariantAt P = v) → FiltrationTrivialAt P Js)

abbrev RootAdjoinedRing {M : Type v} [CommRing M] (n : ℕ) (F : M) : Type v := AdjoinRoot (X ^ n - Polynomial.C F : M[X])

abbrev adjoinedRoot {M : Type v} [CommRing M] (n : ℕ) (F : M) : RootAdjoinedRing n F := AdjoinRoot.root _

def UnitRootExtensionDatum : Prop :=
  ∀ {M : Type v} [CommRing M] (Δ : DerivationDatum M) (n : ℕ), Δ.IsLieDatum → 1 ≤ n → ∀ F : M, IsUnit F →
    ∀ D1 : Fin Δ.rank → IntDerivation (RootAdjoinedRing n F), Δ.CompatibleDerivations (algebraMap M (RootAdjoinedRing n F)) D1 →
      (∀ i, ∃ m : RootAdjoinedRing n F, D1 i (adjoinedRoot n F) = adjoinedRoot n F * m) ∧
      (∀ q1 : Ideal (RootAdjoinedRing n F), q1.IsPrime → Δ.ideal.map (algebraMap M (RootAdjoinedRing n F)) ≤ q1 →
        (Δ.baseChange (algebraMap M (RootAdjoinedRing n F)) D1).invariantAt q1 = Δ.invariantAt (q1.comap (algebraMap M (RootAdjoinedRing n F)))) ∧
      (∀ Θ : Fin Δ.rank → M, (∀ f ∈ Δ.ideal, Δ.action Θ f ∈ Δ.ideal) →
        ∀ y ∈ Δ.ideal.map (algebraMap M (RootAdjoinedRing n F)),
          (Δ.baseChange (algebraMap M (RootAdjoinedRing n F)) D1).action (fun i => algebraMap M (RootAdjoinedRing n F) (Θ i)) y ∈
            Δ.ideal.map (algebraMap M (RootAdjoinedRing n F)))

def UnitRootExtensionBaseChange : Prop :=
  ∀ {M M' : Type v} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (σ : M →+* M') (D' : Fin Δ.rank → IntDerivation M')
    (n : ℕ), Δ.IsLieDatum → (Δ.baseChange σ D').IsLieDatum → Δ.CompatibleDerivations σ D' → 1 ≤ n → ∀ F : M, IsUnit F →
    ∃ φ : RootAdjoinedRing n F →+* RootAdjoinedRing n (σ F), φ (adjoinedRoot n F) = adjoinedRoot n (σ F) ∧
      (∀ f, φ (algebraMap M (RootAdjoinedRing n F) f) = algebraMap M' (RootAdjoinedRing n (σ F)) (σ f)) ∧
      ∀ (D1 : Fin Δ.rank → IntDerivation (RootAdjoinedRing n F)) (D1' : Fin Δ.rank → IntDerivation (RootAdjoinedRing n (σ F))),
        Δ.CompatibleDerivations (algebraMap M (RootAdjoinedRing n F)) D1 →
        (Δ.baseChange σ D').CompatibleDerivations (algebraMap M' (RootAdjoinedRing n (σ F))) D1' →
        ∀ i m, D1' i (φ m) = φ (D1 i m)

def UnitRootExtensionRestriction : Prop :=
  ∀ {M M' : Type v} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (x : M) (Y : Fin Δ.rank → M)
    (Δ' : DerivationDatum M') (π : M →+* M') (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M')) (n : ℕ),
    Δ.IsLieDatum → Δ'.IsLieDatum → IsRestrictionDatum Δ x Y Δ' π ρ → 1 ≤ n → ∀ F : M, IsUnit F →
    ∃ φ : RootAdjoinedRing n F →+* RootAdjoinedRing n (π F), φ (adjoinedRoot n F) = adjoinedRoot n (π F) ∧
      (∀ f, φ (algebraMap M (RootAdjoinedRing n F) f) = algebraMap M' (RootAdjoinedRing n (π F)) (π f)) ∧
      Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {algebraMap M (RootAdjoinedRing n F) x} ∧
      ∀ (D1 : Fin Δ.rank → IntDerivation (RootAdjoinedRing n F)) (D1' : Fin Δ'.rank → IntDerivation (RootAdjoinedRing n (π F))),
        Δ.CompatibleDerivations (algebraMap M (RootAdjoinedRing n F)) D1 → Δ'.CompatibleDerivations (algebraMap M' (RootAdjoinedRing n (π F))) D1' →
        ∃ ρ1 : (Fin Δ.rank → RootAdjoinedRing n F) → (Fin Δ'.rank → RootAdjoinedRing n (π F)),
          IsRestrictionDatum (Δ.baseChange (algebraMap M (RootAdjoinedRing n F)) D1) (algebraMap M (RootAdjoinedRing n F) x)
            (fun i => algebraMap M (RootAdjoinedRing n F) (Y i)) (Δ'.baseChange (algebraMap M' (RootAdjoinedRing n (π F))) D1') φ ρ1

def UnitRootExtensionCommonEtale : Prop :=
  ∀ {M : Type v} [CommRing M] (Δ : DerivationDatum M) (n : ℕ), Δ.IsLieDatum → 1 ≤ n →
    ∀ F F' : M, ∀ hF : IsUnit F, IsUnit F' →
    let u : RootAdjoinedRing n F := algebraMap M (RootAdjoinedRing n F) (F' * ((hF.unit⁻¹ : Mˣ) : M))
    let pB : (RootAdjoinedRing n F)[X] := X ^ n - Polynomial.C u
    ∃ φ' : RootAdjoinedRing n F' →+* AdjoinRoot pB,
      φ' (adjoinedRoot n F') = AdjoinRoot.root pB * AdjoinRoot.of pB (adjoinedRoot n F) ∧
      (∀ f, φ' (algebraMap M (RootAdjoinedRing n F') f) = AdjoinRoot.of pB (algebraMap M (RootAdjoinedRing n F) f)) ∧
      ∀ (D1 : Fin Δ.rank → IntDerivation (RootAdjoinedRing n F)) (D1' : Fin Δ.rank → IntDerivation (RootAdjoinedRing n F')),
        Δ.CompatibleDerivations (algebraMap M (RootAdjoinedRing n F)) D1 → Δ.CompatibleDerivations (algebraMap M (RootAdjoinedRing n F')) D1' →
        ∃ DB : Fin Δ.rank → IntDerivation (AdjoinRoot pB), ∀ i,
          (∀ m, DB i (AdjoinRoot.of pB m) = AdjoinRoot.of pB (D1 i m)) ∧ (∀ m', DB i (φ' m') = φ' (D1' i m'))

structure PointedDatum (T : Type u) [CommRing T] where
  M : Type v
  [ring : CommRing M]
  Δ : DerivationDatum M
  n : ℕ
  π : M →+* T

attribute [instance] PointedDatum.ring

variable {T : Type u} [CommRing T]

def PointedDatum.IsDatumWithIdealInKer (D : PointedDatum T) : Prop := D.Δ.IsLieDatum ∧ D.Δ.ideal ≤ RingHom.ker D.π

def PointedDatum.pointIdeal [IsLocalRing T] (D : PointedDatum T) : Ideal D.M := (IsLocalRing.maximalIdeal T).comap D.π

def IsBaseChangeMove (D D' : PointedDatum T) : Prop :=
  ∃ (σ : D.M →+* D'.M) (h : D'.Δ.rank = D.Δ.rank) (g : Matrix (Fin D.Δ.rank) (Fin D.Δ.rank) D'.M), IsUnit g.det ∧
    (∀ i f, D'.Δ.derivation (Fin.cast h.symm i) (σ f) = ∑ j, g i j * σ (D.Δ.derivation j f)) ∧
    D'.Δ.ideal = D.Δ.ideal.map σ ∧ D'.π.comp σ = D.π ∧ D'.n = D.n

def IsRestrictionMove (D D' : PointedDatum T) : Prop :=
  ∃ (x : D.M) (Y : Fin D.Δ.rank → D.M) (p : D.M →+* D'.M) (ρ : (Fin D.Δ.rank → D.M) → (Fin D'.Δ.rank → D'.M)),
    IsRestrictionDatum D.Δ x Y D'.Δ p ρ ∧ D'.π.comp p = D.π ∧ D'.n + 1 = D.n

def IsMove (D D' : PointedDatum T) : Prop :=
  IsBaseChangeMove D D' ∨ IsBaseChangeMove D' D ∨ IsRestrictionMove D D' ∨ IsRestrictionMove D' D

inductive MoveZigzag : PointedDatum T → PointedDatum T → Prop
  | refl (D : PointedDatum T) : D.IsDatumWithIdealInKer → MoveZigzag D D
  | head {D D' D'' : PointedDatum T} : D.IsDatumWithIdealInKer → IsMove D D' → MoveZigzag D' D'' → MoveZigzag D D''

def ZigzagPreservesInvariants : Prop :=
  ∀ {T : Type u} [CommRing T] [IsLocalRing T] (D D' : PointedDatum.{u, v} T), MoveZigzag D D' →
    EquivInvariantPair (D.n, D.Δ.invariantAt D.pointIdeal) (D'.n, D'.Δ.invariantAt D'.pointIdeal) ∧
    ∀ e, (D.Δ.terminalReesAt D.pointIdeal e).map D.π = (D'.Δ.terminalReesAt D'.pointIdeal e).map D'.π

structure IsLogDerivationPair {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (δ : Fin ρ → IntDerivation A) (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A) (b : Fin n → B) : Prop where
  isDomain_source : IsDomain A
  isDomain_target : IsDomain B
  isNoetherianRing_source : IsNoetherianRing A
  natCast_isUnit : ∀ m : ℕ, m ≠ 0 → IsUnit (m : A)
  injective_algebraMap : Function.Injective (algebraMap A B)
  isAlgebraic : Algebra.IsAlgebraic A B
  adjoin_eq_top : Algebra.adjoin A (Set.range b) = ⊤
  lie_eq_sum : ∀ a a' x, δ a (δ a' x) - δ a' (δ a x) = ∑ c, cT a a' c * δ c x
  logarithmic : ∀ a, ∀ x ∈ pi, δ a x ∈ pi
  linearIndependent : ∀ c : Fin ρ → A, (∀ x, ∑ a, c a * δ a x = 0) → c = 0

def IsPresentationAction {A : Type v} [CommRing A] {ρ n : ℕ} (δ : Fin ρ → IntDerivation A)
    (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)) : Prop :=
  (∀ a x, D0 (Fin.castAdd n a) (MvPolynomial.C x) = MvPolynomial.C (δ a x)) ∧
  (∀ a j, D0 (Fin.castAdd n a) (MvPolynomial.X j) = 0) ∧
  (∀ j x, D0 (Fin.natAdd ρ j) (MvPolynomial.C x) = 0) ∧
  (∀ j j', D0 (Fin.natAdd ρ j) (MvPolynomial.X j') = if j = j' then 1 else 0)

def presentationStructureConst {A : Type v} [CommRing A] {ρ n : ℕ} (cT : Fin ρ → Fin ρ → Fin ρ → A) :
    Fin (ρ + n) → Fin (ρ + n) → Fin (ρ + n) → MvPolynomial (Fin n) A :=
  fun i j l => Fin.addCases (motive := fun _ => MvPolynomial (Fin n) A)
    (fun a => Fin.addCases (motive := fun _ => MvPolynomial (Fin n) A)
      (fun a' => Fin.addCases (motive := fun _ => MvPolynomial (Fin n) A)
        (fun c => MvPolynomial.C (cT a a' c)) (fun _ => 0) l) (fun _ => 0) j) (fun _ => 0) i

def presentationKer {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ} (b : Fin n → B) :
    Ideal (MvPolynomial (Fin n) A) :=
  RingHom.ker (MvPolynomial.aeval (R := A) b)

def presentationDatum {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (cT : Fin ρ → Fin ρ → Fin ρ → A) (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)) (b : Fin n → B) :
    DerivationDatum (MvPolynomial (Fin n) A) :=
  ⟨ρ + n, D0, presentationStructureConst cT, presentationKer b⟩

def PresentationIsDatum : Prop :=
  ∀ {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ} (δ : Fin ρ → IntDerivation A)
    (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A) (b : Fin n → B), IsLogDerivationPair δ cT pi b →
    (∃ D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A), IsPresentationAction δ D0) ∧
    ∀ D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A), IsPresentationAction δ D0 →
      (presentationDatum cT D0 b).IsLieDatum ∧
      ∀ i, ∀ f ∈ pi.map (MvPolynomial.C : A →+* MvPolynomial (Fin n) A),
        D0 i f ∈ pi.map (MvPolynomial.C : A →+* MvPolynomial (Fin n) A)

def ExistsJacobianGenerators : Prop :=
  ∀ {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ} (δ : Fin ρ → IntDerivation A)
    (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A) (b : Fin n → B), IsLogDerivationPair δ cT pi b →
    ∃ f : Fin n → MvPolynomial (Fin n) A, (∀ i, f i ∈ presentationKer (A := A) b) ∧
      (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det ∉ presentationKer (A := A) b ∧
      ∀ y ∈ presentationKer (A := A) b, ∃ u ∉ presentationKer (A := A) b, u * y ∈ Ideal.span (Set.range f)

def PresentationInvAllOnes : Prop :=
  ∀ {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ} (δ : Fin ρ → IntDerivation A)
    (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A) (b : Fin n → B), IsLogDerivationPair δ cT pi b →
    ∀ D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A), IsPresentationAction δ D0 →
    ∀ f : Fin n → MvPolynomial (Fin n) A, (∀ i, f i ∈ presentationKer (A := A) b) →
      (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det ∉ presentationKer (A := A) b →
      (∀ y ∈ presentationKer (A := A) b, ∃ u ∉ presentationKer (A := A) b, u * y ∈ Ideal.span (Set.range f)) →
      (presentationDatum cT D0 b).invariantAt (presentationKer b) = List.replicate n 1

def ExistsUniqueDerivationLift : Prop :=
  ∀ {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ} (δ : Fin ρ → IntDerivation A)
    (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A) (b : Fin n → B), IsLogDerivationPair δ cT pi b →
    ∀ D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A), IsPresentationAction δ D0 →
    ∀ θ : IntDerivation (FractionRing B),
      (∃ c : Fin ρ → FractionRing B, ∀ x : A, θ (algebraMap B (FractionRing B) (algebraMap A B x)) =
        ∑ a, c a * algebraMap B (FractionRing B) (algebraMap A B (δ a x))) →
      (∃! η : Fin (ρ + n) → FractionRing B, ∀ f : MvPolynomial (Fin n) A,
        ∑ i, η i * algebraMap B (FractionRing B) (MvPolynomial.aeval b (D0 i f)) =
          θ (algebraMap B (FractionRing B) (MvPolynomial.aeval b f))) ∧
      ((∀ f : MvPolynomial (Fin n) A, θ (algebraMap B (FractionRing B) (MvPolynomial.aeval b f)) = 0) → θ = 0)

def presentationPointedDatum {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (cT : Fin ρ → Fin ρ → Fin ρ → A) (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)) (b : Fin n → B)
    {T : Type w} [CommRing T] (τ : B →+* T) : PointedDatum T :=
  ⟨MvPolynomial (Fin n) A, presentationDatum cT D0 b, n, τ.comp (MvPolynomial.aeval (R := A) b).toRingHom⟩

def PresentationsZigzagConnected : Prop :=
  ∀ {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n n' : ℕ} (δ : Fin ρ → IntDerivation A)
    (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A) (b : Fin n → B) (b' : Fin n' → B),
    IsLogDerivationPair δ cT pi b → IsLogDerivationPair δ cT pi b' →
    ∀ (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)) (D0' : Fin (ρ + n') → IntDerivation (MvPolynomial (Fin n') A)),
      IsPresentationAction δ D0 → IsPresentationAction δ D0' →
      ∀ (y : Ideal B) [y.IsPrime],
        MoveZigzag (presentationPointedDatum cT D0 b (algebraMap B (Localization.AtPrime y)))
          (presentationPointedDatum cT D0' b' (algebraMap B (Localization.AtPrime y)))

def EtalePairsZigzagConnected : Prop :=
  ∀ {A B A₂ B₂ : Type v} [CommRing A] [CommRing B] [Algebra A B] [CommRing A₂] [CommRing B₂]
    [Algebra A₂ B₂] [Algebra A A₂] [Algebra B B₂] {ρ n n₂ : ℕ} (δ : Fin ρ → IntDerivation A)
    (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A) (b : Fin n → B) (δ₂ : Fin ρ → IntDerivation A₂) (b₂ : Fin n₂ → B₂),
    IsLogDerivationPair δ cT pi b → IsLogDerivationPair δ₂ (fun a a' c => algebraMap A A₂ (cT a a' c)) (pi.map (algebraMap A A₂)) b₂ →
    Algebra.Etale A A₂ → Algebra.Etale B B₂ →
    (∀ x, algebraMap B B₂ (algebraMap A B x) = algebraMap A₂ B₂ (algebraMap A A₂ x)) →
    (∀ a x, δ₂ a (algebraMap A A₂ x) = algebraMap A A₂ (δ a x)) →
    ∀ (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)) (D0₂ : Fin (ρ + n₂) → IntDerivation (MvPolynomial (Fin n₂) A₂)),
      IsPresentationAction δ D0 → IsPresentationAction δ₂ D0₂ →
      ∀ (y : Ideal B₂) [y.IsPrime],
        MoveZigzag (presentationPointedDatum cT D0 b ((algebraMap B₂ (Localization.AtPrime y)).comp (algebraMap B B₂)))
          (presentationPointedDatum (fun a a' c => algebraMap A A₂ (cT a a' c)) D0₂ b₂ (algebraMap B₂ (Localization.AtPrime y)))

end Foliation.AllRanks.Global.Stages

end
