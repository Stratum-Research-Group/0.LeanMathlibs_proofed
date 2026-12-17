import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CompletionSquare
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UnitBallCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.JacobianHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.GoingDownKrullDimension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ZariskiChartLogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance IsLocalRing NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsPartOfRegularSystemOfParameters SncPrincipalIffRegularMonomial)
universe u

structure BaseRingProperties (k : Type u) [CommRing k] : Prop where
  noeth : IsNoetherianRing k
  base : ChartAxioms k
  var : VarietyProperties k
  idls : IdealSheafProperties k
  icl : IntegralClosureProperties k
  normalizedBlowupProperties : NormalizedBlowupProperties k
  valuation_point : ValuativePointProperties k
  model : ModelProperties k
  krull : KrullDomainProperty k
  normFin : NormalizationFinite k
  sncReg : IsRegularLocalRingOfSnc k
  mon0 : MonomialIdealIntersectColonPrime k
  sncIff : SncPrincipalIffRegularMonomial k

structure DoubleChartSide (p : ℕ) [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (κ k K : Type u) [Field κ]
    [CommRing k] [Field K] [Algebra k K] where
  R : Subalgebra k K
  π : R
  X : Fin n → R
  fch : ChartOfAffine C R (Ideal.span {π})
  hX : ∀ i ∈ C.xs, fch.ι (X i) = Ideal.Quotient.mk _ (C.coord i)
  hπ : fch.ι π = Ideal.Quotient.mk _ C.monomial
  chart : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R
  T : Finset K
  hT : ∀ f ∈ T, f ∈ R
  hT0 : ∃ f ∈ T, f ≠ 0
  cosupp : ∃ (m : ℕ) (c : T → K), (π : K) ^ m = ∑ f : T, c f * f ∧ ∀ f, c f ∈ R
  F : EquivariantBoundaryVariety k K 0
  hFX : F.X = spec R
  hFπ : ∀ R', F.π R' = spanIn R' {(π : K)}
  pe : F.p = p
  model : F.IsBlowupModel (normalizedBlowup (spec R) fun R' => spanIn R' (T : Set K))
  snc : ∀ R' ∈ spec R, IsSncAt (pullback F.X F.π) R'
  b0 : BaseRingProperties k
  bor : IsBaseRingOrFinitePBasisField p k
  pne : (p : K) ≠ 0 ∨ (p : k) = 0
  nn : NonUnitsMemBoundaryIdeal F
  existsStrictChart : ExistsZariskiChartWithRegularLogCoordsOfFaithful k
  delta : ∃ δ₀ : ℕ, ∀ R' : Subalgebra k K, IsChartPoint R' → (∀ c : k, ¬ IsUnit c → ¬ IsUnitIn R' (algebraMap k K c)) → DimAddPDegreeEq p R' δ₀
  red : k →+* κ
  red_surj : Function.Surjective red
  red_ker : ∀ c, red c = 0 ↔ ¬ IsUnit c
  ncompl : NormalCompletion k
  rcompl : ReducedCompletion k

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def LiesOnChart (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (j : S →+* WittVector p O) : Prop :=
  ∃ τ₀, IsLift V C j τ₀

noncomputable abbrev normAt (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (j : S →+* WittVector p O)
    (s : S) : ℝ≥0 :=
  untiltNorm V (j (C.definingEquation p)) (j s)

def IsTiltRelated (b : Bool) {n : ℕ} {S : Type u} [CommRing S] (Co Cs : StrictLogChart p n S) : Prop :=
  cond b (Co = tiltChart Cs) (Cs = tiltChart Co)

def AreCorrespondingPoints (V : PerfectCompleteValuation p O) (b : Bool) {n : ℕ} {S : Type u} [CommRing S] (Co Cs : StrictLogChart p n S)
    (jo js : S →+* WittVector p O) : Prop :=
  LiesOnChart V Co jo ∧ LiesOnChart V Cs js ∧
    cond b (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds V Cs js (WittVector.constantCoeff.comp jo)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds V Co jo (WittVector.constantCoeff.comp js))

def LiesOver {n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : StrictLogChart p n S) (C' : StrictLogChart p n' S') (Φ : S →+* S')
    (j' : S' →+* WittVector p O) (j : S →+* WittVector p O) : Prop :=
  Ideal.span {j' (C'.definingEquation p)} = Ideal.span {j (C.definingEquation p)} ∧ ∀ s, j' (Φ s) - j s ∈ Ideal.span {j (C.definingEquation p)}

section
variable {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {κ k K : Type u} [Field κ] [CommRing k] [Field K] [Algebra k K]

def DoubleChartSide.blowupModel (sd : DoubleChartSide p C κ k K) : PointSpace k K := normalizedBlowup (spec sd.R) fun R' => spanIn R' (sd.T : Set K)

def DoubleChartSide.boundaryIdeal (sd : DoubleChartSide p C κ k K) : IdealSheaf k K := pullback sd.F.X sd.F.π

def DoubleChartSide.HasValuesOf (V : PerfectCompleteValuation p O) (sd : DoubleChartSide p C κ k K) (w : LocalSeminorm k K) (j : S →+* WittVector p O) : Prop :=
  sd.R ≤ w.R ∧ ∀ (a : sd.R) (s : S), Ideal.Quotient.mk _ s = sd.fch.ι a → w.v a = normAt V C j s

def DoubleChartSide.IsCenter (V : PerfectCompleteValuation p O) (sd : DoubleChartSide p C κ k K) (j : S →+* WittVector p O) (R' : Subalgebra k K) : Prop :=
  R' ∈ sd.blowupModel ∧ ∃ w, sd.HasValuesOf V w j ∧ w.IsCentredAt R'

def DoubleChartSide.IsExtension (V : PerfectCompleteValuation p O) (sd : DoubleChartSide p C κ k K) (j : S →+* WittVector p O) {R' : Subalgebra k K}
    (η : R' →+* UntiltRing V (j (C.definingEquation p))) : Prop :=
  ∀ (a : sd.R) (h : (a : K) ∈ R') (s : S), Ideal.Quotient.mk _ s = sd.fch.ι a → η ⟨a, h⟩ = Ideal.Quotient.mk _ (j s)

def DoubleChartSide.InUnitBall (V : PerfectCompleteValuation p O) (sd : DoubleChartSide p C κ k K) (R' : Subalgebra k K) (j₁ j₂ : S →+* WittVector p O) : Prop :=
  sd.IsCenter V j₁ R' ∧ sd.IsCenter V j₂ R' ∧ ∃ (η₁ : R' →+* UntiltRing V (j₁ (C.definingEquation p))) (η₂ : R' →+* UntiltRing V (j₂ (C.definingEquation p))),
    sd.IsExtension V j₁ η₁ ∧ sd.IsExtension V j₂ η₂ ∧ IsChartFreeNear V (Ideal.span {x : R' | (x : K) ∈ sd.boundaryIdeal R'}) _ η₁ _ η₂ ∧
    ∀ m : R', (m : K) ∈ boundaryMonoid sd.boundaryIdeal R' → ∃ c : O, c ≠ 0 ∧
      untiltRingNorm V _ (η₁ m - Ideal.Quotient.mk _ (WittVector.teichmuller p c)) < V.v c ∧
      untiltRingNorm V _ (η₂ m - Ideal.Quotient.mk _ (WittVector.teichmuller p c)) < V.v c

structure DoubleChartSide.HasCenters (V : PerfectCompleteValuation p O) (sd : DoubleChartSide p C κ k K) : Prop where
  pi : ∀ R' ∈ sd.blowupModel, sd.boundaryIdeal R' = spanIn R' {(sd.π : K)}
  sees : ∀ j, LiesOnChart V C j → ∃ w, sd.HasValuesOf V w j
  cen : ∀ j, LiesOnChart V C j → ∃ R', sd.IsCenter V j R' ∧ (1 : K) ∉ sd.boundaryIdeal R'
  any : ∀ j R' w, LiesOnChart V C j → sd.IsCenter V j R' → sd.HasValuesOf V w j → w.IsCentredAt R'
  uniq : ∀ j R₁ R₂, LiesOnChart V C j → sd.IsCenter V j R₁ → sd.IsCenter V j R₂ → R₁ = R₂
  vals : ∀ j R' w w', LiesOnChart V C j → sd.IsCenter V j R' → sd.HasValuesOf V w j → sd.HasValuesOf V w' j → ∀ a ∈ R', w.v a = w'.v a
  congr : ∀ j j₂ w, LiesOnChart V C j → LiesOver C C (RingHom.id S) j₂ j → sd.HasValuesOf V w j → sd.HasValuesOf V w j₂
  le : ∀ R' ∈ sd.blowupModel, sd.R ≤ R'
  ext : ∀ (j : S →+* WittVector p O) (R' : Subalgebra k K), LiesOnChart V C j → sd.IsCenter V j R' →
    ∃ η : R' →+* UntiltRing V (j (C.definingEquation p)), sd.IsExtension V j η
  extVal : ∀ (j : S →+* WittVector p O) (R' : Subalgebra k K) (η : R' →+* UntiltRing V (j (C.definingEquation p))), LiesOnChart V C j →
    sd.IsCenter V j R' → sd.IsExtension V j η →
    ∀ w, sd.HasValuesOf V w j → ∀ a : R', w.v a = untiltRingNorm V _ (η a)
  extUniq : ∀ (j : S →+* WittVector p O) (R' : Subalgebra k K) (η η' : R' →+* UntiltRing V (j (C.definingEquation p))), LiesOnChart V C j →
    sd.IsCenter V j R' → sd.IsExtension V j η → sd.IsExtension V j η' → η = η'
  ofExt : ∀ (j : S →+* WittVector p O) (A₁ : Subalgebra k K) (η : A₁ →+* UntiltRing V (j (C.definingEquation p))), LiesOnChart V C j →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₁ → spec A₁ ⊆ sd.blowupModel →
    sd.R ≤ A₁ → sd.IsExtension V j η → ∃ R' : Subalgebra k K, R' ∈ spec A₁ ∧ sd.IsCenter V j R' ∧
      (∀ w, sd.HasValuesOf V w j → ∀ a : A₁, w.v a = untiltRingNorm V _ (η a)) ∧
      ∀ η' : R' →+* UntiltRing V (j (C.definingEquation p)), sd.IsExtension V j η' → ∀ (a : A₁) (h : (a : K) ∈ R'), η' ⟨a, h⟩ = η a

structure LogLiftChart (sd : DoubleChartSide p C κ k K) (Rs : Subalgebra k K) where
  S' : Type u
  [instCommRing : CommRing S']
  C' : StrictLogChart p n S'
  L : LogLift p C C'
  A' : Subalgebra k K
  chart : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A'
  sub : spec A' ⊆ sd.blowupModel
  mem : Rs ∈ spec A'
  le : sd.R ≤ A'
  x' : Fin n → A'
  familyProperties : ChartOfAffine C' A' (Ideal.span {∏ i, x' i ^ C'.α i})
  hx : ∀ i, familyProperties.ι (x' i) = Ideal.Quotient.mk _ (C'.coord i)
  pi : Ideal.span {Subalgebra.inclusion le sd.π} = Ideal.span {∏ i, x' i ^ C'.α i}
  compat : ∀ (a : sd.R) (s : S), Ideal.Quotient.mk _ s = sd.fch.ι a →
    Ideal.Quotient.mk _ (L.Φ s) = familyProperties.ι (Subalgebra.inclusion le a)
  g0 : (p : k) = 0 → C.g = 0 → C'.g = 0
  small : ∀ l ∈ C'.xs, ¬ IsUnitIn Rs (x' l : K)
  f₀ : K
  hf₀ : f₀ ∈ sd.T
  gen : ∀ f ∈ sd.T, ∃ c ∈ A', f = f₀ * c
  δ : Fin n → ℕ
  hδ : ∀ l ∉ C'.xs, δ l = 0
  mono : ∃ w : A', IsUnit w ∧ f₀ = ((∏ l, x' l ^ δ l) * w : A')
  z : Ideal S'
  [prime : z.IsPrime]
  ccz : C'.completionIdeal ≤ z
  hz : ∀ (a : A') (s : S'), Ideal.Quotient.mk _ s = familyProperties.ι a → (s ∈ z ↔ ¬ IsUnitIn Rs (a : K))

attribute [instance] LogLiftChart.instCommRing LogLiftChart.prime

def HasChartAtSncPoints (sd : DoubleChartSide p C κ k K) : Prop :=
  ∀ Rs ∈ sd.blowupModel, (1 : K) ∉ sd.boundaryIdeal Rs → IsSncAt sd.boundaryIdeal Rs → Nonempty (LogLiftChart sd Rs)

def LogLiftChart.IsCompletedLocalizationOf {sd : DoubleChartSide p C κ k K} {Rs : Subalgebra k K} (sc sc₁ : LogLiftChart sd Rs) (θ : sc.S' →+* sc₁.S') :
    Prop :=
  sc₁.L.Φ = θ.comp sc.L.Φ ∧ sc₁.C'.τ = θ.comp sc.C'.τ ∧ sc₁.C'.xs = sc.C'.xs ∧ sc₁.C'.α = sc.C'.α ∧
    sc₁.C'.g = θ sc.C'.g ∧
    sc₁.L.wπ = θ sc.L.wπ ∧ sc₁.δ = sc.δ ∧ sc₁.z.comap θ = sc.z ∧ (∀ i, (sc₁.x' i : K) = sc.x' i) ∧
    ∃ h : sc.A' ≤ sc₁.A', ∀ (a : sc.A') (s' : sc.S'), Ideal.Quotient.mk _ s' = sc.familyProperties.ι a →
      Ideal.Quotient.mk _ (θ s') = sc₁.familyProperties.ι (Subalgebra.inclusion h a)

structure PointsCorrespond (V : PerfectCompleteValuation p O) {sd : DoubleChartSide p C κ k K} {Rs : Subalgebra k K} (sc : LogLiftChart sd Rs) : Prop where
  up : ∀ j R', LiesOnChart V C j → sd.IsCenter V j R' → R' ∈ spec sc.A' → ∃ j', LiesOnChart V sc.C' j' ∧ LiesOver C sc.C' sc.L.Φ j' j
  down : ∀ j', LiesOnChart V sc.C' j' → LiesOnChart V C (j'.comp sc.L.Φ) ∧ ∃ R' ∈ spec sc.A', sd.IsCenter V (j'.comp sc.L.Φ) R' ∧
    ∀ w, sd.HasValuesOf V w (j'.comp sc.L.Φ) → ∀ (a : sc.A') (s' : sc.S'), Ideal.Quotient.mk _ s' = sc.familyProperties.ι a →
      w.v a = normAt V sc.C' j' s'
  kap : ∀ g : sc.S', ∃ _ : Algebra κ (ChartQuotient ({ sc.C' with g := g } : StrictLogChart p n sc.S') ⧸
      Ideal.span {Ideal.Quotient.mk (Ideal.span {({ sc.C' with g := g } : StrictLogChart p n sc.S').definingEquation p}) sc.C'.monomial}),
    Algebra.FiniteType κ (ChartQuotient ({ sc.C' with g := g } : StrictLogChart p n sc.S') ⧸
      Ideal.span {Ideal.Quotient.mk (Ideal.span {({ sc.C' with g := g } : StrictLogChart p n sc.S').definingEquation p}) sc.C'.monomial})

end

section
variable {n : ℕ} {S : Type u} [CommRing S] {Co Cs : StrictLogChart p n S} {κ ko Ko ks Ks : Type u} [Field κ] [CommRing ko] [Field Ko]
  [Algebra ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks]

structure MatchedPair (V : PerfectCompleteValuation p O) (b : Bool) (so : DoubleChartSide p Co κ ko Ko) (ss : DoubleChartSide p Cs κ ks Ks) where
  tilt : IsTiltRelated b Co Cs
  chr : cond b ((p : ko) = 0) ((p : ks) = 0 ∧ CharZero Ko)
  h1 : ∀ jo js wo ws, AreCorrespondingPoints V b Co Cs jo js → so.HasValuesOf V wo jo → ss.HasValuesOf V ws js →
    ⨆ f ∈ so.T, wo.v f = ⨆ f ∈ ss.T, ws.v f
  r₀ : ℕ
  γ : Fin n → ℕ
  I : Finset (Fin n)
  hI : 2 * I.card + 1 ≤ r₀
  hα : ∀ i, Cs.α i = r₀ * γ i
  poly : ∀ j j'' w w'', LiesOnChart V Cs j → LiesOnChart V Cs j'' →
    InOpenPolydiscUntilt (V := V) Cs j j'' (fun i => if i ∈ I then (normAt V Cs j (∏ l, Cs.coord l ^ γ l) : ℝ) else 1) →
    ss.HasValuesOf V w j → ss.HasValuesOf V w'' j'' → ⨆ f ∈ ss.T, w''.v f = ⨆ f ∈ ss.T, w.v f
  openPolydiscChartTransfer : ∀ j j'' R', LiesOnChart V Cs j → LiesOnChart V Cs j'' →
    InOpenPolydiscUntilt (V := V) Cs j j'' (fun i => if i ∈ I then (normAt V Cs j (∏ l, Cs.coord l ^ γ l) : ℝ) else 1) →
    ss.IsCenter V j R' → ss.IsCenter V j'' R'
  tubes : ∀ jo₁ js₁ jo₂ js₂ Ro₁ Rs₁ Ro₂ Rs₂, AreCorrespondingPoints V b Co Cs jo₁ js₁ → AreCorrespondingPoints V b Co Cs jo₂ js₂ → so.IsCenter V jo₁ Ro₁ →
    ss.IsCenter V js₁ Rs₁ → so.IsCenter V jo₂ Ro₂ → ss.IsCenter V js₂ Rs₂ → (Ro₂ ≤ Ro₁ ↔ Rs₂ ≤ Rs₁)
  pto : ∀ R' ∈ so.blowupModel, (1 : Ko) ∉ so.boundaryIdeal R' → ∃ j, LiesOnChart V Co j ∧ so.IsCenter V j R'

noncomputable def LogLiftChart.twistedChart {ss : DoubleChartSide p Cs κ ks Ks} {Rs : Subalgebra ks Ks} (sc : LogLiftChart ss Rs) (Co : StrictLogChart p n S) :
    StrictLogChart p n sc.S' := { sc.C' with g := sc.L.wπ * sc.L.Φ Co.g }

structure JacobianData (V : PerfectCompleteValuation p O) (b : Bool) {ss : DoubleChartSide p Cs κ ks Ks} {Rs : Subalgebra ks Ks} (sc : LogLiftChart ss Rs)
    (Co : StrictLogChart p n S) where
  Lo : LogLift p Co (sc.twistedChart Co)
  sameΦ : Lo.Φ = sc.L.Φ
  tilt' : IsTiltRelated b (sc.twistedChart Co) sc.C'
  Del : sc.S'
  μ : Fin n → ℕ
  tieO : IsJacobianDeterminant V Lo Del
  tieS : IsJacobianDeterminant V sc.L Del
  normO : JacobianNormEqMonomial V (sc.twistedChart Co) Del μ
  normS : JacobianNormEqMonomial V sc.C' Del μ
  bir : IsWeaklyBirational sc.L

structure ChartMapData (so : DoubleChartSide p Co κ ko Ko) (Ro : Subalgebra ko Ko) {ss : DoubleChartSide p Cs κ ks Ks} {Rs : Subalgebra ks Ks}
    (sc : LogLiftChart ss Rs) where
  R₁ : Subalgebra ko Ko
  chart : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R₁
  sub : spec R₁ ⊆ so.blowupModel
  le : so.R ≤ R₁
  ρ : R₁ →+* ChartQuotient (sc.twistedChart Co)
  compat : ∀ (a : so.R) (s : S), Ideal.Quotient.mk _ s = so.fch.ι a →
    ρ (Subalgebra.inclusion le a) = Ideal.Quotient.mk _ (sc.L.Φ s)

structure ChartMapProperties {so : DoubleChartSide p Co κ ko Ko} {Ro : Subalgebra ko Ko} {ss : DoubleChartSide p Cs κ ks Ks} {Rs : Subalgebra ks Ks}
    {sc : LogLiftChart ss Rs} (rd : ChartMapData so Ro sc) : Prop where
  mem : Ro ∈ spec rd.R₁
  hz : ∀ a : rd.R₁, rd.ρ a ∈ quotientPrime (sc.twistedChart Co) sc.z ↔ ¬ IsUnitIn Ro (a : Ko)
  pi : Ideal.span {rd.ρ (Subalgebra.inclusion rd.le so.π)} = Ideal.span {Ideal.Quotient.mk _ (sc.twistedChart Co).monomial}
  ft : ((Ideal.Quotient.mk (Ideal.span {rd.ρ (Subalgebra.inclusion rd.le so.π)})).comp rd.ρ).FiniteType
  inj : LocalizedBlowupRing.InjectiveOnPrimesOver rd.ρ (Subalgebra.inclusion rd.le so.π)
  down : LocalizedBlowupRing.GoingDownOver rd.ρ (Subalgebra.inclusion rd.le so.π) (quotientPrime (sc.twistedChart Co) sc.z)

def IsRegularLocalIso {so : DoubleChartSide p Co κ ko Ko} {Ro : Subalgebra ko Ko} {ss : DoubleChartSide p Cs κ ks Ks} {Rs : Subalgebra ks Ks}
    {sc : LogLiftChart ss Rs} (rd : ChartMapData so Ro sc) : Prop :=
  ∃ (_ : (quotientPrime (sc.twistedChart Co) sc.z).IsPrime) (_ : IsLocalRing Ro) (_ : IsRegularLocalRing Ro)
    (ρz : Ro →+* Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z)) (s : ℕ) (ι : Fin s → Fin n) (x0 : Fin s → Ro),
    (∀ (a : rd.R₁) (h : (a : Ko) ∈ Ro), ρz ⟨a, h⟩ = algebraMap _ _ (rd.ρ a)) ∧ IsLocalHom ρz ∧
    (maximalIdeal Ro).map ρz = maximalIdeal _ ∧ (∀ y, ∃ r, y - ρz r ∈ maximalIdeal _) ∧
    Function.Injective ι ∧ (∀ l, l ∈ sc.C'.xs ↔ ∃ i, ι i = l) ∧ IsPartOfRegularSystemOfParameters x0 ∧
    (∀ i, ∃ w, IsUnit w ∧ ρz (x0 i) = algebraMap (ChartQuotient (sc.twistedChart Co)) _ (Ideal.Quotient.mk _ (sc.C'.coord (ι i))) * w) ∧
    so.boundaryIdeal Ro = spanIn Ro {((∏ i, x0 i ^ sc.C'.α (ι i) : Ro) : Ko)}

def ExistsChartMapData (V : PerfectCompleteValuation p O) (b : Bool) (so : DoubleChartSide p Co κ ko Ko) (ss : DoubleChartSide p Cs κ ks Ks) : Prop :=
  ∀ jo js Ro Rs, AreCorrespondingPoints V b Co Cs jo js → so.IsCenter V jo Ro → ss.IsCenter V js Rs → ∀ (sc : LogLiftChart ss Rs) (_ : JacobianData V b sc Co),
    ∃ s ∉ sc.z, ∀ (sc₁ : LogLiftChart ss Rs) (θ : sc.S' →+* sc₁.S'), IsUnit (θ s) → sc.IsCompletedLocalizationOf sc₁ θ →
      ∀ _ : JacobianData V b sc₁ Co, ∃ rd : ChartMapData so Ro sc₁, ChartMapProperties rd

def ChartMapsAreRegularLocalIso (V : PerfectCompleteValuation p O) (b : Bool) (so : DoubleChartSide p Co κ ko Ko) (ss : DoubleChartSide p Cs κ ks Ks) : Prop :=
  ∀ Ro Rs (sc : LogLiftChart ss Rs) (_ : JacobianData V b sc Co) (rd : ChartMapData so Ro sc), ChartMapProperties rd → IsRegularLocalIso rd

def HasLocalIsoAtCenters (V : PerfectCompleteValuation p O) (b : Bool) (so : DoubleChartSide p Co κ ko Ko) (ss : DoubleChartSide p Cs κ ks Ks) (Ro : Subalgebra ko Ko)
    (Rs : Subalgebra ks Ks) : Prop :=
  ∃ (sc : LogLiftChart ss Rs) (_ : JacobianData V b sc Co) (rd : ChartMapData so Ro sc), ChartMapProperties rd ∧ IsRegularLocalIso rd

def HasNearbyCorrespondingLift (V : PerfectCompleteValuation p O) (b : Bool) {ss : DoubleChartSide p Cs κ ks Ks} {Rs : Subalgebra ks Ks} (sc : LogLiftChart ss Rs)
    (Co : StrictLogChart p n S) : Prop :=
  ∀ jo js js', AreCorrespondingPoints V b Co Cs jo js → LiesOnChart V sc.C' js' → LiesOver Cs sc.C' sc.L.Φ js' js →
    ∃ jo' jp, LiesOnChart V (sc.twistedChart Co) jo' ∧ LiesOver Co (sc.twistedChart Co) sc.L.Φ jo' jo ∧ AreCorrespondingPoints V b (sc.twistedChart Co) sc.C' jp js' ∧
      IsNear V (sc.twistedChart Co) jp jo' ∧ chartDistance V (sc.twistedChart Co) jp jo' < 1

def IsSncAtCenterOfCorresponding (V : PerfectCompleteValuation p O) (b : Bool) (so : DoubleChartSide p Co κ ko Ko) (ss : DoubleChartSide p Cs κ ks Ks) : Prop :=
  ∀ jo js Ro Rs, AreCorrespondingPoints V b Co Cs jo js → so.IsCenter V jo Ro → ss.IsCenter V js Rs → IsSncAt ss.boundaryIdeal Rs → IsSncAt so.boundaryIdeal Ro

def ExistsSncCoordsWithEqualNorms (V : PerfectCompleteValuation p O) (b : Bool) (so : DoubleChartSide p Co κ ko Ko) (ss : DoubleChartSide p Cs κ ks Ks) : Prop :=
  ∀ jo js Ro Rs, AreCorrespondingPoints V b Co Cs jo js → so.IsCenter V jo Ro → ss.IsCenter V js Rs → IsSncAt ss.boundaryIdeal Rs →
    ∃ (Cs' : LogCoordinates Rs (ss.boundaryIdeal Rs)) (Co' : LogCoordinates Ro (so.boundaryIdeal Ro)) (h : Cs'.r = Co'.r), IsPositiveOrthant Cs' ∧ IsPositiveOrthant Co' ∧
      ∀ jo₂ js₂ wo ws R', AreCorrespondingPoints V b Co Cs jo₂ js₂ → so.HasValuesOf V wo jo₂ → ss.HasValuesOf V ws js₂ → ss.IsCenter V js₂ R' → Rs ≤ R' →
        ∀ i, ws.v ((Cs'.e i : Ksˣ) : Ks) = wo.v ((Co'.e (Fin.cast h i) : Koˣ) : Ko)

def UnitBallsCorrespond (V : PerfectCompleteValuation p O) (b : Bool) (so : DoubleChartSide p Co κ ko Ko) (ss : DoubleChartSide p Cs κ ks Ks) : Prop :=
  ∀ jo js Ro Rs, AreCorrespondingPoints V b Co Cs jo js → so.IsCenter V jo Ro → ss.IsCenter V js Rs → IsSncAt ss.boundaryIdeal Rs →
    ∀ jo₂ js₂, AreCorrespondingPoints V b Co Cs jo₂ js₂ → (ss.InUnitBall V Rs js js₂ ↔ so.InUnitBall V Ro jo jo₂)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
