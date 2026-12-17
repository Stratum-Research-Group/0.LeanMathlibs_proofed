import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ReductionData
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FlatModelFrame
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

structure PolynomialChartData (η : K →ₐ[k] P) (M B₀ : IntermediateField k K) {m : ℕ} (Ψ : M →ₐ[k] series m P) : Prop where
  const : ∀ h : M, constantCoeff (Ψ h) = η h
  contr : ∀ (h : M) I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖
  le : B₀ ≤ M
  base : ∀ h : M, (h : K) ∈ B₀ → Ψ h = C (η h)
  et : ∃ y : Fin m → M, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun l => Ψ (y l)) ∧
    ∀ h : M, IsSeparable (B₀ ⊔ IntermediateField.adjoin k (Set.range fun l => (y l : K)) :
      IntermediateField k K) (h : K)
  max : ∀ (E : FieldExtensionData k P) (m' : ℕ) (Ψ' : M →ₐ[k] series m' E.Q), (∀ h : M, constantCoeff (Ψ' h) = E.i (η h)) →
    (∀ (h : M) I, ‖coeff I (Ψ' h)‖ ≤ ‖η h‖) → (∀ h : M, (h : K) ∈ B₀ → Ψ' h = C (E.i (η h))) →
    ∃ τ : Fin m → series m' E.Q, (∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ l) ∧ constantCoeff (τ l) = 0) ∧
      ∀ h, Ψ' h = subst τ (map (E.i : P →+* E.Q) (Ψ h))

def JacobianProperty {M : IntermediateField k K} {m : ℕ} (Ψ : M →ₐ[k] series m P) : Prop :=
  ∃ y : Fin m → series m P, (∀ l, y l ∈ Submodule.span P (Set.range Ψ) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (y l)) ∧
    ∀ (G : MvPolynomial (Fin m) P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖

def ChartCompatibility (η : K →ₐ[k] P) {M : IntermediateField k K} {m : ℕ} (Ψ : M →ₐ[k] series m P) : Prop :=
  ∀ h : M, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (Ψ h)‖ < ‖η h‖

def LiesOver {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ} (H : NormalHull η M B₀ m)
    (Ψ : M →ₐ[k] series m P) : Prop :=
  ∃ c : Fin m → series m P, IsAutomorphism c ∧ (∀ l, constantCoeff (c l) = 0) ∧ ∀ h, subst c (H.ex h) = Ψ h

noncomputable def chartBasis (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} (t : Fin n → K)
    (j : ℕ) : IntermediateField k K := IntermediateField.adjoin k (t '' {m | (m : ℕ) < j})

noncomputable def hasseDeriv {σ : Type} [Fintype σ] (I : σ →₀ ℕ) (f : MvPowerSeries σ P) : MvPowerSeries σ P :=
  fun J => (∏ s, ((J s + I s).choose (I s) : P)) * coeff (J + I) f

variable {p n j : ℕ} {t : Fin n → K}

noncomputable def supNorm {j : ℕ} (δ : Fin j → series j P) : ℝ := ⨆ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ m - X m)

structure DeckTransformationProperties {ι : K →ₐ[k] P} (S : ChartPredatum p ι t j) (hj : j ≤ n) : Prop where
  ex : ∀ a a', IsInSameBlock S hj a a' → ∃! δ, IsDeckTransformation S hj δ ∧ a' = fun m => evalAt a (δ m)
  same : ∀ δ, IsDeckTransformation S hj δ → ∀ a, IsInDomain a → IsInSameBlock S hj a fun m => evalAt a (δ m)
  mul : ∀ δ δ', IsDeckTransformation S hj δ → IsDeckTransformation S hj δ' → IsDeckTransformation S hj fun m => comparison δ (δ' m)
  disp : ∀ δ, IsDeckTransformation S hj δ → supNorm δ < 1
  fin : ∀ ρ : ℝ, ρ < 1 → {δ | IsDeckTransformation S hj δ ∧ supNorm δ ≤ ρ}.Finite
  hom : ∀ ρ : ℝ, AllHomsAgree k (beta S hj) {δ | IsDeckTransformation S hj δ ∧ supNorm δ ≤ ρ}
  bc : ∀ (E : FieldExtensionData k P) (S' : ChartPredatum p (E.i.comp ι) t j), IsBaseChange S E S' →
    (∀ δ', IsDeckTransformation S' hj δ' ↔ ∃ δ, IsDeckTransformation S hj δ ∧ δ' = fun m => map (E.i : P →+* E.Q) (δ m)) ∧
    ∀ a a', IsInSameBlock S' hj a a' ↔ IsInDomain a ∧ ∃ δ', IsDeckTransformation S' hj δ' ∧ a' = fun m => evalAt a (δ' m)

structure ChartDatum [IsUltrametricDist P] (p : ℕ) (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
    (κ : ExtensionKind) where
  P₀ : Type u
  [instNormedFieldField : NormedField P₀]
  [um : IsUltrametricDist P₀]
  [instAlgebraSourceRingTargetRing : Algebra k P₀]
  big₀ : LargeAction k P₀
  ι₀ : K →ₐ[k] P₀
  iso₀ : ∀ h, ‖ι₀ h‖ = ‖η h‖
  S₀ : ChartPredatum p ι₀ t j
  J₀ : S₀.ideal
  w₀ : Fin j → series j P₀
  β₀ : Fin j → series j P₀
  st₀ : IsTowerLevel S₀ hj κ w₀ β₀
  i₀ : P₀ →ₐ[k] P
  T : LiftedReductionData p η n 0 j (n - j)
  cnt : T.count
  P₀_eq : ∀ x, x ∈ T.P₀ ↔ x ∈ Set.range i₀
  B₀_eq : T.B₀ = chartBasis k t j
  O : Subalgebra P₀ (series n P₀)
  O_eq : ∀ f, f ∈ O ↔ IsBounded f
  ξ : O →+* P
  ξ_iso : ∀ f : O, ‖ξ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P₀)
  ξ_C : ∀ c, ξ (algebraMap P₀ O c) = i₀ c
  ξ_L : ∀ (h : S₀.M) (f : O), (f : series n P₀) = S₀.Φ h → ξ f = η h
  K'_O : ∀ (f : O) (g : series j P₀), IsBounded g → (f : series n P₀) = chartLift hj (subst w₀ g) → ξ f ∈ T.K'
  K'_imm : ∀ x ∈ T.K', x ≠ 0 → ∃ (a b : O) (g g' : series j P₀), IsBounded g ∧ IsBounded g' ∧
    (a : series n P₀) = chartLift hj (subst w₀ g) ∧ (b : series n P₀) = chartLift hj (subst w₀ g') ∧ ‖x - ξ a / ξ b‖ < ‖x‖
  u_eq : ∀ i (f : O), (f : series n P₀) = chartLift hj (w₀ i) → (T.u i : P) = ξ f
  Kj : Subfield P
  KKj : Subfield P
  Kj_eq : Kj = T.K' ⊔ Subfield.closure {x | ∃ (f : O) (g : series j P₀), (f : series n P₀) = chartLift hj g ∧ x = ξ f}
  Kj_sph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Kj
  uj : Fin j → Kj
  uj_eq : ∀ i (f : O), (f : series n P₀) = X (Fin.castLE hj i) → (uj i : P) = ξ f
  opbj : IsOrthogonalBasis p uj
  KKj_closed : IsClosed (KKj : Set P)
  Kj_le : Kj ≤ KKj
  O_le : ∀ f, ξ f ∈ KKj
  KK_eq : T.KK = KKj ⊔ η.fieldRange.toSubfield
  εj : Fin n → KKj
  εj_eq : ∀ i (f : O), (f : series n P₀) = X i → (εj i : P) = ξ f
  opbKj : IsOrthogonalBasis p εj
  ζ : {f : MvPowerSeries (valuationVector n j) Kj // IsBounded f} → KKj
  ζ_add : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g
  ζ_mul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g
  ζ_iso : ∀ f, ‖ζ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f.1
  ζ_C : ∀ (c : Kj) f, f.1 = C c → (ζ f : P) = c
  ζ_O : ∀ (g : O) f, (∀ I (a : O), (a : series n P₀) = chartLift hj (coordinateValuation hj g I) → ((coeff I f.1 : Kj) : P) = ξ a) →
    (ζ f : P) = ξ g
  ζ_dense : ∀ (x : KKj) (e : ℝ), 0 < e → ∃ f g, ‖x - ζ f / ζ g‖ < e
  S : ChartPredatum p η t j
  M_eq : S.M = S₀.M
  Φ_eq : ∀ (h : S₀.M) (h' : S.M) I (f : O), (h' : K) = h → (f : series n P₀) = hasseDeriv I (S₀.Φ h) →
    coeff I (S.Φ h') = ξ f
  J : S.ideal
  tayj : KKj →+* series n P
  tayj_c : ∀ x, constantCoeff (tayj x) = x
  tayj_ε : ∀ m, tayj (εj m) = C (εj m : P) + X m
  tayj_le : ∀ x I, ‖coeff I (tayj x)‖ ≤ ‖x‖
  c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) P
  c_int : ∀ m, IntegralityCondition (c m) ∧ constantCoeff (c m) = 0
  coefficient_taylor : ∀ (x : KKj) (hx : (x : P) ∈ T.KK), T.taylorExpansion ⟨x, hx⟩ = subst c (tayj x)
  w : Fin j → series j P
  β' : Fin j → series j P
  st : IsTowerLevel S hj κ w β'
  w_eq : ∀ i, T.st i = subst c (chartLift hj (w i))
  tay' : T.K' →+* series j P
  tay'_c : ∀ x, constantCoeff (tay' x) = x
  tay'_u : ∀ m, tay' (T.u m) = C (T.u m : P) + X m
  tay'_le : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖
  tay'_eq : ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x)
  Hj : NormalHull η S.M T.B₀ (n - j)
  Hj_over : ∃ e : Fin (n - j) ≃ valuationVector n j, ∃ Ψ : S.M →ₐ[k] series (n - j) P, LiesOver Hj Ψ ∧
    ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h))
  divisor_isCartier : ∀ (r : ℕ) (h : Fin r → S.M) (A : Matrix (Fin r) (Fin r) Kj),
    (∀ (y : Fin r → Kj) a, ‖y a‖ ≤ ‖∑ b, (y b : P) * ∑ l, (A b l : P) * η (h l)‖) →
    ∀ (y : Fin r → P) a, ‖y a‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ b, y b • ∑ l, (A b l : P) • Hj.ex (h l))
attribute [instance] ChartDatum.instNormedFieldField ChartDatum.um ChartDatum.instAlgebraSourceRingTargetRing
end

variable (k : Type u) [Field k] (p : ℕ)

def IsTrueAtAllIsometricEmbeddings (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P],
    Valuation K ℝ≥0 → (K →ₐ[k] P) → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P), IsValuedFunctionFieldOverGround k v → IsBroad k v → (∀ g, ‖η g‖ = v g) → X v η

def ExistsChartDatumEverywhere (κ : ExtensionKind) (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n},
    Valuation K ℝ≥0 → ℕ → ChartDatum p η t j hj κ → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j ≤ n),
    (∀ g, ‖η g‖ = v g) → Frame k p v t s → s ≤ j → ∀ Y : ChartDatum p η t j hj κ, X v s Y

def InitialDomain : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), IsValuedFunctionFieldOverGround k v → IsBroad k v →
    ∃ (n : ℕ) (t : Fin n → K) (s : ℕ), Frame k p v t s ∧ (n : Cardinal.{u}) = Algebra.trdeg k K ∧
      s ≤ rationalRank k v + residueTranscendenceDegree k v ∧ ChartState k p v t n
def maximalDenseEmbedding : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : ChartPredatum p η t j), LargeAction k P → HasTowerLevel S hj .top
def ExistsDenseEmbedding : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} v η => ∀ (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j ≤ n)
  (S : ChartPredatum p η t j) (κ : ExtensionKind), Frame k p v t s → s ≤ j → LargeAction k P → S.ideal → HasTowerLevel S hj κ →
  (κ = .inv → DeckTransformationProperties S hj) →
  ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q) (η₁ : K →ₐ[k] Q)
    (Y : ChartDatum p η₁ t j hj κ), (∀ g, ‖η₁ g‖ = v g) ∧
    (DeckTransformationProperties S hj → DeckTransformationProperties Y.S₀ hj) ∧ (FiniteDeckGroup Y.S₀ hj → DeckTransformationProperties S hj → FiniteDeckGroup S hj)
def ChartAlgebra : Prop := IsTrueAtAllIsometricEmbeddings k fun {K _ _ _ _ _ _} _ η => ∀ (n n' j m : ℕ) (T : LiftedReductionData p η n n' j m),
  T.toReductionSetting.orthogonalComplement ∧ ∀ (r : ℕ) (h₀ : Fin (r + 1) → K), h₀ 0 = 1 →
    LinearIndependent T.K' (fun s => η (h₀ s)) →
    ∃ (F : OrthogonalFrame T.toReductionSetting) (hr : r + 1 ≤ F.M), ∀ s, F.h (Fin.castLE hr s) = h₀ s
def BallContainment : Prop := IsTrueAtAllIsometricEmbeddings k fun _ η => ∀ (n n' j m : ℕ) (T : LiftedReductionData p η n n' j m) (F : OrthogonalFrame T.toReductionSetting), ball T F
def ChartDatumExists (κ : ExtensionKind) : Prop := ExistsChartDatumEverywhere k p κ fun _ _ Y => ∀ F : OrthogonalFrame Y.T.toReductionSetting, Nonempty (ReductionData F)
def FiniteDomain : Prop := ExistsChartDatumEverywhere k p .inv fun {_ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckTransformationProperties Y.S₀ hj →
  ∀ (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F), Δ.IsWound → {a | pairing Y.S hj 0 a}.Finite

def ConvexHullProperty : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => LargeAction k P →
  ∀ (M B₀ : IntermediateField k K) (a m : ℕ) (Ψ : M →ₐ[k] series m P), (∀ g : K, g ^ p ^ a ∈ M) →
    PolynomialChartData η M B₀ Ψ → JacobianProperty Ψ → ChartCompatibility η Ψ →
    ∃ (E : FieldExtensionData k P) (H : NormalHull (E.i.comp η) M B₀ m) (Ψ' : M →ₐ[k] series m E.Q),
      (∀ h, Ψ' h = map (E.i : P →+* E.Q) (Ψ h)) ∧ LiesOver H Ψ'
def IsInvertibleChart : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : ChartPredatum p η t j), LargeAction k P → IsSeparatingBasis k t → DeckTransformationProperties S hj → FiniteDeckGroup S hj → HasTowerLevel S hj .inv
def IsFlatChart : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : ChartPredatum p η t j), LargeAction k P → IsSeparatingBasis k t → {a | pairing S hj 0 a}.Finite → HasTowerLevel S hj .flat

def ValueGroupCondition : Prop := IsTrueAtAllIsometricEmbeddings k fun v η => ∀ (n n' j m : ℕ) (T : LiftedReductionData p η n n' j m) (F : OrthogonalFrame T.toReductionSetting)
  (Δ : ReductionData F), T.toReductionSetting.orthogonalComplement → T.count → ¬ Δ.IsWound → PolynomialAction k v
def DeckTransformationsExist : Prop := ExistsChartDatumEverywhere k p .top fun {_ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckTransformationProperties Y.S hj
def ExponentCondition : Prop := ExistsChartDatumEverywhere k p .top fun {_ _ _ _ _ _ _ _ _ _ _ hj} v _ Y => DeckTransformationProperties Y.S₀ hj →
  DeckTransformationProperties Y.S hj → ¬ FiniteDeckGroup Y.S₀ hj → Y.T.toReductionSetting.orthogonalComplement → Nonempty (OrthogonalFrame Y.T.toReductionSetting) → PolynomialAction k v

def chartPolynomial : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} v η => ∀ (n : ℕ) (t : Fin n → K) (s j : ℕ) (_ : j ≤ n)
  (S : ChartPredatum p η t j), Frame k p v t s → s ≤ j → LargeAction k P →
  ∃ (e : Fin (n - j) ≃ valuationVector n j) (Ψ₀ : S.M →ₐ[k] series (n - j) P)
    (Ψ : (⊤ : IntermediateField k K) →ₐ[k] series (n - j) P),
    (∀ h I, coeff I (Ψ₀ h) = coeff (Finsupp.mapDomain e I) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h))) ∧
    PolynomialChartData η S.M (chartBasis k t j) Ψ₀ ∧ PolynomialChartData η ⊤ (chartBasis k t j) Ψ ∧ ChartCompatibility η Ψ₀ ∧ ChartCompatibility η Ψ ∧ (S.ideal → JacobianProperty Ψ₀ ∧ JacobianProperty Ψ)
def CoordinateLineDomain : Prop := IsTrueAtAllIsometricEmbeddings k fun {K _ _ _ _ _ _} v η => ∀ (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n),
  Frame k p v t s → s ≤ j → ∀ (Y : ChartDatum p η t (j + 1) hj .flat) (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F),
    Y.T.toReductionSetting.orthogonalComplement → ReductionData.IsWound Δ → PolynomialAction k v ∨ ChartState k p v t j

def TerminalDomain : Prop := ExistsChartDatumEverywhere k p .top fun {_ _ _ _ _ _ _ _ n _ j hj} _ s Y => j = s → j < n →
  DeckTransformationProperties Y.S₀ hj → ∀ (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F), Y.T.toReductionSetting.orthogonalComplement → ¬ Δ.IsWound

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
