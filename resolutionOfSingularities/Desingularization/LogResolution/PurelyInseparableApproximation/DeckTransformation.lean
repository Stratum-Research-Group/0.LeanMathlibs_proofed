import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PurelyInseparableApproximation.GroundFieldApproximation
import Desingularization.LogResolution.UniformizationStates.ValuedPBasisFrames
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

structure IsUniversalPolydisc (η : K →ₐ[k] P) (M B₀ : IntermediateField k K) {m : ℕ} (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Prop where
  const : ∀ h : M, constantCoeff (Ψ h) = η h
  contr : ∀ (h : M) I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖
  le : B₀ ≤ M
  base : ∀ h : M, (h : K) ∈ B₀ → Ψ h = C (η h)
  et : ∃ y : Fin m → M, Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun l => Ψ (y l)) ∧
    ∃ (l : ℕ) (tb : Fin l → M), (B₀ : Set K) = (IntermediateField.adjoin k (Set.range fun i => (tb i : K)) : Set K) ∧
      Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) (Sum.elim tb y)
  max : ∀ (E : BigIsometricExtension k P) (m' : ℕ) (Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m' E.Q), (∀ h : M, constantCoeff (Ψ' h) = E.i (η h)) →
    (∀ (h : M) I, ‖coeff I (Ψ' h)‖ ≤ ‖η h‖) → (∀ h : M, (h : K) ∈ B₀ → Ψ' h = C (E.i (η h))) →
    ∃ τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m' E.Q, (∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ l) ∧ constantCoeff (τ l) = 0) ∧
      ∀ h, Ψ' h = subst τ (map (E.i : P →+* E.Q) (Ψ h))

def HasIndependentIntegralSpan {M : IntermediateField k K} {m : ℕ} (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Prop :=
  ∃ y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ l, y l ∈ Submodule.span P (Set.range Ψ) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (y l)) ∧
    ∀ (G : MvPolynomial (Fin m) P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖

def IsStrictContraction (η : K →ₐ[k] P) {M : IntermediateField k K} {m : ℕ} (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Prop :=
  ∀ h : M, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (Ψ h)‖ < ‖η h‖

def IsHullOver {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ} (H : PolydiscHull η M B₀ m)
    (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Prop :=
  ∃ c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c ∧ (∀ l, constantCoeff (c l) = 0) ∧ ∀ h, subst c (H.ex h) = Ψ h

noncomputable def baseSubfield (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} (t : Fin n → K)
    (j : ℕ) : IntermediateField k K := IntermediateField.adjoin k (t '' {m | (m : ℕ) < j})

noncomputable def hasseDeriv {σ : Type} [Fintype σ] (I : σ →₀ ℕ) (f : MvPowerSeries σ P) : MvPowerSeries σ P :=
  fun J => (∏ s, ((J s + I s).choose (I s) : P)) * coeff (J + I) f

variable {p n j : ℕ} {t : Fin n → K}

noncomputable def displacement {j : ℕ} (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : ℝ := ⨆ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m)

structure DeckTransformProperties {ι : K →ₐ[k] P} (S : TangentModelData p ι t j) (hj : j ≤ n) : Prop where
  ex : ∀ a a', SameBlock S hj a a' → ∃! δ, IsDeckTransformation S hj δ ∧ a' = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m)
  same : ∀ δ, IsDeckTransformation S hj δ → ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → SameBlock S hj a fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m)
  mul : ∀ δ δ', IsDeckTransformation S hj δ → IsDeckTransformation S hj δ' → IsDeckTransformation S hj fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m)
  disp : ∀ δ, IsDeckTransformation S hj δ → displacement δ < 1
  fin : ∀ ρ : ℝ, ρ < 1 → {δ | IsDeckTransformation S hj δ ∧ displacement δ ≤ ρ}.Finite
  hom : ∀ ρ : ℝ, Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k (baseMap S hj) {δ | IsDeckTransformation S hj δ ∧ displacement δ ≤ ρ}
  bc : ∀ (E : BigIsometricExtension k P) (S' : TangentModelData p (E.i.comp ι) t j), IsBaseChange S E S' →
    (∀ δ', IsDeckTransformation S' hj δ' ↔ ∃ δ, IsDeckTransformation S hj δ ∧ δ' = fun m => map (E.i : P →+* E.Q) (δ m)) ∧
    ∀ a a', SameBlock S' hj a a' ↔ Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∃ δ', IsDeckTransformation S' hj δ' ∧ a' = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ' m)

structure DescentLevel [IsUltrametricDist P] (p : ℕ) (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
    (κ : QuotientKind) where
  P₀ : Type u
  [instNormedFieldBaseField : NormedField P₀]
  [um : IsUltrametricDist P₀]
  [instAlgebraBaseField : Algebra k P₀]
  big₀ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P₀
  ι₀ : K →ₐ[k] P₀
  iso₀ : ∀ h, ‖ι₀ h‖ = ‖η h‖
  S₀ : TangentModelData p ι₀ t j
  J₀ : S₀.HasNormDetectingFibers
  w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀
  β₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀
  st₀ : IsQuotientCoordinates S₀ hj κ w₀ β₀
  i₀ : P₀ →ₐ[k] P
  T : SettingWithHull p η n 0 j (n - j)
  cnt : T.HasCountableFiberComponents
  P₀_eq : ∀ x, x ∈ T.P₀ ↔ x ∈ Set.range i₀
  B₀_eq : T.B₀ = baseSubfield k t j
  O : Subalgebra P₀ (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀)
  O_eq : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f
  ξ : O →+* P
  ξ_iso : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀)
  ξ_C : ∀ c, ξ (algebraMap P₀ O c) = i₀ c
  ξ_L : ∀ (h : S₀.M) (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = S₀.Φ h → ξ f = η h
  K'_O : ∀ (f : O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj (subst w₀ g) → ξ f ∈ T.K'
  K'_imm : ∀ x ∈ T.K', x ≠ 0 → ∃ (a b : O) (g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' ∧
    (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj (subst w₀ g) ∧ (b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj (subst w₀ g') ∧ ‖x - ξ a / ξ b‖ < ‖x‖
  u_eq : ∀ i (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj (w₀ i) → (T.u i : P) = ξ f
  Kj : Subfield P
  KKj : Subfield P
  Kj_eq : Kj = T.K' ⊔ Subfield.closure {x | ∃ (f : O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj g ∧ x = ξ f}
  Kj_sph : Desingularization.AbsorbingWords.SphericallyComplete Kj
  uj : Fin j → Kj
  uj_eq : ∀ i (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = X (Fin.castLE hj i) → (uj i : P) = ξ f
  opbj : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p uj
  KKj_closed : IsClosed (KKj : Set P)
  Kj_le : Kj ≤ KKj
  O_le : ∀ f, ξ f ∈ KKj
  KK_eq : T.KK = KKj ⊔ η.fieldRange.toSubfield
  εj : Fin n → KKj
  εj_eq : ∀ i (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = X i → (εj i : P) = ξ f
  opbKj : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p εj
  ζ : {f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → KKj
  ζ_add : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g
  ζ_mul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g
  ζ_iso : ∀ f, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1
  ζ_C : ∀ (c : Kj) f, f.1 = C c → (ζ f : P) = c
  ζ_O : ∀ (g : O) f, (∀ I (a : O), (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj (fiberCoeff hj g I) → ((coeff I f.1 : Kj) : P) = ξ a) →
    (ζ f : P) = ξ g
  ζ_dense : ∀ (x : KKj) (e : ℝ), 0 < e → ∃ f g, ‖x - ζ f / ζ g‖ < e
  S : TangentModelData p η t j
  M_eq : S.M = S₀.M
  Φ_eq : ∀ (h : S₀.M) (h' : S.M) I (f : O), (h' : K) = h → (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = hasseDeriv I (S₀.Φ h) →
    coeff I (S.Φ h') = ξ f
  J : S.HasNormDetectingFibers
  tayj : KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P
  tayj_c : ∀ x, constantCoeff (tayj x) = x
  tayj_ε : ∀ m, tayj (εj m) = C (εj m : P) + X m
  tayj_le : ∀ x I, ‖coeff I (tayj x)‖ ≤ ‖x‖
  c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) P
  c_int : ∀ m, CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0
  taylor_eq_subst_coordSeries_taylorCompleted : ∀ (x : KKj) (hx : (x : P) ∈ T.KK), T.taylor ⟨x, hx⟩ = subst c (tayj x)
  w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  st : IsQuotientCoordinates S hj κ w β'
  w_eq : ∀ i, T.st i = subst c (baseToAll hj (w i))
  tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  tay'_c : ∀ x, constantCoeff (tay' x) = x
  tay'_u : ∀ m, tay' (T.u m) = C (T.u m : P) + X m
  tay'_le : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖
  tay'_eq : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x)
  Hj : PolydiscHull η S.M T.B₀ (n - j)
  Hj_over : ∃ e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j, ∃ Ψ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P, IsHullOver Hj Ψ ∧
    ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (restrictToFiber (j := j) (S.Φ h))
  hull_matrix_compatible : ∀ (r : ℕ) (h : Fin r → S.M) (A : Matrix (Fin r) (Fin r) Kj),
    (∀ (y : Fin r → Kj) a, ‖y a‖ ≤ ‖∑ b, (y b : P) * ∑ l, (A b l : P) * η (h l)‖) →
    ∀ (y : Fin r → P) a, ‖y a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, (A b l : P) • Hj.ex (h l))
  sF : ℕ
  eF : ℕ
  small₀ : CardLtResidueField (Set.range ι₀)
  fiberCloseToConstantBase : HasFiberCloseToConstant k p S₀ sF eF
  fiberCloseToConstant : HasFiberCloseToConstant k p S sF eF
  l_eq : T.l = j
  tb_eq : ∀ i : Fin T.l, T.tb i = t (Fin.castLE hj (Fin.cast l_eq i))
  kst_le : ∀ c ∈ T.an.kst, c ∈ S₀.M
  kst_eq : T.an.kst = Subfield.closure ((Set.range fun c : T.an.kap => (c : K) ^ p ^ T.an.a) ∪
    Set.range fun i => (T.an.s0 i : K))
  e''_eq : T.an.e'' = sF + eF - max j sF
  ss_eq : ∀ b : Fin T.an.e'', ∃ m : Fin n, (m : ℕ) = max j sF + b ∧ (T.an.ss b : K) = t m ^ p ^ T.an.a
  sg0 : Fin T.an.e'' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀
  sg0_int : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sg0 b) ∧ CoeffNormLeOne (sg0 b)
  al0 : T.an.kst →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀
  al0_int : ∀ c, CoeffNormLeOne (al0 c)
  al0_ss : ∀ b, al0 (T.an.ss b) = sg0 b
  al0_lnk : ∀ c : T.an.kst, Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ ⟨c, kst_le c c.2⟩ - baseToAll hj (subst w₀ (al0 c))) ≤ T.an.ρ0
  al_eq : ∀ (c : T.an.kst) (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = baseToAll hj (subst w₀ (al0 c)) → ((T.an.al c : T.K') : P) = ξ f
attribute [instance] DescentLevel.instNormedFieldBaseField DescentLevel.um DescentLevel.instAlgebraBaseField
end

variable (k : Type u) [Field k] (p : ℕ)

def IsNormalizedGroundField [Fact p.Prime] {K : Type u} [Field K] {v : Valuation K ℝ≥0} (G : GroundField p K v) : Prop :=
  ∃ (a b c d M : ℕ) (sI : Fin a → G.kap) (W : Fin b → K) (x' : Fin c → K) (s' : Fin d → G.kap) (t'' : Fin M → K),
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim (fun i => (sI i : K)) (Sum.elim W (Sum.elim x' (Sum.elim (fun i => (s' i : K)) t'')))) ∧
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim sI s') ∧
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsResiduePBasis p v (Sum.elim (fun i => (sI i : K)) W) ∧
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsValueGroupModPBasis p v x' ∧
    Desingularization.AlgebraicIndependentResidues G.kap v W

def ForallSmallIsometricPoint (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {v : Valuation K ℝ≥0}, GroundField p K v → (K →ₐ[k] P) → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (η : K →ₐ[k] P), (∃ x : K, v x ≠ 0 ∧ v x ≠ 1) → Desingularization.LogResolution.ThickLocalUniformization.IsThick p v →
      (∀ g, ‖η g‖ = v g) → CardLtResidueField (Set.range η) → X G η

def ForallDescentLevel (κ : QuotientKind) (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {v : Valuation K ℝ≥0} {G : GroundField p K v} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
    {hj : j ≤ n}, ℕ → ℕ → DescentLevel p η t j hj κ → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (hj : j ≤ n),
    (∀ g, ‖η g‖ = v g) → ValuedPBasisFrame k p v G t s e' → s ≤ j → ∀ Y : DescentLevel p η t j hj κ, Y.sF = s → Y.eF = e' →
      Y.T.an.kap = G.kap → X (G := G) s e' Y

def ExistsInitialState [Fact p.Prime] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (G : GroundField p K v),
    (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) → (∃ x : K, v x ≠ 0 ∧ v x ≠ 1) →
    Desingularization.LogResolution.ThickLocalUniformization.IsThick p v → IsNormalizedGroundField p G →
    ((Desingularization.rationalRank v + Desingularization.residueTrdeg G.kap v : ℕ) : Cardinal.{u}) < Algebra.trdeg G.kap K →
    ∃ (G' : GroundField p K v), G'.kap = G.kap ∧
      ∃ (n : ℕ) (t : Fin n → K) (s e' : ℕ), ValuedPBasisFrame k p v G' t s e' ∧ ExistsTangentModelState k p v t n s e'

def HasNormalFormEverywhere : Prop := ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : TangentModelData p η t j), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → HasQuotientCoordinates S hj .top

def NormalFormExists : Prop := ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ v} G η => ∀ (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (hj : j ≤ n)
  (S : TangentModelData p η t j) (κ : QuotientKind), ValuedPBasisFrame k p v G t s e' → s ≤ j → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → S.HasNormDetectingFibers → HasFiberCloseToConstant k p S s e' → HasQuotientCoordinates S hj κ →
  (κ = .inv → DeckTransformProperties S hj) →
  ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q) (η₁ : K →ₐ[k] Q)
    (Y : DescentLevel p η₁ t j hj κ), (∀ g, ‖η₁ g‖ = v g) ∧ CardLtResidueField (Set.range η₁) ∧ Y.sF = s ∧ Y.eF = e' ∧
    Y.T.an.kap = G.kap ∧
    (DeckTransformProperties S hj → DeckTransformProperties Y.S₀ hj) ∧ (DeckTransformationsFinite Y.S₀ hj → DeckTransformProperties S hj → DeckTransformationsFinite S hj)

def OrthonormalFrameExtension : Prop := ForallSmallIsometricPoint k p fun {K _ _ _ _ _ _ _} _ η => ∀ (n n' j m : ℕ) (T : SettingWithHull p η n n' j m),
  T.toUltrametricSetting.OrthonormalOverUnitBall ∧ ∀ (r : ℕ) (h₀ : Fin (r + 1) → K), h₀ 0 = 1 →
    LinearIndependent T.K' (fun s => η (h₀ s)) →
    ∃ (F : OrthonormalFlagFrame T.toUltrametricSetting) (hr : r + 1 ≤ F.M), ∀ s, F.h (Fin.castLE hr s) = h₀ s

def FrameEnlargesToDatum (κ : QuotientKind) : Prop := ForallDescentLevel k p κ fun _ _ Y => ∀ F : OrthonormalFlagFrame Y.T.toUltrametricSetting, ∃ F' : OrthonormalFlagFrame Y.T.toUltrametricSetting,
  (∃ e : Fin F.M ↪ Fin F'.M, ∀ l, F'.h (e l) = F.h l) ∧ Nonempty (FrobeniusFiniteFrameDatum F')

def FinitePairsOfWound : Prop := ForallDescentLevel k p .inv fun {_ _ _ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckTransformProperties Y.S₀ hj →
  ∀ (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F), Δ.IsWound → {a | SameBetaValues Y.S hj 0 a}.Finite

def ExistsHull : Prop := ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ _} _ η => Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
  ∀ (M B₀ : IntermediateField k K) (a m : ℕ) (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P), (∀ g : K, g ^ p ^ a ∈ M) →
    IsUniversalPolydisc η M B₀ Ψ → HasIndependentIntegralSpan Ψ → IsStrictContraction η Ψ →
    ∀ (κM : Subfield M) (e0 e'' : ℕ) (s0 : Fin e0 → κM) (ss : Fin e'' → κM) (ρ : ℝ), ρ < 1 →
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss) → (∀ i, ((s0 i : M) : K) ∈ B₀) → Algebra.EssFiniteType κM M →
    (∀ c : κM, c ≠ 0 → ‖η ((c : M) : K)‖ = 1) →
    (∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ (ss b : M) - C (η ((ss b : M) : K))) ≤ ρ) →
    ∃ (E : BigIsometricExtension k P) (H : PolydiscHull (E.i.comp η) M B₀ m) (Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q),
      (∀ h, Ψ' h = map (E.i : P →+* E.Q) (Ψ h)) ∧ IsHullOver H Ψ'

def ExistsInvariantDescentLevel : Prop := ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : TangentModelData p η t j), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t → DeckTransformProperties S hj → DeckTransformationsFinite S hj → HasQuotientCoordinates S hj .inv

def ExistsFlatDescentLevel : Prop := ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : TangentModelData p η t j), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t → {a | SameBetaValues S hj 0 a}.Finite → HasQuotientCoordinates S hj .flat

def PolyActOfCountable [Fact p.Prime] : Prop := ForallSmallIsometricPoint k p fun {_ _ _ _ _ _ _ v} _ η => ∀ (n n' j m : ℕ) (T : SettingWithHull p η n n' j m) (F : OrthonormalFlagFrame T.toUltrametricSetting)
  (Δ : FrobeniusFiniteFrameDatum F), T.toUltrametricSetting.OrthonormalOverUnitBall → T.HasCountableFiberComponents → ¬ Δ.IsWound → Desingularization.LogResolution.FFiniteRings.GroundFieldChange.HasPolynomialFamily p v

def DeckTransformPropertiesAtAllLevels : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckTransformProperties Y.S hj

def PolynomialFamilyOfDeckTransformationProperties [Fact p.Prime] : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ v _ _ _ _ _ hj} _ _ Y => DeckTransformProperties Y.S₀ hj →
  DeckTransformProperties Y.S hj → ¬ DeckTransformationsFinite Y.S₀ hj → Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Nonempty (OrthonormalFlagFrame Y.T.toUltrametricSetting) →
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.HasPolynomialFamily p v

def FiberIsPolydisc : Prop := ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ v} G η => ∀ (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (_ : j ≤ n)
  (S : TangentModelData p η t j), ValuedPBasisFrame k p v G t s e' → s ≤ j → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
  ∃ (e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (Ψ₀ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (Ψ : (⊤ : IntermediateField k K) →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P),
    (∀ h I, coeff I (Ψ₀ h) = coeff (Finsupp.mapDomain e I) (restrictToFiber (j := j) (S.Φ h))) ∧
    IsUniversalPolydisc η S.M (baseSubfield k t j) Ψ₀ ∧ IsUniversalPolydisc η ⊤ (baseSubfield k t j) Ψ ∧ IsStrictContraction η Ψ₀ ∧ IsStrictContraction η Ψ ∧ (S.HasNormDetectingFibers → HasIndependentIntegralSpan Ψ₀ ∧ HasIndependentIntegralSpan Ψ)

def PolyActOrNextState [Fact p.Prime] : Prop := ForallSmallIsometricPoint k p fun {K _ _ _ _ _ _ v} G η => ∀ (n : ℕ) (t : Fin n → K) (s e' j : ℕ)
  (hj : j + 1 ≤ n), ValuedPBasisFrame k p v G t s e' → s ≤ j → ∀ (Y : DescentLevel p η t (j + 1) hj .flat) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting)
    (Δ : FrobeniusFiniteFrameDatum F), Y.sF = s → Y.eF = e' → Y.T.an.kap = G.kap → Y.T.toUltrametricSetting.OrthonormalOverUnitBall → FrobeniusFiniteFrameDatum.IsWound Δ →
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.HasPolynomialFamily p v ∨ ExistsTangentModelState k p v t j s e'

def NotWoundAtEnd : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ n _ j hj} s _ Y => j = s → j < n →
  DeckTransformProperties Y.S₀ hj → ∀ (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → ¬ Δ.IsWound

end Desingularization.LogResolution.DeckTransformations
