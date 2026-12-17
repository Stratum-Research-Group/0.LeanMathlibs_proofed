import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.OrthonormalFrames.FieldTower
import Desingularization.SemistableReduction.TaylorPolydiscs.HomogeneousPolydiscDefs
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

structure IsSeparableRelationGenerators (T : TangentSetting p η n n' j) {r : ℕ} (b : Fin r → T.K') : Prop where
  sep : ∀ s, ∃ f : Polynomial K, f.Monic ∧ (∀ i, f.coeff i ∈ T.B₀) ∧ f.Separable ∧
    f.eval₂ (η : K →+* P) (b s) = 0
  rel : ∀ (r' : ℕ) (g : Fin r' → K) (c : Fin r' → P), (∀ s, c s ∈ T.K') → ∑ s, c s * η (g s) = 0 →
    ∃ (e : ℕ) (a : Fin e → P) (d : Fin e → Fin r' → P), (∀ l, a l ∈ T.K') ∧
      (∀ l s, d l s ∈ Subfield.closure (η '' T.B₀ ∪ Set.range fun s => (b s : P))) ∧
      (∀ l, ∑ s, d l s * η (g s) = 0) ∧ ∀ s, c s = ∑ l, a l * d l s

def extendByZero {R : Type u} [Zero R] (n : ℕ) {j : ℕ} (a : Fin j → R) : Fin n → R :=
  fun m => if h : (m : ℕ) < j then a ⟨m, h⟩ else 0
end

variable (k : Type u) [Field k] (p : ℕ)

def ExistsSeparableRelationGenerators : Prop := ForallHullData k p fun T => ∃ (r : ℕ) (b : Fin r → T.K'), IsSeparableRelationGenerators T.toTangentSetting b

def LevelTaylorMapProperties (κ : DiscQuotientKind) : Prop := ForallLevel k p κ fun {_ P _ _ _ _ _ η n t j hj} _ _ Y =>
  (∀ (f f' : Y.O) I, (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = hasseDeriv I (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) →
    coeff I (Y.tayj ⟨Y.ξ f, Y.O_le f⟩) = Y.ξ f') ∧
  (∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h) ∧
  (∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x)) ∧
  (∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = C (x : P)) ∧
  (∀ (x : Y.T.K') I, coeff I (Y.tay' x) ∈ Y.T.K') ∧
  ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m

def LevelIsHomogeneousPolydisc (κ : DiscQuotientKind) : Prop := ForallLevel k p κ fun {_ P _ _ _ _ _ _ _ _ j _} _ _ Y =>
  ∀ G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P, ∃ β : Fin j → G.O, (∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β

def FiberCombinationSupNormEqAtConjugatePoint : Prop := ForallValuedFieldPoint k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : PowerSeriesModel p η t j), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsSeparatingTranscendenceBasis k t → ∀ (a : Fin n → P) (g : P ≃ₐ[k] P), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a →
    (∀ x, ‖g x‖ = ‖x‖) → (∀ h : S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) →
    ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
      fiberCombinationSupNorm S hj (fun m => a (Fin.castLE hj m)) (fun s => g (c s)) h = fiberCombinationSupNorm S hj 0 c h

def FiberCombinationSupNormEqLevelHullNorm (κ : DiscQuotientKind) : Prop := ForallLevel k p κ fun {_ P _ _ _ _ _ η _ t j hj} _ _ Y =>
  ∀ (E : BigIsometricExtension k P) (S' : PowerSeriesModel p (E.i.comp η) t j), IsBaseChange Y.S E S' →
    (∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → Y.S.M) (h' : Fin r → S'.M), (∀ s, (h' s).1 = (h s).1) →
      fiberCombinationSupNorm S' hj 0 c h' = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • map (E.i : P →+* E.Q) (Y.Hj.ex (h s)))) ∧
    (∀ (r : ℕ) (c : Fin r → P) (h' : Fin r → S'.M), (∀ s, c s ∈ Y.Kj) →
      fiberCombinationSupNorm S' hj 0 (fun s => E.i (c s)) h' = ‖∑ s, c s * η (h' s)‖) ∧
    ∀ γ : E.Q ≃ₐ[k] E.Q, IsIsometryFixing (E.i '' Y.Kj) γ → ∀ (r : ℕ) (c : Fin r → E.Q) (h' : Fin r → S'.M),
      fiberCombinationSupNorm S' hj 0 (fun s => γ (c s)) h' = fiberCombinationSupNorm S' hj 0 c h'

def FiberCombinationSupNormEqHullSupNorm (κ : DiscQuotientKind) : Prop := ForallLevel k p κ fun {_ P _ _ _ _ _ η _ t j hj} _ _ Y =>
  ∀ (E : BigIsometricExtension k P) (S' : PowerSeriesModel p (E.i.comp η) t j), IsBaseChange Y.S E S' →
    ∀ (r : ℕ) (c : Fin r → E.Q) (h' : Fin r → S'.M),
      fiberCombinationSupNorm S' hj 0 c h' = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • map (E.i : P →+* E.Q) (Y.T.H.ex ⟨(h' s).1, trivial⟩))

def IsometryActsAsTaylorPoint (κ : DiscQuotientKind) : Prop := ForallLevel k p κ fun {_ P _ _ _ _ _ _ n _ j _} _ _ Y =>
  ∀ (E : BigIsometricExtension k P) (σ : E.Q ≃ₐ[k] E.Q), IsIsometryFixing (E.i '' Y.T.K') σ →
    ∃ (a : Fin j → E.Q) (g : E.Q ≃ₐ[k] E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (Y.w m)) = 0) ∧
      (∀ x : Y.KKj, g (E.i x) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero n a) (map (E.i : P →+* E.Q) (Y.tayj x))) ∧
      ∀ x ∈ Y.Kj, g (E.i x) = σ (E.i x)

def FiberCombinationSupNormInvariantUnderCoeffIsometry : Prop := ForallLevel k p .inv fun {_ P _ _ _ _ _ η _ t j hj} _ _ Y =>
  ∀ (E : BigIsometricExtension k P) (S' : PowerSeriesModel p (E.i.comp η) t j), IsBaseChange Y.S E S' →
    ∀ σ : E.Q ≃ₐ[k] E.Q, IsIsometryFixing (E.i '' Y.T.K') σ → ∀ (r : ℕ) (c : Fin r → E.Q) (h' : Fin r → S'.M),
      fiberCombinationSupNorm S' hj 0 (fun s => σ (c s)) h' = fiberCombinationSupNorm S' hj 0 c h'

def TaylorPointEqOrigin : Prop := ForallLevel k p .inv fun {_ P _ _ _ _ _ η _ _ j _} _ _ Y =>
  ∀ (F : OrthonormalFlagFrame Y.T.toTangentSetting) (r : ℕ) (b : Fin r → Y.T.K'), IsSeparableRelationGenerators Y.T.toTangentSetting b →
  ∀ (E : BigIsometricExtension k P) (e : Fin j → E.Q) (φ : Y.T.K' →+* E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e →
    (∀ x, φ x = Desingularization.NonarchimedeanAnalysis.evalTsum e (map (E.i : P →+* E.Q) (Y.tay' x))) →
    (∀ x : Y.T.K', (x : P) ∈ η '' Y.T.B₀ → φ x = E.i x) → (∀ s, φ (b s) = E.i (b s)) →
    UnipotentFrames.MatrixDistLe (F.A.map E.i) (Matrix.of fun a l => φ ⟨F.A a l, F.A_mem a l⟩) 1 → e = 0

def ExistsBoundedExtensionOfUnitBallPoint : Prop := ForallHullData k p fun {K P _ _ _ _ _ η _ _ _ _} T => ∀ (F : OrthonormalFlagFrame T.toTangentSetting) (A : Subring P),
  (A : Set P) = T.toTangentSetting.adjoinClosure → ∀ (E : BigIsometricExtension k P) (Q : K →ₐ[k] E.Q),
    (∀ (r : ℕ) (g : Fin r → K) (G : MvPolynomial (Fin r) P), (∀ I, G.coeff I ∈ T.K') →
      MvPolynomial.eval (fun l => η (g l)) G = 0 →
      MvPolynomial.eval₂ (E.i : P →+* E.Q) (fun l => Q (g l)) G = 0) →
    (∀ a, ‖∑ l, E.i (F.A a l) * Q (F.h l)‖ ≤ 1) →
    ∃ χ : A →+* E.Q, (∀ y, ‖χ y‖ ≤ ‖(y : P)‖) ∧ (∀ y : A, (y : P) ∈ T.K' → χ y = E.i y) ∧
      ∀ (y : A) (h : K), (y : P) = η h → χ y = Q h

structure TateFinitenessData {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : HullSetting p η n n' j m)
    (E : BigIsometricExtension k P) where
  w : Fin m → T.KK
  w_mem : ∀ l, (w l : P) ∈ T.toTangentSetting.adjoinClosure
  gauss : IsGaussVariables T.K' fun l => (w l : P)
  s : ℕ
  b : Fin s → P
  b_mem : ∀ i, b i ∈ T.toTangentSetting.adjoinClosure ∧ ‖b i‖ ≤ 1
  span : ∀ y ∈ T.toTangentSetting.adjoinClosure, ∃ c : Fin s → P, (∀ i, MemTateAlgebra T.K' (fun l => (w l : P)) ‖y‖ (c i)) ∧
    y = ∑ i, c i * b i
  gaussE : ∀ (G : MvPolynomial (Fin m) E.Q) I, ‖G.coeff I‖ ≤
    Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (fun l => map (E.i : P →+* E.Q) (T.restriction (w l))) G)
  s' : ℕ
  b' : Fin s' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q
  b'_mem : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (b' i) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (b' i) ≤ 1
  spanE : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q, Desingularization.NonarchimedeanAnalysis.IsRestricted f → ∃ c : Fin s' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q,
    (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (c i) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f) ∧
    f = ∑ i, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map (E.i : P →+* E.Q) (T.restriction (w l))) (c i) * b' i

def HasFiniteTatePresentation : Prop := ForallHullData k p fun {_ P _ _ _ _ _ _ _ _ _ _} T => ∀ E : BigIsometricExtension k P, Nonempty (TateFinitenessData T E)

def RootOfMinpolyConjugate : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] [CharP H p]
    (P K' Kc Pc : Subfield H) (m : ℕ) (w : Fin m → H) (y : H), UniversalPolydiscs.IsMaximalValuedField P → K' ≤ P →
    Desingularization.AbsorbingWords.SphericallyComplete K' → Cardinal.mk K' < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) →
    Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) → IsGaussVariables P w →
    (Kc : Set H) = closure (adjoinSubfield K' w : Set H) → IsAlgebraic Kc y →
    (Pc : Set H) = closure (adjoinSubfield P w : Set H) →
    ∀ (mc fc : ℕ → MvPowerSeries (Fin m) P),
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (mc i) ∧ Desingularization.NonarchimedeanAnalysis.evalTsum w (map P.subtype (mc i)) = ((minpoly Kc y).coeff i : Kc)) →
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (fc i) ∧ (∀ I, ‖coeff I (fc i)‖ ≤ 1) ∧
        Desingularization.NonarchimedeanAnalysis.evalTsum w (map P.subtype (fc i)) = ((minpoly Pc y).coeff i : Pc)) →
      ∀ (ω : Fin m → P) (ρ : P), (∀ l, ‖ω l‖ ≤ 1) →
        ∑ i ∈ Finset.range ((minpoly Kc y).natDegree + 1), Desingularization.NonarchimedeanAnalysis.evalTsum ω (mc i) * ρ ^ i = 0 →
        ∃ σ : P ≃+* P, (∀ x, ‖σ x‖ = ‖x‖) ∧ (∀ x : P, (x : H) ∈ K' → σ x = x) ∧
          ∑ i ∈ Finset.range ((minpoly Pc y).natDegree + 1),
            Desingularization.NonarchimedeanAnalysis.evalTsum ω (map (σ : P →+* P) (fc i)) * ρ ^ i = 0

def BoundedPointIsConjugateHullPoint : Prop := ForallHullData k p fun {_ P _ _ _ _ _ _ _ _ _ m} T => ∀ (A : Subring P),
  (A : Set P) = T.toTangentSetting.adjoinClosure → ∀ (E : BigIsometricExtension k P) (χ : A →+* E.Q), (∀ y, ‖χ y‖ ≤ ‖(y : P)‖) →
    (∀ y : A, (y : P) ∈ T.K' → χ y = E.i y) →
    ∃ σ : E.Q ≃ₐ[k] E.Q, IsIsometryFixing (E.i '' T.K') σ ∧ ∃ z : Fin m → E.Q, (∀ l, ‖z l‖ ≤ 1) ∧
      ∀ (y : A) (x : T.KK), (x : P) = y → χ y = σ (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (T.restriction x)))

end Desingularization.SemistableReduction.AffinoidFrames
