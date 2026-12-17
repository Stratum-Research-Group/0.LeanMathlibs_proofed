import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupExhaustionsAndFlows
import Desingularization.SemistableReduction.OrthonormalFrames.DeckTransformations
import Desingularization.CompleteValuedFields.SeparableZerosDefs
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}

def HasFrobeniusApprox (T : TangentSetting p η n n' j) : Prop :=
  ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ T.K', ‖η g ^ p ^ e - c‖ < ‖η g‖ ^ p ^ e

structure FrameSetting.DerivedFrom (U : FrameSetting k p η j) (T : TangentSetting p η n n' j) (F : OrthonormalFlagFrame T) where
  P₀ : U.P₀ = T.P₀
  K' : U.K' = T.K'
  N : U.N = T.KK
  AA : (U.AA : Set P) = T.adjoinClosure
  M : U.M = F.M
  u : ∀ i, (U.u i : P) = T.u i
  h : ∀ a, U.h a = F.h (Fin.cast M a)
  A : ∀ a l, U.A a l = F.A (Fin.cast M a) (Fin.cast M l)
  e : U.OO →+* MvPowerSeries (Fin n ⊕ Fin n') P
  e_iso : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (e f) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (e f) = ‖f‖
  e_A : ∀ (y : U.AA) (hy : (y : P) ∈ T.KK), e (U.jA y) = T.taylor ⟨y, hy⟩
  e_O : ∀ c : U.O, e (U.jO c) = subst T.st (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  act : ∀ (g : P ≃ₐ[k] P) (τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') P) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P),
    IsIsometryFixing (η.fieldRange : Set P) g → (∀ m, CoeffsNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) →
    ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ →
    (∀ i, constantCoeff (σ i) = 0) →
    (∀ h, subst τ (map (g : P →+* P) (T.taylor ⟨η h, T.L_le h⟩)) = T.taylor ⟨η h, T.L_le h⟩) →
    (∀ i, subst τ (map (g : P →+* P) (T.st i)) = subst T.st (σ i)) →
    ∃ H, U.IsInducedAction g H σ ∧ ∀ f, e (H f) = subst τ (map (g : P →+* P) (e f))

def HasTensorNormIterateFrobenius (T : TangentSetting p η n n' j) : Prop :=
  ∀ D, HasTensorNorm (iterateFrobeniusImage p D η.fieldRange.toSubfield) η.fieldRange.toSubfield (iterateFrobeniusImage p D T.KK)
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ForallTangentSetting (Y : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}, TangentSetting p η n n' j → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] [CharP P p]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (n n' j : ℕ) (T : TangentSetting p η n n' j), Desingularization.IsRankOneFunctionFieldValuation k v → HasBoundedDerivations k v →
    (∀ g, ‖η g‖ = v g) → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → Y T

def ExistsFrameSettingOfTangentSetting : Prop := ForallTangentSetting k p fun {_ _ _ _ _ _ _ _ η _ _ j} T => ∀ F : OrthonormalFlagFrame T, T.OrthonormalPreserved → HasFrobeniusApprox T → HasTensorNormIterateFrobenius T →
  ∃ U : FrameSetting k p η j, Nonempty (U.DerivedFrom T F) ∧ U.ActsSatisfying fun _ _ => True

def ResiduePointsCountableOfHull : Prop := ForallTangentSetting k p fun {_ _ _ _ _ _ _ _ η n n' j} _ => ∀ (m : ℕ) (T' : HullSetting p η n n' j m)
  (F : OrthonormalFlagFrame T'.toTangentSetting) (U : FrameSetting k p η j), Nonempty (U.DerivedFrom T'.toTangentSetting F) → UnitBallCovered T' F → T'.HasCountableHullParametrization → U.ResiduePointsCountable

section
variable {k p} {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P] {n j : ℕ}
  {ι : K →ₐ[k] P} {t : Fin n → K}

def IsFiberTransitiveUnderIsometries (S : PowerSeriesModel p ι t j) (hj : j ≤ n) : Prop :=
  ∀ (g : P ≃ₐ[k] P) (a : Fin n → P), (∀ x, ‖g x‖ = ‖x‖) → (∀ m, ‖a m‖ < 1) →
    (∀ h : S.M, g (ι h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) →
    ∃ τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ (∀ m, constantCoeff (τ m) = a (Fin.castLE hj m)) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (baseMap S hj m) = map (g : P →+* P) (baseMap S hj m)) ∧
      ∀ a₀, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
        fiberCombinationSupNorm S hj (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a₀ i)) (τ m)) (fun s => g (c s)) h = fiberCombinationSupNorm S hj a₀ c h

def HasAnalyticFrames (S : PowerSeriesModel p ι t j) (hj : j ≤ n) : Prop :=
  ∀ (r : ℕ) (h : Fin r → S.M), ∃ (r' : ℕ) (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), (∀ a l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a l) ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (B l a)) ∧
    (∀ l, S.Φ (h l) = ∑ a, extendVars hj (B l a) * ∑ l', extendVars hj (A a l') * S.Φ (h l')) ∧
    ∀ a₀, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∀ (c : Fin r' → P) (ρ : ℝ), 0 ≤ ρ →
      (fiberCombinationSupNorm S hj a₀ (fun l => ∑ a, c a * Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (A a l)) h ≤ ρ ↔ ∀ a, ‖c a‖ ≤ ρ)
end

def FiberNormHomogeneity : Prop := ForallValuedFieldPoint k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : PowerSeriesModel p η t j), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsSeparatingTranscendenceBasis k t → IsFiberTransitiveUnderIsometries S hj ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)) ∧
    (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m)) ∧
    ∀ a : Fin n → P, (∀ m, ‖a m‖ < 1) → ∃ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ ∀ h : S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)

def HasAnalyticFramesAfterBaseChange : Prop := ForallLevel k p .top fun {_ _ _ _ _ _ _ η _ t j hj} _ _ Y =>
  ∀ (E : BigIsometricExtension k _) (S' : PowerSeriesModel p (E.i.comp η) t j), Desingularization.SemistableReduction.AffinoidFrames.IsBaseChange Y.S E S' → HasAnalyticFrames S' hj

def ExistsDeckTransformationOfSameFiberNorm : Prop := ForallLevel k p .top fun {_ P _ _ _ _ _ _ _ _ j hj} _ _ Y =>
  ∀ a' : Fin j → P, HasSameFiberSupNorms Y.S hj 0 a' → ∃ δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧
    (∀ m, constantCoeff (δ m) = a' m ∧ Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ‖a'‖) ∧
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (baseMap Y.S hj m) = baseMap Y.S hj m) ∧
    ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → HasSameFiberSupNorms Y.S hj a fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m)

end Desingularization.SemistableReduction.AnalyticFrames
