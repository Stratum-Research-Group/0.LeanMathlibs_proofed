import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.GroupActionData
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ChartData
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Conductor
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}

def constantTransition (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j) : Prop :=
  ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ T.K', ‖η g ^ p ^ e - c‖ < ‖η g‖ ^ p ^ e

structure UnitData.EquivData (U : UnitData k p η j) (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j) (F : OrthogonalFrame T) where
  P₀ : U.P₀ = T.P₀
  K' : U.K' = T.K'
  N : U.N = T.KK
  AA : (U.AA : Set P) = T.ambientAlgebra
  M : U.M = F.M
  u : ∀ i, (U.u i : P) = T.u i
  h : ∀ a, U.h a = F.h (Fin.cast M a)
  A : ∀ a l, U.A a l = F.A (Fin.cast M a) (Fin.cast M l)
  e : U.OO →+* MvPowerSeries (Fin n ⊕ Fin n') P
  e_iso : ∀ f, IsBounded (e f) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (e f) = ‖f‖
  e_A : ∀ (y : U.AA) (hy : (y : P) ∈ T.KK), e (U.jA y) = T.taylorExpansion ⟨y, hy⟩
  e_O : ∀ c : U.O, e (U.jO c) = subst T.st (c : series j P)
  act : ∀ (g : P ≃ₐ[k] P) (τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') P) (σ : Fin j → series j P),
    IsIsoOver (η.fieldRange : Set P) g → (∀ m, IntegralityCondition (τ m) ∧ constantCoeff (τ m) = 0) →
    ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 → IsAutomorphism σ →
    (∀ i, constantCoeff (σ i) = 0) →
    (∀ h, subst τ (map (g : P →+* P) (T.taylorExpansion ⟨η h, T.L_le h⟩)) = T.taylorExpansion ⟨η h, T.L_le h⟩) →
    (∀ i, subst τ (map (g : P →+* P) (T.st i)) = subst T.st (σ i)) →
    ∃ H, U.IsAction g H σ ∧ ∀ f, e (H f) = subst τ (map (g : P →+* P) (e f))

def tensorIsoOf (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j) : Prop :=
  ∀ D, TensorIso (power p D η.fieldRange.toSubfield) η.fieldRange.toSubfield (power p D T.KK)
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def IsUniversalOverValuedFields (Y : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}, Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] [CharP P p]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (n n' j : ℕ) (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j), IsValuedFunctionFieldOverGround k v → IsBroad k v →
    (∀ g, ‖η g‖ = v g) → LargeAction k P → Y T

def ofLiftedReductionData : Prop := IsUniversalOverValuedFields k p fun {_ _ _ _ _ _ _ _ η _ _ j} T => ∀ F : OrthogonalFrame T, T.orthogonalComplement → constantTransition T → tensorIsoOf T →
  ∃ U : UnitData k p η j, Nonempty (U.EquivData T F) ∧ U.ActsOn fun _ _ => True

def countSet : Prop := IsUniversalOverValuedFields k p fun {_ _ _ _ _ _ _ _ η n n' j} _ => ∀ (m : ℕ) (T' : LiftedReductionData p η n n' j m)
  (F : OrthogonalFrame T'.toReductionSetting) (U : UnitData k p η j), Nonempty (U.EquivData T'.toReductionSetting F) → ball T' F → T'.count → U.count

section
variable {k p} {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P] {n j : ℕ}
  {ι : K →ₐ[k] P} {t : Fin n → K}

def ballHom (S : ChartPredatum p ι t j) (hj : j ≤ n) : Prop :=
  ∀ (g : P ≃ₐ[k] P) (a : Fin n → P), (∀ x, ‖g x‖ = ‖x‖) → (∀ m, ‖a m‖ < 1) →
    (∀ h : S.M, g (ι h) = evalAt a (S.Φ h)) →
    ∃ τ : Fin j → series j P, IsAutomorphism τ ∧ (∀ m, constantCoeff (τ m) = a (Fin.castLE hj m)) ∧
      (∀ m, comparison τ (beta S hj m) = map (g : P →+* P) (beta S hj m)) ∧
      ∀ a₀, IsInDomain a₀ → ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
        blockBound S hj (fun m => evalAt (fun i => g (a₀ i)) (τ m)) (fun s => g (c s)) h = blockBound S hj a₀ c h

def analyticFrame (S : ChartPredatum p ι t j) (hj : j ≤ n) : Prop :=
  ∀ (r : ℕ) (h : Fin r → S.M), ∃ (r' : ℕ) (A : Matrix (Fin r') (Fin r) (series j P))
    (B : Matrix (Fin r) (Fin r') (series j P)), (∀ a l, IsBounded (A a l) ∧ IsBounded (B l a)) ∧
    (∀ l, S.Φ (h l) = ∑ a, chartLift hj (B l a) * ∑ l', chartLift hj (A a l') * S.Φ (h l')) ∧
    ∀ a₀, IsInDomain a₀ → ∀ (c : Fin r' → P) (ρ : ℝ), 0 ≤ ρ →
      (blockBound S hj a₀ (fun l => ∑ a, c a * evalAt a₀ (A a l)) h ≤ ρ ↔ ∀ a, ‖c a‖ ≤ ρ)
end

def blockHom : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : ChartPredatum p η t j), LargeAction k P → IsSeparatingBasis k t → ballHom S hj ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S hj)) ∧
    (∀ m, IsBounded (beta S hj m)) ∧
    ∀ a : Fin n → P, (∀ m, ‖a m‖ < 1) → ∃ g : P ≃ₐ[k] P, MemValueGroup g ∧ ∀ h : S.M, g (η h) = evalAt a (S.Φ h)

def ExistsAnalyticFrame : Prop := ExistsChartDatumEverywhere k p .top fun {_ _ _ _ _ _ _ η _ t j hj} _ _ Y =>
  ∀ (E : FieldExtensionData k _) (S' : ChartPredatum p (E.i.comp η) t j), Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.IsBaseChange Y.S E S' → analyticFrame S' hj

def ExistsDeckTransformation : Prop := ExistsChartDatumEverywhere k p .top fun {_ P _ _ _ _ _ _ _ _ j hj} _ _ Y =>
  ∀ a' : Fin j → P, IsInSameBlock Y.S hj 0 a' → ∃ δ : Fin j → series j P, IsAutomorphism δ ∧
    (∀ m, constantCoeff (δ m) = a' m ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ m - X m) ≤ ‖a'‖) ∧
    (∀ m, comparison δ (beta Y.S hj m) = beta Y.S hj m) ∧
    ∀ a, IsInDomain a → IsInSameBlock Y.S hj a fun m => evalAt a (δ m)

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
