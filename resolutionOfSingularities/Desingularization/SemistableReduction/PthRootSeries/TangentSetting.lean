import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.ArtinSchreierTowerDefinitions
import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFrames
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat}

def IsFiberSystemWithUnitDisplacement (W : LineFlow Y) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) : Prop :=
  IsSeparatingTranscendenceBasisOver (adjoinInitial k t j) y ∧ IsUniversalPolydiscFiber (adjoinInitial k t j) y η Ψ ∧ ∃ I, ‖coeff I (normalizedDisplacement Ψ (lastInitialCoord t hj) (W.lam : P))‖ = 1

variable {W : LineFlow Y} (Z : FlowStartData W)

def FlowStartData.IsLiftToDisc {m : ℕ} (Ψ : K → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) : Prop :=
  (∀ a, CoeffsNormLeOne (l a) ∧ constantCoeff (l a) = 0) ∧
  (∀ (h : K) (x : Z.N), (x : Z.E.Q) = Z.E.i (η h) → subst l (Z.taylor x) = Ψ h) ∧
  (∀ (g : Y.T.K') (x : Z.N), (x : Z.E.Q) = Z.κ g → subst l (Z.taylor x) = (C (x : Z.E.Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q)) ∧
  ∀ a, l (.inr a) = (Z.E.i W.lam)⁻¹ • (Ψ (lastInitialCoord t hj) - C (Z.E.i (η (lastInitialCoord t hj))))

def FlowStartData.HasIndependentReductions {m : ℕ} (Ψ : K → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) : Prop :=
  ∃ z : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q, (∀ l, z l ∈ Submodule.span Z.κ.fieldRange (Set.range Ψ) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (z l)) ∧
    ∀ (G : MvPolynomial (Fin m) Z.E.Q) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval z G)‖

structure FlowStartData.IsTangentSettingAt (T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)) : Prop where
  B : T.B₀ = adjoinInitial k t j
  P₀ : T.P₀ = Y.T.P₀.map (Z.E.i : P →+* Z.E.Q)
  K' : T.K' = Z.κ.fieldRange
  KK : T.KK = Z.N
  u : ∀ i, (T.u i : Z.E.Q) = Z.κ (Y.T.u i)
  ε : ∀ a, (T.ε a : Z.E.Q) = Z.ε a
  taylor_eq : ∀ (x : T.KK) (x' : Z.N), (x : Z.E.Q) = x' → T.taylor x = Z.taylor x'

def FlowStartData.CoeffFieldSeparablyClosed : Prop := ∀ x ∈ Z.N, ∀ g : Polynomial Z.E.Q,
  (∀ i, g.coeff i ∈ Z.κ.fieldRange ∧ ‖g.coeff i‖ ≤ 1) → ‖x‖ ≤ 1 → ‖g.eval x‖ < 1 →
    ‖(Polynomial.derivative g).eval x‖ = 1 → ∃ c ∈ Z.κ.fieldRange, ‖x - c‖ < 1
end

variable (k : Type u) [Field k] (p : ℕ)

def ExistsFiberSystemWithUnitDisplacement : Prop := ForallFlatLevel k p fun _ Y => ∀ W : LineFlow Y, ∃ y Ψ, IsFiberSystemWithUnitDisplacement W y Ψ
def PowerSeriesModelOfVisible : Prop := ForallFlatLevel k p fun {_ _ _ _ _ _ _ η _ t j _} _ Y => ∀ W : LineFlow Y, W.IsVisible → Nonempty (PowerSeriesModel p η t j)
def StartPointBaseChange : Prop := ForallFlatLevel k p fun _ Y => ∀ (W : LineFlow Y) (Z : FlowStartData W) (E' : BigIsometricExtension k Z.E.Q),
  ∃ (Z' : FlowStartData W) (e : Z'.E.Q ≃ₐ[k] E'.Q), IsIsometric e ∧ (∀ x, e (Z'.E.i x) = E'.i (Z.E.i x)) ∧
    ∀ g, e (Z'.κ g) = E'.i (Z.κ g)
def ExistsLiftToDiscOfContractive : Prop := ForallFlatLevel k p fun {K _ _ _ _ _ _ η _ t j _} _ Y => ∀ (W : LineFlow Y) (Z : FlowStartData W) (m : ℕ)
  (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q), IsContractivePolydiscMap (adjoinInitial k t j) (Z.E.i.comp η) Ψ → ∃ l, Z.IsLiftToDisc Ψ l
def HasIndependentReductionsOfWound : Prop := ForallFlatLevel k p fun {_ P _ _ _ _ _ _ _ _ _ _} _ Y => ∀ (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F), Δ.IsWound →
  ∀ (W : LineFlow Y) (Z : FlowStartData W) y Ψ, IsFiberSystemWithUnitDisplacement W y Ψ → Z.HasIndependentReductions fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)
def StartPointSeparablyClosed : Prop := ForallFlatLevel k p fun _ Y => ∀ (W : LineFlow Y) (Z : FlowStartData W), Z.CoeffFieldSeparablyClosed
def TangentSettingAtStartExists : Prop := ForallFlatLevel k p fun _ Y => ∀ (W : LineFlow Y) (Z : FlowStartData W), Z.CoeffFieldSeparablyClosed → ∃ T, Z.IsTangentSettingAt T
def InertiaActionFixesTaylor : Prop := ForallFlatLevel k p fun {_ _ _ _ _ _ _ η n t j hj} _ Y => ∀ (W : LineFlow Y) (Z : FlowStartData W)
  (T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)), Z.IsTangentSettingAt T → ∀ g : Z.E.Q ≃ₐ[k] Z.E.Q,
    IsIsometryFixing (Set.range fun h => Z.E.i (η h)) g →
    ∃ (τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q) (σ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q),
      (∀ m, CoeffsNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
      ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ ∧
      (∀ i, constantCoeff (σ i) = 0) ∧
      (∀ h, subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.taylor ⟨_, T.L_le h⟩)) = T.taylor ⟨_, T.L_le h⟩) ∧
      (∀ i, subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.st i)) = subst T.st (σ i)) ∧
      ∀ (x : T.KK) (c : Y.T.K'), (c : _) = η (lastInitialCoord t hj) → (x : Z.E.Q) = Z.κ c →
        subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.taylor x)) - C (g x) = T.taylor x - C (x : Z.E.Q)
def ArcCriterion [Fact p.Prime] : Prop := ForallFlatLevel k p fun {_ _ _ _ _ _ _ η n _ j _} _ Y => ∀ (W : LineFlow Y) (Z : FlowStartData W)
  (T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)), Z.IsTangentSettingAt T → ∀ (N : ℕ) (CC : Subring Z.E.Q), (CC : Set Z.E.Q) ⊆ T.adjoinClosure →
    (∀ g, Z.E.i (η g) ∈ CC) → (∀ y ∈ T.adjoinClosure, y ^ p ^ N ∈ CC) →
    AnalyticFrames.NullArcsHaveConstantResidue (Z.E.i.comp η) {z | ∃ c ∈ T.K', z = c ^ p ^ N} CC
def FormalGaFlowExists [Fact p.Prime] : Prop := ForallFlatLevel k p fun {_ _ _ _ _ _ _ η n _ j _} _ Y => ∀ (W : LineFlow Y), ¬ W.IsVisible →
  ∀ (Z : FlowStartData W) [CharP Z.E.Q p] (T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)), Z.IsTangentSettingAt T → ∀ (F : OrthonormalFlagFrame T)
    (U : AnalyticFrames.FrameSetting k p (Z.E.i.comp η) (j + 1)), Nonempty (U.DerivedFrom T F) → Nonempty (AnalyticFrames.FormalGaFlow U)

end Desingularization.SemistableReduction.ArtinSchreierDiscs
