import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TwistedTowers
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AnalyticFrame
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat}

def HasGoodFibers (W : FlowDatum Y) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] series (n - j) P) : Prop :=
  IsRelativelySeparating (chartBasis k t j) y ∧ IsFibration (chartBasis k t j) y η Ψ ∧ ∃ I, ‖coeff I (displacement Ψ (pointSection t hj) (W.lam : P))‖ = 1

variable {W : FlowDatum Y} (Z : InitialData W)

def InitialData.IsLift {m : ℕ} (Ψ : K → series m Z.E.Q) (l : Fin n ⊕ Fin 1 → series m Z.E.Q) : Prop :=
  (∀ a, IntegralityCondition (l a) ∧ constantCoeff (l a) = 0) ∧
  (∀ (h : K) (x : Z.N), (x : Z.E.Q) = Z.E.i (η h) → subst l (Z.taylorExpansion x) = Ψ h) ∧
  (∀ (g : Y.T.K') (x : Z.N), (x : Z.E.Q) = Z.κ g → subst l (Z.taylorExpansion x) = (C (x : Z.E.Q) : series m Z.E.Q)) ∧
  ∀ a, l (.inr a) = (Z.E.i W.lam)⁻¹ • (Ψ (pointSection t hj) - C (Z.E.i (η (pointSection t hj))))

def InitialData.induced {m : ℕ} (Ψ : K → series m Z.E.Q) : Prop :=
  ∃ z : Fin m → series m Z.E.Q, (∀ l, z l ∈ Submodule.span Z.κ.fieldRange (Set.range Ψ) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (z l)) ∧
    ∀ (G : MvPolynomial (Fin m) Z.E.Q) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval z G)‖

structure InitialData.CompatibleSetting (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)) : Prop where
  B : T.B₀ = chartBasis k t j
  P₀ : T.P₀ = Y.T.P₀.map (Z.E.i : P →+* Z.E.Q)
  K' : T.K' = Z.κ.fieldRange
  KK : T.KK = Z.N
  u : ∀ i, (T.u i : Z.E.Q) = Z.κ (Y.T.u i)
  ε : ∀ a, (T.ε a : Z.E.Q) = Z.ε a
  taylorExpansion : ∀ (x : T.KK) (x' : Z.N), (x : Z.E.Q) = x' → T.taylorExpansion x = Z.taylorExpansion x'

def InitialData.IsPrimitive : Prop := ∀ x ∈ Z.N, ∀ g : Polynomial Z.E.Q,
  (∀ i, g.coeff i ∈ Z.κ.fieldRange ∧ ‖g.coeff i‖ ≤ 1) → ‖x‖ ≤ 1 → ‖g.eval x‖ < 1 →
    ‖(Polynomial.derivative g).eval x‖ = 1 → ∃ c ∈ Z.κ.fieldRange, ‖x - c‖ < 1
end

variable (k : Type u) [Field k] (p : ℕ)

def leafFiber : Prop := SatisfiedByAllFlatCharts k p fun _ Y => ∀ W : FlowDatum Y, ∃ y Ψ, HasGoodFibers W y Ψ
def VisibleChartPredatum : Prop := SatisfiedByAllFlatCharts k p fun {_ _ _ _ _ _ _ η _ t j _} _ Y => ∀ W : FlowDatum Y, W.IsVisible → Nonempty (ChartPredatum p η t j)
def initialDataBaseChange : Prop := SatisfiedByAllFlatCharts k p fun _ Y => ∀ (W : FlowDatum Y) (Z : InitialData W) (E' : FieldExtensionData k Z.E.Q),
  ∃ (Z' : InitialData W) (e : Z'.E.Q ≃ₐ[k] E'.Q), iso e ∧ (∀ x, e (Z'.E.i x) = E'.i (Z.E.i x)) ∧
    ∀ g, e (Z'.κ g) = E'.i (Z.κ g)
def liftSeries : Prop := SatisfiedByAllFlatCharts k p fun {K _ _ _ _ _ _ η _ t j _} _ Y => ∀ (W : FlowDatum Y) (Z : InitialData W) (m : ℕ)
  (Ψ : K →ₐ[k] series m Z.E.Q), IsContraction (chartBasis k t j) (Z.E.i.comp η) Ψ → ∃ l, Z.IsLift Ψ l
def JacobianHypothesis : Prop := SatisfiedByAllFlatCharts k p fun {_ P _ _ _ _ _ _ _ _ _ _} _ Y => ∀ (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F), Δ.IsWound →
  ∀ (W : FlowDatum Y) (Z : InitialData W) y Ψ, HasGoodFibers W y Ψ → Z.induced fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)
def PrimitiveSeries : Prop := SatisfiedByAllFlatCharts k p fun _ Y => ∀ (W : FlowDatum Y) (Z : InitialData W), Z.IsPrimitive
def ExistsReductionSetting : Prop := SatisfiedByAllFlatCharts k p fun _ Y => ∀ (W : FlowDatum Y) (Z : InitialData W), Z.IsPrimitive → ∃ T, Z.CompatibleSetting T
def seriesAction : Prop := SatisfiedByAllFlatCharts k p fun {_ _ _ _ _ _ _ η n t j hj} _ Y => ∀ (W : FlowDatum Y) (Z : InitialData W)
  (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)), Z.CompatibleSetting T → ∀ g : Z.E.Q ≃ₐ[k] Z.E.Q,
    IsIsoOver (Set.range fun h => Z.E.i (η h)) g →
    ∃ (τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q) (σ : Fin (j + 1) → series (j + 1) Z.E.Q),
      (∀ m, IntegralityCondition (τ m) ∧ constantCoeff (τ m) = 0) ∧
      ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 ∧ IsAutomorphism σ ∧
      (∀ i, constantCoeff (σ i) = 0) ∧
      (∀ h, subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.taylorExpansion ⟨_, T.L_le h⟩)) = T.taylorExpansion ⟨_, T.L_le h⟩) ∧
      (∀ i, subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.st i)) = subst T.st (σ i)) ∧
      ∀ (x : T.KK) (c : Y.T.K'), (c : _) = η (pointSection t hj) → (x : Z.E.Q) = Z.κ c →
        subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.taylorExpansion x)) - C (g x) = T.taylorExpansion x - C (x : Z.E.Q)
def NonnegativeSeries [Fact p.Prime] : Prop := SatisfiedByAllFlatCharts k p fun {_ _ _ _ _ _ _ η n _ j _} _ Y => ∀ (W : FlowDatum Y) (Z : InitialData W)
  (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)), Z.CompatibleSetting T → ∀ (N : ℕ) (CC : Subring Z.E.Q), (CC : Set Z.E.Q) ⊆ T.ambientAlgebra →
    (∀ g, Z.E.i (η g) ∈ CC) → (∀ y ∈ T.ambientAlgebra, y ^ p ^ N ∈ CC) →
    AnalyticFrame.IsNonneg (Z.E.i.comp η) {z | ∃ c ∈ T.K', z = c ^ p ^ N} CC
def ExistsExponent [Fact p.Prime] : Prop := SatisfiedByAllFlatCharts k p fun {_ _ _ _ _ _ _ η n _ j _} _ Y => ∀ (W : FlowDatum Y), ¬ W.IsVisible →
  ∀ (Z : InitialData W) [CharP Z.E.Q p] (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)), Z.CompatibleSetting T → ∀ (F : OrthogonalFrame T)
    (U : AnalyticFrame.UnitData k p (Z.E.i.comp η) (j + 1)), Nonempty (U.EquivData T F) → Nonempty (AnalyticFrame.EquivariantData U)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
