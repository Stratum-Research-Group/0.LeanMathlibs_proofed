import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.ArtinSchreierTowerOrbits
import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat}

def IsGoodFiberSystem (W : LineFlow Y) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) : Prop :=
  IsRelativePBasis (baseSubfield k t j) y ∧ IsFiberSystem (baseSubfield k t j) y η Ψ ∧ ∃ I, ‖coeff I (normalizedDisplacement Ψ (lastCoord t hj) (W.lam : P))‖ = 1

variable {W : LineFlow Y} (Z : FlowStartData W)

def FlowStartData.IsLiftToFiber {m : ℕ} (Ψ : K → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) : Prop :=
  (∀ a, CoeffNormLeOne (l a) ∧ constantCoeff (l a) = 0) ∧
  (∀ (h : K) (x : Z.N), (x : Z.E.Q) = Z.E.i (η h) → subst l (Z.taylor x) = Ψ h) ∧
  (∀ (g : Y.T.K') (x : Z.N), (x : Z.E.Q) = Z.κ g → subst l (Z.taylor x) = (C (x : Z.E.Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q)) ∧
  ∀ a, l (.inr a) = (Z.E.i W.lam)⁻¹ • (Ψ (lastCoord t hj) - C (Z.E.i (η (lastCoord t hj))))

def FlowStartData.HasIndependentReductions {m : ℕ} (Ψ : K → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) : Prop :=
  ∃ z : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q, (∀ l, z l ∈ Submodule.span Z.κ.fieldRange (Set.range Ψ) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (z l)) ∧
    ∀ (G : MvPolynomial (Fin m) Z.E.Q) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval z G)‖

structure FlowStartData.IsCompatibleSetting (T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)) : Prop where
  B : T.B₀ = baseSubfield k t j
  P₀ : T.P₀ = Y.T.P₀.map (Z.E.i : P →+* Z.E.Q)
  K' : T.K' = Z.κ.fieldRange
  KK : T.KK = Z.N
  u : ∀ i, (T.u i : Z.E.Q) = Z.κ (Y.T.u i)
  ε : ∀ a, (T.ε a : Z.E.Q) = Z.ε a
  taylor_eq : ∀ (x : T.KK) (x' : Z.N), (x : Z.E.Q) = x' → T.taylor x = Z.taylor x'
  l_eq : T.l = j
  tb_eq : ∀ (i : ℕ) (h₁ : i < T.l) (h₂ : i < n), T.tb ⟨i, h₁⟩ = t ⟨i, h₂⟩
  kst_eq : T.an.kst = Y.T.an.kst
  al_eq : ∀ (c : K) (hc : c ∈ T.an.kst) (hc' : c ∈ Y.T.an.kst),
    ((T.an.al ⟨c, hc⟩ : T.K') : Z.E.Q) = Z.κ (Y.T.an.al ⟨c, hc'⟩)

def FlowStartData.IsSeparablyClosedResidue : Prop := ∀ x ∈ Z.N, ∀ g : Polynomial Z.E.Q,
  (∀ i, g.coeff i ∈ Z.κ.fieldRange ∧ ‖g.coeff i‖ ≤ 1) → ‖x‖ ≤ 1 → ‖g.eval x‖ < 1 →
    ‖(Polynomial.derivative g).eval x‖ = 1 → ∃ c ∈ Z.κ.fieldRange, ‖x - c‖ < 1
end

variable (k : Type u) [Field k] (p : ℕ)

def ExistsGoodFiberSystem : Prop := ForallFlatLevel k p fun _ Y => ∀ W : LineFlow Y, ∃ y Ψ, IsGoodFiberSystem W y Ψ

def NonemptyTangentModelDataOfVisible : Prop := ForallFlatLevel k p fun {_ _ _ _ _ _ _ η _ t j _} _ Y => ∀ W : LineFlow Y, W.IsVisible → Nonempty (TangentModelData p η t j)

def ExistsTaylorChartBaseChange : Prop := ForallFlatLevel k p fun _ Y => ∀ (W : LineFlow Y) (Z : FlowStartData W) (E' : BigIsometricExtension k Z.E.Q),
  ∃ (Z' : FlowStartData W) (e : Z'.E.Q ≃ₐ[k] E'.Q), IsIsometric e ∧ (∀ x, e (Z'.E.i x) = E'.i (Z.E.i x)) ∧
    ∀ g, e (Z'.κ g) = E'.i (Z.κ g)

def ExistsLiftOfCentred : Prop := ForallFlatLevel k p fun {K _ _ _ _ _ _ η _ t j _} _ Y => ∀ (W : LineFlow Y) (Z : FlowStartData W) (m : ℕ)
  (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q), IsContractingPolydisc (baseSubfield k t j) (Z.E.i.comp η) Ψ → ∃ l, Z.IsLiftToFiber Ψ l

def IndependentReductionsOfGoodFiber : Prop := ForallFlatLevel k p fun {_ P _ _ _ _ _ _ _ _ _ _} _ Y => ∀ (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F), Δ.IsWound →
  ∀ (W : LineFlow Y) (Z : FlowStartData W) y Ψ, IsGoodFiberSystem W y Ψ → Z.HasIndependentReductions fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)

def CoeffFieldSeparablyClosedInResidue : Prop := ForallFlatLevel k p fun _ Y => ∀ (W : LineFlow Y) (Z : FlowStartData W), Z.IsSeparablyClosedResidue

def ExistsCompatibleSetting : Prop := ForallFlatLevel k p fun _ Y => ∀ (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F), Δ.IsWound →
  ∀ (W : LineFlow Y) (Z : FlowStartData W), Z.IsSeparablyClosedResidue → ∃ T, Z.IsCompatibleSetting T

def ExistsActionFixingTaylorBase : Prop := ForallFlatLevel k p fun {_ _ _ _ _ _ _ η n t j hj} _ Y => ∀ (W : LineFlow Y) (Z : FlowStartData W)
  (T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)), Z.IsCompatibleSetting T → ∀ g : Z.E.Q ≃ₐ[k] Z.E.Q,
    IsIsometryFixing (Set.range fun h => Z.E.i (η h)) g →
    ∃ (τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q) (σ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q),
      (∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
      ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ ∧
      (∀ i, constantCoeff (σ i) = 0) ∧
      (∀ h, subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.taylor ⟨_, T.L_le h⟩)) = T.taylor ⟨_, T.L_le h⟩) ∧
      (∀ i, subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.st i)) = subst T.st (σ i)) ∧
      ∀ (x : T.KK) (c : Y.T.K'), (c : _) = η (lastCoord t hj) → (x : Z.E.Q) = Z.κ c →
        subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.taylor x)) - C (g x) = T.taylor x - C (x : Z.E.Q)

def ArcCriterion [Fact p.Prime] : Prop := ForallFlatLevel k p fun {_ _ _ _ _ _ _ η n _ j _} _ Y => ∀ (W : LineFlow Y) (Z : FlowStartData W)
  (T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)), Z.IsCompatibleSetting T → ∀ (N : ℕ) (CC : Subring Z.E.Q), (CC : Set Z.E.Q) ⊆ T.adjoinRangeClosure →
    (∀ g, Z.E.i (η g) ∈ CC) → (∀ y ∈ T.adjoinRangeClosure, y ^ p ^ N ∈ CC) →
    AnalyticFrames.HasConstantResidueOnNullArcs (Z.E.i.comp η) {z | ∃ c ∈ T.K', z = c ^ p ^ N} CC

def ExistsNormalFormSeriesOfNotVisible [Fact p.Prime] : Prop := ForallFlatLevel k p fun {_ _ _ _ _ _ _ η n _ j _} _ Y => ∀ (W : LineFlow Y), ¬ W.IsVisible →
  ∀ (Z : FlowStartData W) [CharP Z.E.Q p] (T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)), Z.IsCompatibleSetting T → ∀ (F : OrthonormalFlagFrame T)
    (U : AnalyticFrames.FramedSeriesSetting k p (Z.E.i.comp η) (j + 1)), Nonempty (U.BuiltFrom T F) → Nonempty (AnalyticFrames.FormalFlowData U)

end Desingularization.LogResolution.ArtinSchreierFlows
