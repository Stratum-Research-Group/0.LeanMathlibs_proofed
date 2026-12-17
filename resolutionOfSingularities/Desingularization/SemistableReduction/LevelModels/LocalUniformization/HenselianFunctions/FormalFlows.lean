import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LaterChartDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def lawCoeff {Ω : Type u} [Field Ω] (c : Ω) (e e₁ e₂ : ℕ) : Ω :=
  MvPolynomial.coeff (Finsupp.single 0 e₁ + Finsupp.single 1 e₂)
    ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) Ω) ^ e)

noncomputable def seriesCoeff {L : IntermediateField k Ω} (τ : L →ₐ[k] PowerSeries L) (e : ℕ) (f : L) : Ω := ((PowerSeries.coeff e (τ f) : L) : Ω)

structure FormalFlow (L : IntermediateField k Ω) where
  τ : L →ₐ[k] PowerSeries L
  τ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f
  cap : ℝ≥0
  cap_pos : 0 < cap
  cap_lt : cap < 1
  Sg : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω
  Sg_aff : ∃ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) L B ∧ (Sg : Set Ω) = localizationAtCenter (normValuation Ω) B
  Sg_co : ∀ (f : L) e, (f : Ω) ∈ Sg → seriesCoeff τ e f ∈ Sg
  D : ℕ
  tt : Fin D → L
  tt_mem : ∀ i, ((tt i : L) : Ω) ∈ Sg
  sepAlg : ∀ f : L, IsSeparable (IntermediateField.adjoin k (Set.range fun i => ((tt i : L) : Ω))) (f : Ω)
  r : ℕ
  bd : Fin r → Fin D
  bd_inj : Function.Injective bd
  bd_lt : ∀ i, ‖((tt (bd i) : L) : Ω)‖ < 1
  ϖ : k
  ϖ_ne : ϖ ≠ 0
  ϖ_lt : ‖algebraMap k Ω ϖ‖ < 1
  x0 : L
  x0_mem : ((x0 : L) : Ω) ∈ Sg
  x0_lt : ‖((x0 : L) : Ω)‖ < 1
  prod_eq : x0 * ∏ i, tt (bd i) = algebraMap k L ϖ
  ax0 : ∀ i e, seriesCoeff τ e (tt (bd i)) / ((tt (bd i) : L) : Ω) ∈ Sg
  θ : L
  G : Polynomial (MvPolynomial (Option (Fin D)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))
  G_monic : G.Monic
  G_root : ((G.map (MvPolynomial.aeval fun o : Option (Fin D) => o.elim ((x0 : L) : Ω) fun i => ((tt i : L) : Ω)).toRingHom).eval ((θ : L) : Ω)) = 0
  G_unit : ‖(Polynomial.derivative (G.map (MvPolynomial.aeval fun o : Option (Fin D) => o.elim ((x0 : L) : Ω) fun i => ((tt i : L) : Ω)).toRingHom)).eval ((θ : L) : Ω)‖ = 1
  Sg_std : (Sg : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))
    (insert ((θ : L) : Ω) (insert ((x0 : L) : Ω) (Set.range fun i => ((tt i : L) : Ω)))))
  poly : ∀ i, ∃ d, ∀ e, d < e → seriesCoeff τ e (tt i) = 0
  lawc : L
  law_le : ‖(lawc : Ω)‖ ≤ 1
  toPowerSeries_lawConstant : τ lawc = PowerSeries.C lawc
  law : ∀ (f : L) e₁ e₂, seriesCoeff τ e₂ (PowerSeries.coeff e₁ (τ f)) = ∑ e ∈ Finset.range (e₁ + e₂ + 1), seriesCoeff τ e f * lawCoeff (lawc : Ω) e e₁ e₂

variable {L : IntermediateField k Ω}

noncomputable def FormalFlow.coeff (A : FormalFlow L) (e : ℕ) (f : L) : Ω := seriesCoeff A.τ e f

def FormalFlow.IsContractiveOnDisc (A : FormalFlow L) (t : ℝ≥0) : Prop := ∀ (f : L) (e : ℕ), ‖A.coeff e f‖₊ * t ^ e ≤ ‖(f : Ω)‖₊

noncomputable def FormalFlow.radius (A : FormalFlow L) : ℝ≥0 := min A.cap (sSup {t | t ≤ 1 ∧ A.IsContractiveOnDisc t})

def FormalFlow.IsTightAt (A : FormalFlow L) (t : ℝ≥0) : Prop := ∃ (f : L) (e : ℕ), 0 < e ∧ (f : Ω) ≠ 0 ∧ ‖A.coeff e f‖₊ * t ^ e = ‖(f : Ω)‖₊

def IsFlowFamily {N : ℕ} {a : Fin N → Ω} (A : FormalFlow L) (z : Ω) (j : Fin N) (Φ : ParameterFamily L a) : Prop :=
  (∀ f : L, (f : Ω) ∈ A.Sg → HasSum (fun e => A.coeff e f * (z * a j) ^ e) (Φ.g f)) ∧
  ∀ f : L, (f : Ω) = z → A.τ f = PowerSeries.C f ∧ Φ.g z = z

def FormalFlow.IsExtendedBy (A : FormalFlow L) {L' : IntermediateField k Ω} (h : L ≤ L') (Z : Set Ω) (A' : FormalFlow L') : Prop :=
  A'.cap = A.cap ∧ (∀ (f : L) e, A'.coeff e (inclusion h f) = A.coeff e f) ∧ ∀ f : L', (f : Ω) ∈ Z → A'.τ f = PowerSeries.C f

def FormalFlow.IsTransportAlong (A : FormalFlow L) {L' : IntermediateField k Ω} (Q : L →ₐ[k] Ω) (hQ : Q.fieldRange = L') (A' : FormalFlow L') : Prop :=
  A'.cap = A.cap ∧ ∀ (f : L) (f' : L') e, (f' : Ω) = Q f → A'.coeff e f' = Q ((PowerSeries.coeff e (A.τ f) : L))

def FlowCoeffsIntegral (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω) : Prop :=
  (∀ f : L, (f : Ω) ∈ C.R → ∀ e, z ^ e * A.coeff e f ∈ C.R) ∧ ∀ i (f : L), (f : Ω) = C.x i → ∀ e, z ^ e * A.coeff e f / C.x i ∈ C.R

def HasUnitFlowCoeff (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω) : Prop :=
  ∃ (f : L) (e : ℕ), 0 < e ∧ (((f : Ω) ∈ C.R ∧ ‖z ^ e * A.coeff e f‖ = 1) ∨ ∃ i, (f : Ω) = C.x i ∧ ‖z ^ e * A.coeff e f / C.x i‖ = 1)

structure FlowConfiguration (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (N : ℕ) (a : Fin N → Ω) (n : ℕ) where
  family : Fin n → ParameterFamily (adjoinParams K₀ T) a
  grp : ∀ t, (family t).HasGroupLaw
  tori : ∀ i, ∃ t, (family t).IsTorusAction K₀ T i
  m : ℕ
  Ax : Fin m → FormalFlow (adjoinParams K₀ T)
  var : Fin m → Fin j
  fam : Fin m → Fin n
  par : Fin m → Fin N
  isAx : ∀ l, IsFlowFamily (Ax l) (T (var l)) (par l) (family (fam l))
  var_norm : ∀ l, ‖T (var l)‖₊ = (Ax l).radius
  V : Set (Fin j)
  var_mem : ∀ l, var l ∈ V
  toPowerSeries_adjoinedVar_eq_C : ∀ l, ∀ i ∈ V, ∀ f : adjoinParams K₀ T, (f : Ω) = T i → (Ax l).τ f = PowerSeries.C f
  semi : ∀ t, ∀ i ∈ V, (family t).IsSemiInvariant (T i)
  markedTight : Fin m → Prop
  isTightAt_radius_of_markedTight : ∀ l, markedTight l → (Ax l).IsTightAt (Ax l).radius
end

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def HasStabilizingGaussExtension (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (N : ℕ) (a : Fin N → Ω) (n : ℕ) (St : FlowConfiguration K₀ j T N a n)
    (M : IntermediateField k Ω) (g : ℝ≥0) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (Ψ : Finset Ω) : Prop :=
  ∃ (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0) (z : Fin St.m → Fin (j + s)) (C : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K₀ T) u))
    (FF' : Fin n → ParameterFamily (adjoinParams (adjoinParams K₀ T) u) a),
    (∀ i, 0 < c i ∧ c i < 1) ∧ IsGaussTuple (normValuation Ω) (M ⊔ adjoinParams (adjoinParams K₀ T) a).val u c ∧
    C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range u)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (u i)) ∧
    (∀ l (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), IsAffineModel (normValuation Ω) (adjoinParams K₀ T) B → ((St.Ax l).Sg : Set Ω) = localizationAtCenter (normValuation Ω) B →
      C.HasMonomialDenominatorsOver (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range u))) ∧
    (∀ t, (∀ f ∈ adjoinParams K₀ T, (FF' t).g f = (St.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧ IsStableUnder C a (FF' t).g) ∧
    (∀ (Φ : ParameterFamily (adjoinParams (adjoinParams K₀ T) u) a) i, Φ.IsTorusAction (adjoinParams K₀ T) u i → IsStableUnder C a Φ.g) ∧
    ∀ l, ‖Fin.append T u (z l)‖₊ ≤ (St.Ax l).cap ∧ ‖Fin.append T u (z l)‖₊ < (St.Ax l).radius * g ∧
      (St.markedTight l → z l = Fin.castAdd s (St.var l)) ∧
      ((∃ i ∈ St.V, z l = Fin.castAdd s i) ∨ ∃ i, z l = Fin.natAdd j i) ∧
      ∀ A' : FormalFlow (adjoinParams (adjoinParams K₀ T) u), (St.Ax l).IsExtendedBy le_sup_left (Set.range u) A' →
        FlowCoeffsIntegral A' C (Fin.append T u (z l)) ∧ (‖Fin.append T u (z l)‖₊ < (St.Ax l).cap → HasUnitFlowCoeff A' C (Fin.append T u (z l)))

def StabilizingGaussExtensionExists : Prop := ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω →
  ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω), Algebra.EssFiniteType k K₀ → AlgebraicIndependent K₀ T →
  HasMonomialLocalUniformizationEverywhere (normValuation Ω) K₀ → IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) (adjoinParams K₀ T)) → IsFull (normValuation Ω) (adjoinParams K₀ T) →
  ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1 → ∀ (n : ℕ) (St : FlowConfiguration K₀ j T N a n)
  (M : IntermediateField k Ω), adjoinParams (adjoinParams K₀ T) a ≤ M → Algebra.trdeg k M < Cardinal.aleph0 →
  ∀ (g : ℝ≥0), 1 < g → ∀ A, IsAffineModel (normValuation Ω) (adjoinParams K₀ T) A →
  ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinParams K₀ T ∧ ψ ≠ 0) → HasStabilizingGaussExtension k Ω K₀ j T N a n St M g A Ψ

def FlowCoeffsIntegralOfStable : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω →
  ∀ (L : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω) (A : FormalFlow L) (z : Ω) (j : Fin N) (Φ : ParameterFamily L a)
  (C : ValuationChart (normValuation Ω) L), IsGaussTuple (normValuation Ω) L.val a 1 → IsFlowFamily A z j Φ → A.IsContractiveOnDisc ‖z‖₊ → IsStableUnder C a Φ.g →
  (∃ A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) L A₀ ∧ (A₀ : Set Ω) ⊆ A.Sg ∧ C.HasMonomialDenominatorsOver A₀) →
  (A.Sg : Set Ω) ⊆ C.R → z ∈ C.R → ‖z‖ < 1 → C.IsGroundMaximalIdealMultiple z → FlowCoeffsIntegral A C z

def HasUnitFlowCoeffOfMonomialWitness : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (L : IntermediateField k Ω) (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω),
  FlowCoeffsIntegral A C z → ∀ (f : L) (e : ℕ), 0 < e → C.IsMonomial (f : Ω) → C.IsMonomial (z ^ e * A.coeff e f) →
  ‖z ^ e * A.coeff e f‖ = ‖(f : Ω)‖ → HasUnitFlowCoeff A C z

def FormalFlowRadiusProperties : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω → ∀ (L : IntermediateField k Ω) (A : FormalFlow L),
  A.IsContractiveOnDisc A.radius ∧
  (IsFull (normValuation Ω) L → HasMonomialLocalUniformization (normValuation Ω) L → 0 < A.radius) ∧
  (0 < A.radius → ∀ g : ℝ≥0, 1 < g → ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L') (A' : FormalFlow L'),
    A.IsTransportAlong Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius < A.radius * g) ∧
  (A.IsTightAt A.radius → ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L') (A' : FormalFlow L'),
    A.IsTransportAlong Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius ≤ A.radius) ∧
  (HasMonomialLocalUniformization (normValuation Ω) L → ¬ HasPositiveCorank (normValuation Ω) L → A.IsTightAt A.radius ∨ A.radius = A.cap) ∧
  ∀ (N : ℕ) (a : Fin N → Ω) (z : Ω) (j : Fin N), IsGaussTuple (normValuation Ω) L.val a 1 → (∃ f : L, (f : Ω) = z ∧ A.τ f = PowerSeries.C f) →
    ‖z‖₊ ≤ A.radius → ∃ Φ : ParameterFamily L a, IsFlowFamily A z j Φ ∧ Φ.HasGroupLaw ∧ (¬ A.IsTightAt ‖z‖₊ → Φ.ActsTriviallyOnGraded)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
