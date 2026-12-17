import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.DescentCharts
import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def groupLawCoeff {Ω : Type u} [Field Ω] (c : Ω) (e e₁ e₂ : ℕ) : Ω :=
  MvPolynomial.coeff (Finsupp.single 0 e₁ + Finsupp.single 1 e₂)
    ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) Ω) ^ e)

noncomputable def powerSeriesCoeff {L : IntermediateField k Ω} (τ : L →ₐ[k] PowerSeries L) (e : ℕ) (f : L) : Ω := ((PowerSeries.coeff e (τ f) : L) : Ω)

structure FormalFlow (L : IntermediateField k Ω) where
  τ : L →ₐ[k] PowerSeries L
  τ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f
  cap : ℝ≥0
  cap_pos : 0 < cap
  cap_lt : cap < 1
  Sg : Subalgebra k Ω
  Sg_aff : ∃ B : Subalgebra k Ω, IsAffineModel (normValuation Ω) L B ∧ (Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B
  Sg_co : ∀ (f : L) e, (f : Ω) ∈ Sg → powerSeriesCoeff τ e f ∈ Sg
  D : ℕ
  tt : Fin D → L
  tt_mem : ∀ i, ((tt i : L) : Ω) ∈ Sg
  sepAlg : ∀ f : L, IsSeparable (IntermediateField.adjoin k (Set.range fun i => ((tt i : L) : Ω))) (f : Ω)
  θ : L
  G : Polynomial (MvPolynomial (Fin D) k)
  G_monic : G.Monic
  G_root : ((G.map (MvPolynomial.aeval fun i => ((tt i : L) : Ω)).toRingHom).eval ((θ : L) : Ω)) = 0
  G_unit : ‖(Polynomial.derivative (G.map (MvPolynomial.aeval fun i => ((tt i : L) : Ω)).toRingHom)).eval ((θ : L) : Ω)‖ = 1
  Sg_std : (Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k (insert ((θ : L) : Ω) (Set.range fun i => ((tt i : L) : Ω))))
  poly : ∀ i, ∃ d, ∀ e, d < e → powerSeriesCoeff τ e (tt i) = 0
  lawc : L
  law_le : ‖(lawc : Ω)‖ ≤ 1
  toPowerSeries_lawConst : τ lawc = PowerSeries.C lawc
  law : ∀ (f : L) e₁ e₂, powerSeriesCoeff τ e₂ (PowerSeries.coeff e₁ (τ f)) = ∑ e ∈ Finset.range (e₁ + e₂ + 1), powerSeriesCoeff τ e f * groupLawCoeff (lawc : Ω) e e₁ e₂

variable {L : IntermediateField k Ω}

noncomputable def FormalFlow.coeff (A : FormalFlow L) (e : ℕ) (f : L) : Ω := powerSeriesCoeff A.τ e f

def FormalFlow.IsNormNonincreasingOnDisc (A : FormalFlow L) (t : ℝ≥0) : Prop := ∀ (f : L) (e : ℕ), ‖A.coeff e f‖₊ * t ^ e ≤ ‖(f : Ω)‖₊

noncomputable def FormalFlow.radius (A : FormalFlow L) : ℝ≥0 := min A.cap (sSup {t | t ≤ 1 ∧ A.IsNormNonincreasingOnDisc t})

def FormalFlow.IsTight (A : FormalFlow L) (t : ℝ≥0) : Prop := ∃ (f : L) (e : ℕ), 0 < e ∧ (f : Ω) ≠ 0 ∧ ‖A.coeff e f‖₊ * t ^ e = ‖(f : Ω)‖₊

def IsFormalFlowFamily {N : ℕ} {a : Fin N → Ω} (A : FormalFlow L) (z : Ω) (j : Fin N) (Φ : IsometricFamily L a) : Prop :=
  (∀ f : L, (f : Ω) ∈ A.Sg → HasSum (fun e => A.coeff e f * (z * a j) ^ e) (Φ.g f)) ∧
  ∀ f : L, (f : Ω) = z → A.τ f = PowerSeries.C f ∧ Φ.g z = z

def FormalFlow.ExtendsTo (A : FormalFlow L) {L' : IntermediateField k Ω} (h : L ≤ L') (Z : Set Ω) (A' : FormalFlow L') : Prop :=
  A'.cap = A.cap ∧ (∀ (f : L) e, A'.coeff e (inclusion h f) = A.coeff e f) ∧ ∀ f : L', (f : Ω) ∈ Z → A'.τ f = PowerSeries.C f

def FormalFlow.IsTransport (A : FormalFlow L) {L' : IntermediateField k Ω} (Q : L →ₐ[k] Ω) (hQ : Q.fieldRange = L') (A' : FormalFlow L') : Prop :=
  A'.cap = A.cap ∧ ∀ (f : L) (f' : L') e, (f' : Ω) = Q f → A'.coeff e f' = Q ((PowerSeries.coeff e (A.τ f) : L))

def ScaledCoeffsInChart (A : FormalFlow L) (C : MonomialChart (normValuation Ω) L) (z : Ω) : Prop :=
  (∀ f : L, (f : Ω) ∈ C.R → ∀ e, z ^ e * A.coeff e f ∈ C.R) ∧ ∀ i (f : L), (f : Ω) = C.x i → ∀ e, z ^ e * A.coeff e f / C.x i ∈ C.R

def HasUnitScaledCoeff (A : FormalFlow L) (C : MonomialChart (normValuation Ω) L) (z : Ω) : Prop :=
  ∃ (f : L) (e : ℕ), 0 < e ∧ (((f : Ω) ∈ C.R ∧ ‖z ^ e * A.coeff e f‖ = 1) ∨ ∃ i, (f : Ω) = C.x i ∧ ‖z ^ e * A.coeff e f / C.x i‖ = 1)

structure FormalFlowConfiguration (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (N : ℕ) (a : Fin N → Ω) (n : ℕ) where
  family : Fin n → IsometricFamily (adjoinTuple K₀ T) a
  grp : ∀ t, (family t).IsGroupLaw
  tori : ∀ i, ∃ t, (family t).IsTorus K₀ T i
  m : ℕ
  Ax : Fin m → FormalFlow (adjoinTuple K₀ T)
  var : Fin m → Fin j
  fam : Fin m → Fin n
  par : Fin m → Fin N
  isAx : ∀ l, IsFormalFlowFamily (Ax l) (T (var l)) (par l) (family (fam l))
  var_norm : ∀ l, ‖T (var l)‖₊ = (Ax l).radius
  V : Set (Fin j)
  var_mem : ∀ l, var l ∈ V
  toPowerSeries_adjoinedVar : ∀ l, ∀ i ∈ V, ∀ f : adjoinTuple K₀ T, (f : Ω) = T i → (Ax l).τ f = PowerSeries.C f
  semi : ∀ t, ∀ i ∈ V, (family t).MulByParameterField (T i)
  isPinned : Fin m → Prop
  isTight_of_isPinned : ∀ l, isPinned l → (Ax l).IsTight (Ax l).radius
end

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def FlowStabilizationConclusion (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (N : ℕ) (a : Fin N → Ω) (n : ℕ) (St : FormalFlowConfiguration K₀ j T N a n)
    (M : IntermediateField k Ω) (g : ℝ≥0) (A : Subalgebra k Ω) (Ψ : Finset Ω) : Prop :=
  ∃ (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0) (z : Fin St.m → Fin (j + s)) (C : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) u))
    (FF' : Fin n → IsometricFamily (adjoinTuple (adjoinTuple K₀ T) u) a),
    (∀ i, 0 < c i ∧ c i < 1) ∧ IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val u c ∧
    C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k (Set.range u)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (u i)) ∧
    (∀ l (B : Subalgebra k Ω), IsAffineModel (normValuation Ω) (adjoinTuple K₀ T) B → ((St.Ax l).Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B →
      C.HasMonomialDenominatorsOver (B ⊔ Algebra.adjoin k (Set.range u))) ∧
    (∀ t, (∀ f ∈ adjoinTuple K₀ T, (FF' t).g f = (St.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧ StableAt C a (FF' t).g) ∧
    (∀ (Φ : IsometricFamily (adjoinTuple (adjoinTuple K₀ T) u) a) i, Φ.IsTorus (adjoinTuple K₀ T) u i → StableAt C a Φ.g) ∧
    ∀ l, ‖Fin.append T u (z l)‖₊ ≤ (St.Ax l).cap ∧ ‖Fin.append T u (z l)‖₊ < (St.Ax l).radius * g ∧
      (St.isPinned l → z l = Fin.castAdd s (St.var l)) ∧
      ((∃ i ∈ St.V, z l = Fin.castAdd s i) ∨ ∃ i, z l = Fin.natAdd j i) ∧
      ∀ A' : FormalFlow (adjoinTuple (adjoinTuple K₀ T) u), (St.Ax l).ExtendsTo le_sup_left (Set.range u) A' →
        ScaledCoeffsInChart A' C (Fin.append T u (z l)) ∧ (‖Fin.append T u (z l)‖₊ < (St.Ax l).cap → HasUnitScaledCoeff A' C (Fin.append T u (z l)))

def FlowStabilizationAllCoranks : Prop := ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω →
  ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω), Algebra.EssFiniteType k K₀ → AlgebraicIndependent K₀ T →
  HasLocalMonomializationAtAllEmbeddings (normValuation Ω) K₀ → Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) (adjoinTuple K₀ T)) → IsFullValuation (normValuation Ω) (adjoinTuple K₀ T) →
  ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1 → ∀ (n : ℕ) (St : FormalFlowConfiguration K₀ j T N a n)
  (M : IntermediateField k Ω), adjoinTuple (adjoinTuple K₀ T) a ≤ M → Algebra.trdeg k M < Cardinal.aleph0 →
  ∀ (g : ℝ≥0), 1 < g → ∀ A, IsAffineModel (normValuation Ω) (adjoinTuple K₀ T) A →
  ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K₀ T ∧ ψ ≠ 0) → FlowStabilizationConclusion k Ω K₀ j T N a n St M g A Ψ

def ScaledCoeffsInChartOfStable : Prop := ∀ [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω →
  ∀ (L : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω) (A : FormalFlow L) (z : Ω) (j : Fin N) (Φ : IsometricFamily L a)
  (C : MonomialChart (normValuation Ω) L), IsGaussTuple (normValuation Ω) L.val a 1 → IsFormalFlowFamily A z j Φ → A.IsNormNonincreasingOnDisc ‖z‖₊ → StableAt C a Φ.g →
  (∃ A₀ : Subalgebra k Ω, IsAffineModel (normValuation Ω) L A₀ ∧ (A₀ : Set Ω) ⊆ A.Sg ∧ C.HasMonomialDenominatorsOver A₀) →
  (A.Sg : Set Ω) ⊆ C.R → z ∈ C.R → ‖z‖ < 1 → ScaledCoeffsInChart A C z

def HasUnitScaledCoeffOfMonomialWitness : Prop := ∀ [Desingularization.PerfectBaseField k] (L : IntermediateField k Ω) (A : FormalFlow L) (C : MonomialChart (normValuation Ω) L) (z : Ω),
  ScaledCoeffsInChart A C z → ∀ (f : L) (e : ℕ), 0 < e → C.IsMonomial (f : Ω) → C.IsMonomial (z ^ e * A.coeff e f) →
  ‖z ^ e * A.coeff e f‖ = ‖(f : Ω)‖ → HasUnitScaledCoeff A C z

def FormalFlowRadiusProperties : Prop := ∀ [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω → ∀ (L : IntermediateField k Ω) (A : FormalFlow L),
  A.IsNormNonincreasingOnDisc A.radius ∧
  (IsFullValuation (normValuation Ω) L → HasLocalMonomialization (normValuation Ω) L → 0 < A.radius) ∧
  (0 < A.radius → ∀ g : ℝ≥0, 1 < g → ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L') (A' : FormalFlow L'),
    A.IsTransport Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius < A.radius * g) ∧
  (A.IsTight A.radius → ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L') (A' : FormalFlow L'),
    A.IsTransport Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius ≤ A.radius) ∧
  (HasLocalMonomialization (normValuation Ω) L → ¬ HasPosCorank (normValuation Ω) L → A.IsTight A.radius ∨ A.radius = A.cap) ∧
  ∀ (N : ℕ) (a : Fin N → Ω) (z : Ω) (j : Fin N), IsGaussTuple (normValuation Ω) L.val a 1 → (∃ f : L, (f : Ω) = z ∧ A.τ f = PowerSeries.C f) →
    ‖z‖₊ ≤ A.radius → ∃ Φ : IsometricFamily L a, IsFormalFlowFamily A z j Φ ∧ Φ.IsGroupLaw ∧ (¬ A.IsTight ‖z‖₊ → Φ.IsGradedTrivial)

end Desingularization.SemistableReduction.FormalFlows
