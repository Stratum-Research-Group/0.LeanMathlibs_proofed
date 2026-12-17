import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GaussExtension
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

noncomputable def groupLawCoeff {Ω : Type u} [Field Ω] (c : Ω) (e e₁ e₂ : ℕ) : Ω :=
  MvPolynomial.coeff (Finsupp.single 0 e₁ + Finsupp.single 1 e₂)
    ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) Ω) ^ e)

noncomputable def axisCoeff {L : IntermediateField k Ω} (τ : L →ₐ[k] PowerSeries L) (e : ℕ) (f : L) : Ω := ((PowerSeries.coeff e (τ f) : L) : Ω)

structure FormalFlow (L : IntermediateField k Ω) where
  τ : L →ₐ[k] PowerSeries L
  τ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f
  cap : ℝ≥0
  cap_pos : 0 < cap
  cap_lt : cap < 1
  Sg : Subalgebra k Ω
  Sg_aff : ∃ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ (normValuation Ω) L B ∧ (Sg : Set Ω) = centerLocalization (normValuation Ω) B
  Sg_co : ∀ (f : L) e, (f : Ω) ∈ Sg → axisCoeff τ e f ∈ Sg
  D : ℕ
  tt : Fin D → L
  tt_mem : ∀ i, ((tt i : L) : Ω) ∈ Sg
  pb : ∀ f : L, ∃! c : (Fin D → Fin (ringExpChar Ω)) → L, f = ∑ I, (∏ i, tt i ^ (I i : ℕ)) * c I ^ ringExpChar Ω
  span : ∀ f : L, (f : Ω) ∈ Sg → ∃ c : (Fin D → Fin (ringExpChar Ω)) → L, (∀ I, ((c I : L) : Ω) ∈ Sg) ∧
    f = ∑ I, (∏ i, tt i ^ (I i : ℕ)) * c I ^ ringExpChar Ω
  poly : ∀ i, ∃ d, ∀ e, d < e → axisCoeff τ e (tt i) = 0
  lawc : L
  law_le : ‖(lawc : Ω)‖ ≤ 1
  expansion_groupLawConst : τ lawc = PowerSeries.C lawc
  law : ∀ (f : L) e₁ e₂, axisCoeff τ e₂ (PowerSeries.coeff e₁ (τ f)) = ∑ e ∈ Finset.range (e₁ + e₂ + 1), axisCoeff τ e f * groupLawCoeff (lawc : Ω) e e₁ e₂

variable {L : IntermediateField k Ω}

noncomputable def FormalFlow.coeff (A : FormalFlow L) (e : ℕ) (f : L) : Ω := axisCoeff A.τ e f

def FormalFlow.NormNonincreasingOnDisc (A : FormalFlow L) (t : ℝ≥0) : Prop := ∀ (f : L) (e : ℕ), ‖A.coeff e f‖₊ * t ^ e ≤ ‖(f : Ω)‖₊

noncomputable def FormalFlow.radius (A : FormalFlow L) : ℝ≥0 := min A.cap (sSup {t | t ≤ 1 ∧ A.NormNonincreasingOnDisc t})

def FormalFlow.IsTightAt (A : FormalFlow L) (t : ℝ≥0) : Prop := ∃ (f : L) (e : ℕ), 0 < e ∧ (f : Ω) ≠ 0 ∧ ‖A.coeff e f‖₊ * t ^ e = ‖(f : Ω)‖₊

def IsFlowFamily {N : ℕ} {a : Fin N → Ω} (A : FormalFlow L) (z : Ω) (j : Fin N) (Φ : AutomorphismFamily κg L a) : Prop :=
  (∀ f : L, (f : Ω) ∈ A.Sg → HasSum (fun e => A.coeff e f * (z * a j) ^ e) (Φ.g f)) ∧
  ∀ f : L, (f : Ω) = z → A.τ f = PowerSeries.C f ∧ Φ.g z = z

def FormalFlow.IsAffineOver (A : FormalFlow L) (κ : Subfield Ω) : Prop := ∃ B : Subalgebra k Ω, IsAffineModel κ (normValuation Ω) L B ∧ (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B

def FormalFlow.IsExtensionTo (A : FormalFlow L) {L' : IntermediateField k Ω} (h : L ≤ L') (Z : Set Ω) (A' : FormalFlow L') : Prop :=
  A'.cap = A.cap ∧ (∀ (f : L) e, A'.coeff e (inclusion h f) = A.coeff e f) ∧ ∀ f : L', (f : Ω) ∈ Z → A'.τ f = PowerSeries.C f

def FormalFlow.IsPushforward (A : FormalFlow L) {L' : IntermediateField k Ω} (Q : L →ₐ[k] Ω) (hQ : Q.fieldRange = L') (A' : FormalFlow L') : Prop :=
  A'.cap = A.cap ∧ ∀ (f : L) (f' : L') e, (f' : Ω) = Q f → A'.coeff e f' = Q ((PowerSeries.coeff e (A.τ f) : L))

def ScaledCoeffsIntegral (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω) : Prop :=
  (∀ f : L, (f : Ω) ∈ C.R → ∀ e, z ^ e * A.coeff e f ∈ C.R) ∧ ∀ i (f : L), (f : Ω) = C.x i → ∀ e, z ^ e * A.coeff e f / C.x i ∈ C.R

def ExistsScaledCoeffUnit (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω) : Prop :=
  ∃ (f : L) (e : ℕ), 0 < e ∧ (((f : Ω) ∈ C.R ∧ ‖z ^ e * A.coeff e f‖ = 1) ∨ ∃ i, (f : Ω) = C.x i ∧ ‖z ^ e * A.coeff e f / C.x i‖ = 1)

structure FlowConfiguration (κg : Subfield Ω) (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (N : ℕ) (a : Fin N → Ω) (n : ℕ) where
  family : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a
  grp : ∀ t, (family t).HasGroupLaw
  tori : ∀ i, ∃ t, (family t).IsTorusAction K₀ T i
  m : ℕ
  Ax : Fin m → FormalFlow (adjoinTuple K₀ T)
  var : Fin m → Fin j
  fam : Fin m → Fin n
  par : Fin m → Fin N
  isAx : ∀ l, IsFlowFamily (Ax l) (T (var l)) (par l) (family (fam l))
  var_norm : ∀ l, ‖T (var l)‖₊ = (Ax l).radius
  V : Set (Fin j)
  var_mem : ∀ l, var l ∈ V
  expansion_adjoinedVar_eq_C : ∀ l, ∀ i ∈ V, ∀ f : adjoinTuple K₀ T, (f : Ω) = T i → (Ax l).τ f = PowerSeries.C f
  semi : ∀ t, ∀ i ∈ V, (family t).IsSemiInvariant (T i)
  rigid : Fin m → Prop
  isTightAt_of_rigid : ∀ l, rigid l → (Ax l).IsTightAt (Ax l).radius
  axG : ∀ l, (Ax l).IsAffineOver κg
end

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def ExistsStabilizingChart {κg : Subfield Ω} (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (N : ℕ) (a : Fin N → Ω) (n : ℕ) (St : FlowConfiguration κg K₀ j T N a n)
    (M : IntermediateField k Ω) (g : ℝ≥0) (A : Subalgebra k Ω) (Ψ : Finset Ω) : Prop :=
  ∃ (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0) (z : Fin St.m → Fin (j + s)) (C : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) u))
    (FF' : Fin n → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ T) u) a),
    (∀ i, 0 < c i ∧ c i < 1) ∧ IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val u c ∧
    C.HasMonomialDenominators (A ⊔ Algebra.adjoin k (Set.range u)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (u i)) ∧
    (∀ l (B : Subalgebra k Ω), IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) B → ((St.Ax l).Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      C.HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range u))) ∧
    (∀ t, (∀ f ∈ adjoinTuple K₀ T, (FF' t).g f = (St.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧ IsStableAt κg C a (FF' t).g) ∧
    (∀ (Φ : AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ T) u) a) i, Φ.IsTorusAction (adjoinTuple K₀ T) u i → IsStableAt κg C a Φ.g) ∧
    ∀ l, ‖Fin.append T u (z l)‖₊ ≤ (St.Ax l).cap ∧ ‖Fin.append T u (z l)‖₊ < (St.Ax l).radius * g ∧
      (St.rigid l → z l = Fin.castAdd s (St.var l)) ∧
      ((∃ i ∈ St.V, z l = Fin.castAdd s i) ∨ ∃ i, z l = Fin.natAdd j i) ∧
      ∀ A' : FormalFlow (adjoinTuple (adjoinTuple K₀ T) u), (St.Ax l).IsExtensionTo le_sup_left (Set.range u) A' →
        ScaledCoeffsIntegral A' C (Fin.append T u (z l)) ∧ (‖Fin.append T u (z l)‖₊ < (St.Ax l).cap → ExistsScaledCoeffUnit A' C (Fin.append T u (z l)))

def StabilizingChartTheorem : Prop := ∀ κg : Subfield Ω, ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω →
  ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω), IsSmallFiniteTypeOverGround κg K₀ → AlgebraicIndependent K₀ T →
  HasLocalMonomializationAtThick κg (normValuation Ω) K₀ → IsValuedFunctionFieldOverGround κg (adjoinTuple K₀ T) → IsFull (normValuation Ω) (adjoinTuple K₀ T) →
  ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1 → ∀ (n : ℕ) (St : FlowConfiguration κg K₀ j T N a n)
  (M : IntermediateField k Ω), adjoinTuple (adjoinTuple K₀ T) a ≤ M → IsSmall M →
  ∀ (g : ℝ≥0), 1 < g → ∀ A, IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) A →
  ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K₀ T ∧ ψ ≠ 0) → ExistsStabilizingChart k Ω K₀ j T N a n St M g A Ψ

def ScaledCoeffsIntegralOfStable : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω →
  ∀ (L : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω) (A : FormalFlow L) (z : Ω) (j : Fin N) (Φ : AutomorphismFamily κg L a)
  (C : ValuationChart (normValuation Ω) L), IsFull (normValuation Ω) L → IsGaussTuple (normValuation Ω) L.val a 1 → IsFlowFamily A z j Φ → A.NormNonincreasingOnDisc ‖z‖₊ → IsStableAt κg C a Φ.g →
  (∃ A₀ : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) L A₀ ∧ (A₀ : Set Ω) ⊆ A.Sg ∧ C.HasMonomialDenominators A₀) →
  (A.Sg : Set Ω) ⊆ C.R → z ∈ C.R → ‖z‖ < 1 → ScaledCoeffsIntegral A C z

def ExistsScaledCoeffUnitOfMonomialWitness : Prop := ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] (L : IntermediateField k Ω) (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω),
  ScaledCoeffsIntegral A C z → ∀ (f : L) (e : ℕ), 0 < e → C.IsMonomial (f : Ω) → C.IsMonomial (z ^ e * A.coeff e f) →
  ‖z ^ e * A.coeff e f‖ = ‖(f : Ω)‖ → ExistsScaledCoeffUnit A C z

def FormalFlowRadiusProperties : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω → ∀ (L : IntermediateField k Ω) (A : FormalFlow L),
  A.IsAffineOver κg → IsSmall L →
  A.NormNonincreasingOnDisc A.radius ∧
  (IsFull (normValuation Ω) L → HasLocalMonomialization κg (normValuation Ω) L → 0 < A.radius) ∧
  (0 < A.radius → ∀ g : ℝ≥0, 1 < g → ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L') (A' : FormalFlow L'),
    A.IsPushforward Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius < A.radius * g) ∧
  (A.IsTightAt A.radius → ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L') (A' : FormalFlow L'),
    A.IsPushforward Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius ≤ A.radius) ∧
  (HasLocalMonomialization κg (normValuation Ω) L → ¬ CorankPos κg L → A.IsTightAt A.radius ∨ A.radius = A.cap) ∧
  ∀ (N : ℕ) (a : Fin N → Ω) (z : Ω) (j : Fin N), IsGaussTuple (normValuation Ω) L.val a 1 → (∃ f : L, (f : Ω) = z ∧ A.τ f = PowerSeries.C f) →
    ‖z‖₊ ≤ A.radius → ∃ Φ : AutomorphismFamily κg L a, IsFlowFamily A z j Φ ∧ Φ.HasGroupLaw ∧ (¬ A.IsTightAt ‖z‖₊ → Φ.IsResiduallyTrivial)

end Desingularization.LogResolution.PushedBall
