import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FormalFlows.FormalFlowGaussExtension
import Desingularization.LogResolution.FormalFlows.FormalFlowCastChart
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedRefinement

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_formalFlow_extension_localSubalgebra_eq [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hAxisExt : FlowExtendsToGaussExtension k Ω)
    (hBA : BallConditionsOfLooseTranslation k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N n : ℕ} {a : Fin N → Ω}
    {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a} {p nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) (adjoinTuple K₀ T)) Ω 1}
    (X : ChartTower p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedValuationWithFamilies X) (Z : GaussExtension Y) (i : Fin nA) (A : FormalFlow (adjoinTuple K₀ T)) (z : Ω)
    (hzK : z ∈ adjoinTuple K₀ T) (hzth0 : ‖z‖₊ = A.radius) (hAG : A.IsAffineOver κg)
    (hlet : ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f zz : adjoinTuple K₀ T), (zz : Ω) = z → (f : Ω) ∈ A.Sg →
      HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P zz * s 0) ^ e) ((ℓA i).act P s f))
    (hDB : ∀ B : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) B → (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B → X.C₁.HasMonomialDenominators B)
    (hzm : X.C₂.IsMonomial z) (hzρ : ‖z‖₊ * X.ρA < 1) (hνA : X.ρA * ‖((X.νA : adjoinTuple K₀ T) : Ω)‖₊ = 1)
    (hzν : X.C₂.IsAdaptedMonomial (z / ((X.νA : adjoinTuple K₀ T) : Ω)))
    {K₀' : IntermediateField k Ω} {j₁ m : ℕ} {T₁ : Fin j₁ → Ω} (b : Fin m → Ω) (hQ₁ : Y.Q.fieldRange ≤ adjoinTuple K₀' T₁)
    (hmemu : Y.u ∈ adjoinTuple K₀' T₁) (hmemb : ∀ i, b i ∈ adjoinTuple K₀' T₁) (A₁₀ : FormalFlow (adjoinTuple K₀' T₁)) (hAG₁ : A₁₀.IsAffineOver Y.pushedGround)
    (hco₁ : ∀ (f₀ : adjoinTuple K₀ T) (f g : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (f' : adjoinTuple K₀' T₁) (e : ℕ), (f : Ω) = f₀ →
        (g : Ω) = A.coeff e f₀ → (f' : Ω) = Y.Q f → A₁₀.coeff e f' = Y.Q g)
    (hSg₁ : (A₁₀.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : adjoinTuple (adjoinTuple K₀ T) ![Y.u] => Y.Q f) ''
        {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k (insert Y.u (Set.range b))))
    (hfix₁ : ∀ f' : adjoinTuple K₀' T₁, ((f' : Ω) = Y.u ∨ (f' : Ω) ∈ Set.range b) → A₁₀.τ f' = PowerSeries.C f')
    {s'' : ℕ} (u'' : Fin s'' → Ω) (c'' : Fin s'' → ℝ≥0) (hc'' : ∀ i, 0 < c'' i ∧ c'' i < 1)
    (hG'' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀' T₁).val u'' c'') (C'' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀' T₁) u''))
    (hB'' : ∀ B : Subalgebra k Ω, IsAffineModel Y.pushedGround (normValuation Ω) (adjoinTuple K₀' T₁) B → (A₁₀.Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      C''.HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range u'')))
    (zf : Ω) (hzth : ‖zf‖₊ ≤ ‖z‖₊ * X.ρA)
    (hRA : ∀ A'' : FormalFlow (adjoinTuple (adjoinTuple K₀' T₁) u''), A₁₀.IsExtensionTo le_sup_left (Set.range u'') A'' →
      ScaledCoeffsIntegral A'' C'' zf ∧ (‖zf‖₊ < A₁₀.cap → ExistsScaledCoeffUnit A'' C'' zf)) (hcap₁ : A₁₀.cap = A.cap)
    (hF : adjoinTuple (adjoinTuple K₀' T₁) u'' = Z.Qb.fieldRange) (hR₁ : Z.R₁ = hF ▸ C'')
    (hRZb : Set.range Z.b = Set.range b ∪ Set.range u'') (hR₁u : Z.R₁.IsAdaptedMonomial Y.u) (hR₁b : ∀ i, Z.R₁.IsAdaptedMonomial (Z.b i))
    (hzfZ : zf ∈ Set.range Z.b)
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b)) (hC₂R₀ : X.C₂.R ≤ R₀.R) (hR₀b : ∀ i, R₀.IsAdaptedMonomial (Z.b i))
    (hmono₂ : ∀ f, X.C₂.IsMonomial f → R₀.IsMonomial f)
    (hball : ∀ π, IsInUnitBall (normValuation Ω) R₀.R R₀.x π → ∃ π₁, IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁ ∧
      (∀ (f : R₀.R) (f₁ : Z.R₁.R), (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) = f₁ → π₁ f₁ = π f) ∧
      ∀ c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsOneVariableTranslate X i c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁' ∧
          IsOneVariableTranslate X i c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) π₁ π₁'))
    (hDenB : ∀ B : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) B → (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      R₀.HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range (Fin.append ![Y.u] Z.b))))
    (rf : Fin (1 + Z.m) → ℝ≥0) (hrf : ∀ i, 0 < rf i ∧ rf i ≤ 1) (hGK : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val (Fin.append ![Y.u] Z.b) rf)
    (hLeq : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![Y.u] Z.b)) :
    ∃ A' : FormalFlow (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b),
      A.IsExtensionTo (le_sup_left.trans le_sup_left) (insert Y.u (Set.range Z.b)) A' ∧
      (A'.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (A.Sg ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))) ∧
      (A'.Sg : Set Ω) ⊆ R₀.R ∧
      (∃ A₀ : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b) A₀ ∧
        (A₀ : Set Ω) ⊆ (A'.Sg : Set Ω) ∧ R₀.HasMonomialDenominators A₀) ∧ A'.IsAffineOver κg := by
  classical
  obtain ⟨B₀, hB₀a, hSgB₀⟩ := hAG
  obtain ⟨Ap, hExtp, -, -, hSgp, -⟩ := hAxisExt κg hB (adjoinTuple K₀ T) A (1 + Z.m) (Fin.append ![Y.u] Z.b) rf hrf hGK
  obtain ⟨A', hExt', hSgc⟩ := FormalFlowExistence.exists_isExtensionTo_of_eq A hLeq.symm le_sup_left (le_sup_left.trans le_sup_left)
    (range_append_singleton_eq_insert Y.u Z.b) Ap hExtp
  have hnormZ : ∀ i, ‖Z.b i‖₊ < 1 := fun i => by
    have h := Z.gauss.1 i
    rw [show normValuation _ (Z.b i) = ‖Z.b i‖₊ from rfl] at h
    rw [h]; exact (Z.r_mem i).2
  have hnormu : ‖Y.u‖₊ < 1 := by rw [(MonomialElements.nnnorm_gaussVariable_and_scaledParams Y).1]; exact Y.ru_lt
  have hnormuf : ∀ i, ‖Fin.append ![Y.u] Z.b i‖₊ ≤ 1 := fun i => by
    refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
    · rw [Fin.append_left]
      have : i0 = 0 := Subsingleton.elim _ _
      subst this; exact hnormu.le
    · rw [Fin.append_right]; exact (hnormZ i1).le
  have hSgB' : (A'.Sg : Set Ω) = centerLocalization (normValuation Ω) (B₀ ⊔ Algebra.adjoin k (Set.range (Fin.append ![Y.u] Z.b))) := by
    rw [hSgc, hSgp]; exact StabilizingChartTheoremCorankSucc.centerSubalgebraSupAdjoin _ B₀ hSgB₀ _
  have hD₀ := hDenB B₀ hB₀a hSgB₀
  have hSgR₀ : (A'.Sg : Set Ω) ⊆ R₀.R := by rw [hSgB']; exact StabilizingChartTheoremCorankZero.centerLocalization_subset_centerRing R₀ hD₀.1
  refine ⟨A', hExt', by rw [hSgc, hSgp, range_append_singleton_eq_insert], hSgR₀, ?_, ?_⟩
  · exact ⟨B₀ ⊔ Algebra.adjoin k (Set.range (Fin.append ![Y.u] Z.b)),
      isAffineModel_of_eq hLeq.symm (ChartCast.adjoinTuple_sup_adjoin_of_nnnorm_le_one hB hB₀a _ hnormuf),
      fun x hx => by rw [hSgB']; exact StabilizingChartTheoremCorankZero.subset_centerLocalization _ hx, hD₀⟩
  · exact ⟨_, isAffineModel_of_eq hLeq.symm (ChartCast.adjoinTuple_sup_adjoin_of_nnnorm_le_one hB hB₀a _ hnormuf), hSgB'⟩

theorem exists_formalFlow_extension_liftsMoves [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hAxisExt : FlowExtendsToGaussExtension k Ω)
    (hBA : BallConditionsOfLooseTranslation k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N n : ℕ} {a : Fin N → Ω}
    {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a} {p nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) (adjoinTuple K₀ T)) Ω 1}
    (X : ChartTower p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedValuationWithFamilies X) (Z : GaussExtension Y) (i : Fin nA) (A : FormalFlow (adjoinTuple K₀ T)) (z : Ω)
    (hzK : z ∈ adjoinTuple K₀ T) (hzth0 : ‖z‖₊ = A.radius) (hAG : A.IsAffineOver κg)
    (hlet : ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f zz : adjoinTuple K₀ T), (zz : Ω) = z → (f : Ω) ∈ A.Sg →
      HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P zz * s 0) ^ e) ((ℓA i).act P s f))
    (hDB : ∀ B : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) B → (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B → X.C₁.HasMonomialDenominators B)
    (hzm : X.C₂.IsMonomial z) (hzρ : ‖z‖₊ * X.ρA < 1) (hνA : X.ρA * ‖((X.νA : adjoinTuple K₀ T) : Ω)‖₊ = 1)
    (hzν : X.C₂.IsAdaptedMonomial (z / ((X.νA : adjoinTuple K₀ T) : Ω)))
    {K₀' : IntermediateField k Ω} {j₁ m : ℕ} {T₁ : Fin j₁ → Ω} (b : Fin m → Ω) (hQ₁ : Y.Q.fieldRange ≤ adjoinTuple K₀' T₁)
    (hmemu : Y.u ∈ adjoinTuple K₀' T₁) (hmemb : ∀ i, b i ∈ adjoinTuple K₀' T₁) (A₁₀ : FormalFlow (adjoinTuple K₀' T₁)) (hAG₁ : A₁₀.IsAffineOver Y.pushedGround)
    (hco₁ : ∀ (f₀ : adjoinTuple K₀ T) (f g : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (f' : adjoinTuple K₀' T₁) (e : ℕ), (f : Ω) = f₀ →
        (g : Ω) = A.coeff e f₀ → (f' : Ω) = Y.Q f → A₁₀.coeff e f' = Y.Q g)
    (hSg₁ : (A₁₀.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : adjoinTuple (adjoinTuple K₀ T) ![Y.u] => Y.Q f) ''
        {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k (insert Y.u (Set.range b))))
    (hfix₁ : ∀ f' : adjoinTuple K₀' T₁, ((f' : Ω) = Y.u ∨ (f' : Ω) ∈ Set.range b) → A₁₀.τ f' = PowerSeries.C f')
    {s'' : ℕ} (u'' : Fin s'' → Ω) (c'' : Fin s'' → ℝ≥0) (hc'' : ∀ i, 0 < c'' i ∧ c'' i < 1)
    (hG'' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀' T₁).val u'' c'') (C'' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀' T₁) u''))
    (hB'' : ∀ B : Subalgebra k Ω, IsAffineModel Y.pushedGround (normValuation Ω) (adjoinTuple K₀' T₁) B → (A₁₀.Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      C''.HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range u'')))
    (zf : Ω) (hzth : ‖zf‖₊ ≤ ‖z‖₊ * X.ρA)
    (hRA : ∀ A'' : FormalFlow (adjoinTuple (adjoinTuple K₀' T₁) u''), A₁₀.IsExtensionTo le_sup_left (Set.range u'') A'' →
      ScaledCoeffsIntegral A'' C'' zf ∧ (‖zf‖₊ < A₁₀.cap → ExistsScaledCoeffUnit A'' C'' zf)) (hcap₁ : A₁₀.cap = A.cap)
    (hF : adjoinTuple (adjoinTuple K₀' T₁) u'' = Z.Qb.fieldRange) (hR₁ : Z.R₁ = hF ▸ C'')
    (hRZb : Set.range Z.b = Set.range b ∪ Set.range u'') (hR₁u : Z.R₁.IsAdaptedMonomial Y.u) (hR₁b : ∀ i, Z.R₁.IsAdaptedMonomial (Z.b i))
    (hzfZ : zf ∈ Set.range Z.b)
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b)) (hC₂R₀ : X.C₂.R ≤ R₀.R) (hR₀b : ∀ i, R₀.IsAdaptedMonomial (Z.b i))
    (hmono₂ : ∀ f, X.C₂.IsMonomial f → R₀.IsMonomial f)
    (hball : ∀ π, IsInUnitBall (normValuation Ω) R₀.R R₀.x π → ∃ π₁, IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁ ∧
      (∀ (f : R₀.R) (f₁ : Z.R₁.R), (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) = f₁ → π₁ f₁ = π f) ∧
      ∀ c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsOneVariableTranslate X i c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁' ∧
          IsOneVariableTranslate X i c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) π₁ π₁'))
    (hDenB : ∀ B : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) B → (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      R₀.HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range (Fin.append ![Y.u] Z.b))))
    (rf : Fin (1 + Z.m) → ℝ≥0) (hrf : ∀ i, 0 < rf i ∧ rf i ≤ 1) (hGK : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val (Fin.append ![Y.u] Z.b) rf)
    (hLeq : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![Y.u] Z.b)) :
    ∃ A' : FormalFlow (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b),
      A.IsExtensionTo (le_sup_left.trans le_sup_left) (insert Y.u (Set.range Z.b)) A' ∧ A'.IsAffineOver κg ∧
      (A'.Sg : Set Ω) ⊆ R₀.R ∧
      (∃ A₀ : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b) A₀ ∧
        (A₀ : Set Ω) ⊆ (A'.Sg : Set Ω) ∧ R₀.HasMonomialDenominators A₀) ∧
      ∀ zR : R₀.R, (zR : Ω) = zf →
        (∀ π, IsInUnitBall (normValuation Ω) R₀.R R₀.x π → ∀ c : Ω, ‖c‖ < 1 →
          ∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsFlowTranslate k Ω A' zR c (insert Y.u (Set.range Z.b)) π π') ∧
        (‖zf‖₊ < A.cap → ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧
          ∀ π, IsInUnitBall (normValuation Ω) R₀.R R₀.x π → ∀ c : Ω, ‖c‖ = 1 → (∀ s ∈ S, ‖c - s‖ = 1) →
            ¬ ∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsFlowTranslate k Ω A' zR c (insert Y.u (Set.range Z.b)) π π') := by
  classical
  obtain ⟨A₁, hco, hSg₁', hfix, hSgR₁, hA₀₁, hα₁, hβ₁⟩ := FormalFlowExistence.exists_formalFlow_scaledCoeffsIntegral_gaussExtension hB hAxisExt hBA X Y Z i A z hzK hzth0 hAG hlet hDB hzm hzρ hνA hzν b hQ₁ hmemu hmemb A₁₀ hAG₁ hco₁ hSg₁ hfix₁ u'' c'' hc'' hG'' C'' hB'' zf hzth hRA hcap₁ hF hR₁ hRZb hR₁u hR₁b hzfZ R₀ hC₂R₀ hR₀b hmono₂ hball hDenB rf hrf hGK hLeq
  obtain ⟨A', hExt', hSg', hSgR₀, hA₀, hG'⟩ := exists_formalFlow_extension_localSubalgebra_eq hB hAxisExt hBA X Y Z i A z hzK hzth0 hAG hlet hDB hzm hzρ hνA hzν b hQ₁ hmemu hmemb A₁₀ hAG₁ hco₁ hSg₁ hfix₁ u'' c'' hc'' hG'' C'' hB'' zf hzth hRA hcap₁ hF hR₁ hRZb hR₁u hR₁b hzfZ R₀ hC₂R₀ hR₀b hmono₂ hball hDenB rf hrf hGK hLeq
  obtain ⟨B₀, hB₀a, hSgB₀⟩ := hAG
  have hnormZ : ∀ i, ‖Z.b i‖₊ < 1 := fun i => by
    have h := Z.gauss.1 i
    rw [show normValuation _ (Z.b i) = ‖Z.b i‖₊ from rfl] at h
    rw [h]; exact (Z.r_mem i).2
  have hnormu : ‖Y.u‖₊ < 1 := by rw [(MonomialElements.nnnorm_gaussVariable_and_scaledParams Y).1]; exact Y.ru_lt
  have hνne : ((X.νA : adjoinTuple K₀ T) : Ω) ≠ 0 := by
    intro h; rw [h, nnnorm_zero, mul_zero] at hνA; exact zero_ne_one hνA
  have hνinv : ‖((X.νA : adjoinTuple K₀ T) : Ω)‖₊ = X.ρA⁻¹ := eq_inv_of_mul_eq_one_right hνA
  have hzν' : ∃ zν : Desingularization.LogResolution.PushedBall.centerSubring X.C₂, ((zν : adjoinTuple K₀ T) : Ω) * ((X.νA : adjoinTuple K₀ T) : Ω) = ((⟨z, hzK⟩ : adjoinTuple K₀ T) : Ω) := by
    have hn : ‖z / ((X.νA : adjoinTuple K₀ T) : Ω)‖₊ ≤ 1 := by
      rw [nnnorm_div, hνinv, div_eq_mul_inv, inv_inv]; exact hzρ.le
    have hmem : z / ((X.νA : adjoinTuple K₀ T) : Ω) ∈ X.C₂.R := hzν.2.1 hn
    have hK : z / ((X.νA : adjoinTuple K₀ T) : Ω) ∈ adjoinTuple K₀ T := div_mem hzK (X.νA : adjoinTuple K₀ T).2
    exact ⟨⟨⟨_, hK⟩, hmem⟩, div_mul_cancel₀ _ hνne⟩
  have hu₁ : Y.u ∈ Z.R₁.R := hR₁u.2.1 (by rw [show normValuation _ Y.u = ‖Y.u‖₊ from rfl]; exact hnormu.le)
  have hb₁ : ∀ i, Z.b i ∈ Z.R₁.R := fun i =>
    (hR₁b i).2.1 (by rw [show normValuation _ (Z.b i) = ‖Z.b i‖₊ from rfl]; exact (hnormZ i).le)
  obtain ⟨iz, hiz⟩ := hzfZ
  subst hiz
  have hmono₁ : Z.R₁.IsMonomial (Z.b iz) := (hR₁b iz).1
  have hR₀zf : R₀.IsMonomial (Z.b iz) := (hR₀b iz).1
  refine ⟨A', hExt', hG', hSgR₀, hA₀, fun zR hzR => ?_⟩
  exact hBA κg hB X Y Z i A ⟨z, hzK⟩ (fun P s hP hs f hf => hlet P s hP hs f ⟨z, hzK⟩ rfl hf)
    ⟨B₀, hB₀a, hSgB₀, hDB B₀ hB₀a hSgB₀⟩ hzm hzρ hνA hzν' A₁ hco hSg₁' hfix hSgR₁ hA₀₁ hu₁ hb₁ (Z.b iz) ⟨iz, rfl⟩ hzth
    hmono₁ hα₁ hβ₁ R₀ hC₂R₀ hmono₂ hR₀zf hball A' hExt' hSg' hSgR₀ zR hzR

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
