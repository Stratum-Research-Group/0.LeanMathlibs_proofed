import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FormalFlows.FormalFlowTransport
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedInductionDatum

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem FormalFlowExtension.exists_extendsTo_localSubalgebra_eq_centerSubalgebra [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) (hAxisExt : FormalFlowExtendsToGauss k Ω)
    (hBA : NonTightTranslationBallMoves k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N n : ℕ} {a : Fin N → Ω}
    {FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a} {p nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) (adjoinTuple K₀ T)) Ω 1}
    (X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedValuation X) (Z : LaterGaussExtension Y) (i : Fin nA) (A : FormalFlow (adjoinTuple K₀ T)) (z : Ω)
    (hzK : z ∈ adjoinTuple K₀ T) (hzth0 : ‖z‖₊ = A.radius)
    (hlet : ∀ P s, IsOverValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f zz : adjoinTuple K₀ T), (zz : Ω) = z → (f : Ω) ∈ A.Sg →
      HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P zz * s 0) ^ e) ((ℓA i).act P s f))
    (hDB : ∀ B : Subalgebra k Ω, IsAffineModel (normValuation Ω) (adjoinTuple K₀ T) B → (A.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B → X.C₁.HasMonomialDenominatorsOver B)
    (hzm : X.C₂.IsMonomial z) (hzρ : ‖z‖₊ * X.ρA < 1) (hνA : X.ρA * ‖((X.νA : adjoinTuple K₀ T) : Ω)‖₊ = 1)
    (hzν : X.C₂.IsAdaptedMonomial (z / ((X.νA : adjoinTuple K₀ T) : Ω)))
    {K₀' : IntermediateField k Ω} {j₁ m : ℕ} {T₁ : Fin j₁ → Ω} (b : Fin m → Ω) (hQ₁ : Y.Q.fieldRange ≤ adjoinTuple K₀' T₁)
    (hmemu : Y.u ∈ adjoinTuple K₀' T₁) (hmemb : ∀ i, b i ∈ adjoinTuple K₀' T₁) (A₁₀ : FormalFlow (adjoinTuple K₀' T₁))
    (hco₁ : ∀ (f₀ : adjoinTuple K₀ T) (f g : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (f' : adjoinTuple K₀' T₁) (e : ℕ), (f : Ω) = f₀ →
        (g : Ω) = A.coeff e f₀ → (f' : Ω) = Y.Q f → A₁₀.coeff e f' = Y.Q g)
    (hSg₁ : (A₁₀.Sg : Set Ω) = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : adjoinTuple (adjoinTuple K₀ T) ![Y.u] => Y.Q f) ''
        {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k (insert Y.u (Set.range b))))
    (hfix₁ : ∀ f' : adjoinTuple K₀' T₁, ((f' : Ω) = Y.u ∨ (f' : Ω) ∈ Set.range b) → A₁₀.τ f' = PowerSeries.C f')
    {s'' : ℕ} (u'' : Fin s'' → Ω) (c'' : Fin s'' → ℝ≥0) (hc'' : ∀ i, 0 < c'' i ∧ c'' i < 1)
    (hG'' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀' T₁).val u'' c'') (C'' : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀' T₁) u''))
    (hB'' : ∀ B : Subalgebra k Ω, IsAffineModel (normValuation Ω) (adjoinTuple K₀' T₁) B → (A₁₀.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B →
      C''.HasMonomialDenominatorsOver (B ⊔ Algebra.adjoin k (Set.range u'')))
    (zf : Ω) (hzth : ‖zf‖₊ ≤ ‖z‖₊ * X.ρA)
    (hRA : ∀ A'' : FormalFlow (adjoinTuple (adjoinTuple K₀' T₁) u''), A₁₀.ExtendsTo le_sup_left (Set.range u'') A'' →
      ScaledCoeffsInChart A'' C'' zf ∧ (‖zf‖₊ < A₁₀.cap → HasUnitScaledCoeff A'' C'' zf)) (hcap₁ : A₁₀.cap = A.cap)
    (hF : adjoinTuple (adjoinTuple K₀' T₁) u'' = Z.Qb.fieldRange) (hR₁ : Z.R₁ = hF ▸ C'')
    (hRZb : Set.range Z.b = Set.range b ∪ Set.range u'') (hR₁u : Z.R₁.IsAdaptedMonomial Y.u) (hR₁b : ∀ i, Z.R₁.IsAdaptedMonomial (Z.b i))
    (hzfZ : zf ∈ Set.range Z.b)
    (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b)) (hC₂R₀ : X.C₂.R ≤ R₀.R) (hR₀b : ∀ i, R₀.IsAdaptedMonomial (Z.b i))
    (hmono₂ : ∀ f, X.C₂.IsMonomial f → R₀.IsMonomial f)
    (hball : ∀ π, InUnitBall (normValuation Ω) R₀.R R₀.x π → ∃ π₁, InUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁ ∧
      (∀ (f : R₀.R) (f₁ : Z.R₁.R), (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) = f₁ → π₁ f₁ = π f) ∧
      ∀ c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', InUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsOneParameterTranslate X i c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', InUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁' ∧
          IsOneParameterTranslate X i c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) π₁ π₁'))
    (hDenB : ∀ B : Subalgebra k Ω, IsAffineModel (normValuation Ω) (adjoinTuple K₀ T) B → (A.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B →
      R₀.HasMonomialDenominatorsOver (B ⊔ Algebra.adjoin k (Set.range (Fin.append ![Y.u] Z.b))))
    (rf : Fin (1 + Z.m) → ℝ≥0) (hrf : ∀ i, 0 < rf i ∧ rf i ≤ 1) (hGK : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val (Fin.append ![Y.u] Z.b) rf)
    (hLeq : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![Y.u] Z.b)) :
    ∃ A' : FormalFlow (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b),
      A.ExtendsTo (le_sup_left.trans le_sup_left) (insert Y.u (Set.range Z.b)) A' ∧
      (A'.Sg : Set Ω) = localizationAtCenterSubalgebra (normValuation Ω) (A.Sg ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))) ∧
      (A'.Sg : Set Ω) ⊆ R₀.R ∧
      (∃ A₀ : Subalgebra k Ω, IsAffineModel (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b) A₀ ∧
        (A₀ : Set Ω) ⊆ (A'.Sg : Set Ω) ∧ R₀.HasMonomialDenominatorsOver A₀) := by
  classical
  obtain ⟨B₀, hB₀a, hSgB₀⟩ := A.Sg_aff
  obtain ⟨Ap, hExtp, -, -, hSgp, -⟩ := hAxisExt hB (adjoinTuple K₀ T) A (1 + Z.m) (Fin.append ![Y.u] Z.b) rf hrf hGK
  obtain ⟨A', hExt', hSgc⟩ := FormalFlowExtension.exists_extendsTo_of_eq A hLeq.symm le_sup_left (le_sup_left.trans le_sup_left)
    (range_append_singleton Y.u Z.b) Ap hExtp
  have hnormZ : ∀ i, ‖Z.b i‖₊ < 1 := fun i => by
    have h := Z.gauss.1 i
    rw [show normValuation _ (Z.b i) = ‖Z.b i‖₊ from rfl] at h
    rw [h]; exact (Z.r_mem i).2
  have hnormu : ‖Y.u‖₊ < 1 := by rw [(MonomialElements.nnnorm_parameter_and_nnnorm_pushVariables Y).1]; exact Y.ru_lt
  have hnormuf : ∀ i, ‖Fin.append ![Y.u] Z.b i‖₊ ≤ 1 := fun i => by
    refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
    · rw [Fin.append_left]
      have : i0 = 0 := Subsingleton.elim _ _
      subst this; exact hnormu.le
    · rw [Fin.append_right]; exact (hnormZ i1).le
  have hSgB' : (A'.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) (B₀ ⊔ Algebra.adjoin k (Set.range (Fin.append ![Y.u] Z.b))) := by
    rw [hSgc, hSgp]; exact FlowStabilizationCorankSucc.centerSubalgebraSupAdjoin _ B₀ hSgB₀ _
  have hD₀ := hDenB B₀ hB₀a hSgB₀
  have hSgR₀ : (A'.Sg : Set Ω) ⊆ R₀.R := by rw [hSgB']; exact FlowStabilizationCorankZero.localizationAtCenter_subset_localRing R₀ hD₀.1
  refine ⟨A', hExt', by rw [hSgc, hSgp, range_append_singleton], hSgR₀, ?_⟩
  exact ⟨B₀ ⊔ Algebra.adjoin k (Set.range (Fin.append ![Y.u] Z.b)),
    isAffineModel_of_eq hLeq.symm (ChartCast.isAffineModel_adjoinTuple hB hB₀a _ hnormuf),
    fun x hx => by rw [hSgB']; exact FlowStabilizationCorankZero.subset_localizationAtCenter _ hx, hD₀⟩

end PushedInductionDatum
end Desingularization.SemistableReduction.FormalFlows
