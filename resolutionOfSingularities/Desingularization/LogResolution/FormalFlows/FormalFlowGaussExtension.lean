import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FormalFlows.FormalFlowCastChart
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedRefinement

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem FormalFlowExistence.exists_formalFlow_scaledCoeffsIntegral_gaussExtension [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hAxisExt : FlowExtendsToGaussExtension k Ω)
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
    ∃ A₁ : FormalFlow Z.Qb.fieldRange,
      (∀ (f g : adjoinTuple K₀ T) (f' : Z.Qb.fieldRange) (e : ℕ), (g : Ω) = A.coeff e f →
        (f' : Ω) = Y.Q (inclusion le_sup_left f) → A₁.coeff e f' = Y.Q (inclusion le_sup_left g)) ∧
      (A₁.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : adjoinTuple K₀ T => Y.Q (inclusion le_sup_left f)) ''
        {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))) ∧
      (∀ f' : Z.Qb.fieldRange, ((f' : Ω) = Y.u ∨ (f' : Ω) ∈ Set.range Z.b) → A₁.τ f' = PowerSeries.C f') ∧
      (A₁.Sg : Set Ω) ⊆ Z.R₁.R ∧
      (∃ A₀ : Subalgebra k Ω, IsAffineModel Y.pushedGround (normValuation Ω) Z.Qb.fieldRange A₀ ∧ (A₀ : Set Ω) ⊆ A₁.Sg ∧ Z.R₁.HasMonomialDenominators A₀) ∧
      ScaledCoeffsIntegral A₁ Z.R₁ zf ∧ (‖zf‖₊ < A.cap → ExistsScaledCoeffUnit A₁ Z.R₁ zf) := by
  classical
  obtain ⟨A'', hExt'', -, -, hSg'', -⟩ := hAxisExt κg hB (adjoinTuple K₀' T₁) A₁₀ s'' u'' c''
    (fun i => ⟨(hc'' i).1, (hc'' i).2.le⟩) hG''
  obtain ⟨B'', hB''a, hSgB''⟩ := hAG₁
  have hD'' := hB'' B'' hB''a hSgB''
  have hSgA'' : (A''.Sg : Set Ω) = centerLocalization (normValuation Ω) (B'' ⊔ Algebra.adjoin k (Set.range u'')) := by
    rw [hSg'']
    exact StabilizingChartTheoremCorankSucc.centerSubalgebraSupAdjoin _ B'' hSgB'' _
  obtain ⟨A₁, hSgc, -, hcoc, hfixc, hRR, hDen, hαc, hβc⟩ :=
    FormalFlowExistence.exists_formalFlow_of_eq_castChart hF A'' C'' Z.R₁ (hR₁.trans (eqRec_eq_castChart hF C''))
  have hmemF : ∀ f' : Z.Qb.fieldRange, (f' : Ω) ∈ adjoinTuple (adjoinTuple K₀' T₁) u'' := fun f' => by
    rw [hF]
    exact f'.2
  obtain ⟨hα, hβ⟩ := hRA A'' hExt''
  refine ⟨A₁, ?_, ?_, ?_, ?_, ?_, (hαc zf).2 hα, fun h => (hβc zf).2 (hβ (hcap₁ ▸ h))⟩
  · intro f g f' e hg hf'
    rw [hcoc ⟨f', hmemF f'⟩ f' e rfl]
    have hmem₁ : (f' : Ω) ∈ adjoinTuple K₀' T₁ := by
      rw [hf']
      exact hQ₁ ⟨inclusion le_sup_left f, rfl⟩
    have h1 : (⟨f', hmemF f'⟩ : adjoinTuple (adjoinTuple K₀' T₁) u'') = inclusion le_sup_left ⟨(f' : Ω), hmem₁⟩ :=
      Subtype.ext (by rw [IntermediateField.coe_inclusion])
    rw [h1, hExt''.2.1 ⟨(f' : Ω), hmem₁⟩ e]
    exact hco₁ f (inclusion le_sup_left f) (inclusion le_sup_left g) ⟨(f' : Ω), hmem₁⟩ e
      (IntermediateField.coe_inclusion _ _) ((IntermediateField.coe_inclusion _ _).trans hg) hf'
  · obtain ⟨B₀, hB₀a, hSgB₀⟩ := hAG
    have hSgK : ∀ x ∈ (A.Sg : Set Ω), x ∈ adjoinTuple K₀ T := by
      intro x hx
      rw [hSgB₀] at hx
      obtain ⟨g', hg', h', hh', -, rfl⟩ := hx
      have hBK : ∀ y ∈ B₀, y ∈ adjoinTuple K₀ T := fun y hy =>
        (hB₀a.2.2 y).2 ⟨y, hy, 1, B₀.one_mem, (div_one y).symm⟩
      exact div_mem (hBK g' hg') (hBK h' hh')
    have himg : (fun f : adjoinTuple (adjoinTuple K₀ T) ![Y.u] => Y.Q f) '' {f | (f : Ω) ∈ A.Sg} =
        (fun f : adjoinTuple K₀ T => Y.Q (inclusion le_sup_left f)) '' {f | (f : Ω) ∈ A.Sg} :=
      FormalFlowExistence.image_eq_image_inclusion le_sup_left (fun f => Y.Q f) A.Sg hSgK
    have hA₁₀ : A₁₀.Sg = centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : adjoinTuple (adjoinTuple K₀ T) ![Y.u] => Y.Q f) ''
        {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k (insert Y.u (Set.range b))) := SetLike.coe_injective hSg₁
    rw [hSgc, hSg'', hA₁₀, himg]
    exact congrArg SetLike.coe (FormalFlowExistence.centerSubalgebra_sup_adjoin_insert_union _ Y.u (Set.range b) (Set.range u'') (Set.range Z.b) hRZb)
  · intro f' hf'
    apply hfixc ⟨f', hmemF f'⟩ f' rfl
    have hold : ((f' : Ω) = Y.u ∨ (f' : Ω) ∈ Set.range b) →
        A''.τ ⟨f', hmemF f'⟩ = PowerSeries.C (⟨f', hmemF f'⟩ : adjoinTuple (adjoinTuple K₀' T₁) u'') := by
      intro h
      have hmem₁ : (f' : Ω) ∈ adjoinTuple K₀' T₁ := by
        rcases h with h | ⟨i₀, hi₀⟩
        · rw [h]
          exact hmemu
        · rw [← hi₀]
          exact hmemb i₀
      have hf₁ := hfix₁ ⟨(f' : Ω), hmem₁⟩ h
      have h1 : (⟨f', hmemF f'⟩ : adjoinTuple (adjoinTuple K₀' T₁) u'') = inclusion le_sup_left ⟨(f' : Ω), hmem₁⟩ :=
        Subtype.ext (by rw [IntermediateField.coe_inclusion])
      rw [h1, StabilizingChartTheoremCorankSucc.expansion_eq_C_iff]
      intro e
      rw [hExt''.2.1, (StabilizingChartTheoremCorankSucc.expansion_eq_C_iff _ _).1 hf₁ e, IntermediateField.coe_inclusion]
    rcases hf' with h | h
    · exact hold (Or.inl h)
    · rw [hRZb] at h
      rcases h with h | h
      · exact hold (Or.inr h)
      · exact hExt''.2.2 ⟨f', hmemF f'⟩ h
  · rw [hSgc, hSgA'', hRR]
    exact StabilizingChartTheoremCorankZero.centerLocalization_subset_centerRing C'' hD''.1
  · refine ⟨B'' ⊔ Algebra.adjoin k (Set.range u''), isAffineModel_of_eq hF (ChartCast.adjoinTuple_sup_adjoin_of_nnnorm_le_one hB hB''a u'' fun i => ?_),
      fun x hx => ?_, (hDen _).2 hD''⟩
    · have h := hG''.1 i
      rw [show normValuation _ (u'' i) = ‖u'' i‖₊ from rfl] at h
      rw [h]
      exact (hc'' i).2.le
    · rw [hSgc]
      show x ∈ (A''.Sg : Set Ω)
      rw [hSgA'']
      exact StabilizingChartTheoremCorankZero.subset_centerLocalization _ hx

end PushedRefinement
end Desingularization.LogResolution.PushedBall
