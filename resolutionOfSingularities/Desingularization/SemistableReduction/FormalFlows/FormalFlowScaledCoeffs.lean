import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FormalFlows.FormalFlowTransport
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedInductionDatum

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem FormalFlowExtension.exists_formalFlow_fieldRange_scaledCoeffsInChart [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) (hAxisExt : FormalFlowExtendsToGauss k Ω)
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
    ∃ A₁ : FormalFlow Z.Qb.fieldRange,
      (∀ (f g : adjoinTuple K₀ T) (f' : Z.Qb.fieldRange) (e : ℕ), (g : Ω) = A.coeff e f →
        (f' : Ω) = Y.Q (inclusion le_sup_left f) → A₁.coeff e f' = Y.Q (inclusion le_sup_left g)) ∧
      (A₁.Sg : Set Ω) = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : adjoinTuple K₀ T => Y.Q (inclusion le_sup_left f)) ''
        {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))) ∧
      (∀ f' : Z.Qb.fieldRange, ((f' : Ω) = Y.u ∨ (f' : Ω) ∈ Set.range Z.b) → A₁.τ f' = PowerSeries.C f') ∧
      (A₁.Sg : Set Ω) ⊆ Z.R₁.R ∧
      (∃ A₀ : Subalgebra k Ω, IsAffineModel (normValuation Ω) Z.Qb.fieldRange A₀ ∧ (A₀ : Set Ω) ⊆ A₁.Sg ∧ Z.R₁.HasMonomialDenominatorsOver A₀) ∧
      ScaledCoeffsInChart A₁ Z.R₁ zf ∧ (‖zf‖₊ < A.cap → HasUnitScaledCoeff A₁ Z.R₁ zf) := by
  classical
  obtain ⟨A'', hExt'', -, -, hSg'', -⟩ := hAxisExt hB (adjoinTuple K₀' T₁) A₁₀ s'' u'' c''
    (fun i => ⟨(hc'' i).1, (hc'' i).2.le⟩) hG''
  obtain ⟨B'', hB''a, hSgB''⟩ := A₁₀.Sg_aff
  have hD'' := hB'' B'' hB''a hSgB''
  have hSgA'' : (A''.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) (B'' ⊔ Algebra.adjoin k (Set.range u'')) := by
    rw [hSg'']; exact FlowStabilizationCorankSucc.centerSubalgebraSupAdjoin _ B'' hSgB'' _
  obtain ⟨A₁, hSgc, -, hcoc, hfixc, hRR, hDen, hαc, hβc⟩ :=
    FormalFlowExtension.exists_formalFlow_cast_of_eq hF A'' C'' Z.R₁ (hR₁.trans (eqRec_eq_castChart hF C''))
  have hmemF : ∀ f' : Z.Qb.fieldRange, (f' : Ω) ∈ adjoinTuple (adjoinTuple K₀' T₁) u'' := fun f' => by rw [hF]; exact f'.2
  obtain ⟨hα, hβ⟩ := hRA A'' hExt''
  refine ⟨A₁, ?_, ?_, ?_, ?_, ?_, (hαc zf).2 hα, fun h => (hβc zf).2 (hβ (hcap₁ ▸ h))⟩
  · intro f g f' e hg hf'
    rw [hcoc ⟨f', hmemF f'⟩ f' e rfl]
    have hmem₁ : (f' : Ω) ∈ adjoinTuple K₀' T₁ := by rw [hf']; exact hQ₁ ⟨inclusion le_sup_left f, rfl⟩
    have h1 : (⟨f', hmemF f'⟩ : adjoinTuple (adjoinTuple K₀' T₁) u'') = inclusion le_sup_left ⟨(f' : Ω), hmem₁⟩ :=
      Subtype.ext (by rw [IntermediateField.coe_inclusion])
    rw [h1, hExt''.2.1 ⟨(f' : Ω), hmem₁⟩ e]
    exact hco₁ f (inclusion le_sup_left f) (inclusion le_sup_left g) ⟨(f' : Ω), hmem₁⟩ e
      (IntermediateField.coe_inclusion _ _) ((IntermediateField.coe_inclusion _ _).trans hg) hf'
  · obtain ⟨B₀, hB₀a, hSgB₀⟩ := A.Sg_aff
    have hSgK : ∀ x ∈ (A.Sg : Set Ω), x ∈ adjoinTuple K₀ T := by
      intro x hx
      rw [hSgB₀] at hx
      obtain ⟨g', hg', h', hh', -, rfl⟩ := hx
      have hBK : ∀ y ∈ B₀, y ∈ adjoinTuple K₀ T := fun y hy => (hB₀a.2.2 y).2 ⟨y, hy, 1, B₀.one_mem, (div_one y).symm⟩
      exact div_mem (hBK g' hg') (hBK h' hh')
    have himg : (fun f : adjoinTuple (adjoinTuple K₀ T) ![Y.u] => Y.Q f) '' {f | (f : Ω) ∈ A.Sg} =
        (fun f : adjoinTuple K₀ T => Y.Q (inclusion le_sup_left f)) '' {f | (f : Ω) ∈ A.Sg} :=
      FormalFlowExtension.image_eq_image_inclusion le_sup_left (fun f => Y.Q f) A.Sg hSgK
    have hA₁₀ : A₁₀.Sg = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : adjoinTuple (adjoinTuple K₀ T) ![Y.u] => Y.Q f) ''
        {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k (insert Y.u (Set.range b))) := SetLike.coe_injective hSg₁
    rw [hSgc, hSg'', hA₁₀, himg]
    exact congrArg SetLike.coe (FormalFlowExtension.centerSubalgebra_centerSubalgebra_sup_adjoin_eq _ Y.u (Set.range b) (Set.range u'') (Set.range Z.b) hRZb)
  · intro f' hf'
    apply hfixc ⟨f', hmemF f'⟩ f' rfl
    have hold : ((f' : Ω) = Y.u ∨ (f' : Ω) ∈ Set.range b) →
        A''.τ ⟨f', hmemF f'⟩ = PowerSeries.C (⟨f', hmemF f'⟩ : adjoinTuple (adjoinTuple K₀' T₁) u'') := by
      intro h
      have hmem₁ : (f' : Ω) ∈ adjoinTuple K₀' T₁ := by
        rcases h with h | ⟨i₀, hi₀⟩
        · rw [h]; exact hmemu
        · rw [← hi₀]; exact hmemb i₀
      have hf₁ := hfix₁ ⟨(f' : Ω), hmem₁⟩ h
      have h1 : (⟨f', hmemF f'⟩ : adjoinTuple (adjoinTuple K₀' T₁) u'') = inclusion le_sup_left ⟨(f' : Ω), hmem₁⟩ :=
        Subtype.ext (by rw [IntermediateField.coe_inclusion])
      rw [h1, FlowStabilizationCorankSucc.toPowerSeries_eq_C_iff]
      intro e
      rw [hExt''.2.1, (FlowStabilizationCorankSucc.toPowerSeries_eq_C_iff _ _).1 hf₁ e, IntermediateField.coe_inclusion]
    rcases hf' with h | h
    · exact hold (Or.inl h)
    · rw [hRZb] at h
      rcases h with h | h
      · exact hold (Or.inr h)
      · exact hExt''.2.2 ⟨f', hmemF f'⟩ h
  · rw [hSgc, hSgA'', hRR]; exact FlowStabilizationCorankZero.localizationAtCenter_subset_localRing C'' hD''.1
  · refine ⟨B'' ⊔ Algebra.adjoin k (Set.range u''), isAffineModel_of_eq hF (ChartCast.isAffineModel_adjoinTuple hB hB''a u'' fun i => ?_),
      fun x hx => ?_, (hDen _).2 hD''⟩
    · have h := hG''.1 i
      rw [show normValuation _ (u'' i) = ‖u'' i‖₊ from rfl] at h
      rw [h]; exact (hc'' i).2.le
    · rw [hSgc]
      show x ∈ (A''.Sg : Set Ω)
      rw [hSgA'']; exact FlowStabilizationCorankZero.subset_localizationAtCenter _ hx

end PushedInductionDatum
end Desingularization.SemistableReduction.FormalFlows
