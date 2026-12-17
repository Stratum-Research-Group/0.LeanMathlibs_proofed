import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FormalFlows.FormalFlowScaledCoeffs
import Desingularization.SemistableReduction.FormalFlows.LocalSubalgebraExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedInductionDatum

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_extendsTo_laterGaussExtension_unitBall_moves [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) (hAxisExt : FormalFlowExtendsToGauss k Ω)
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
      (A'.Sg : Set Ω) ⊆ R₀.R ∧
      (∃ A₀ : Subalgebra k Ω, IsAffineModel (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b) A₀ ∧
        (A₀ : Set Ω) ⊆ (A'.Sg : Set Ω) ∧ R₀.HasMonomialDenominatorsOver A₀) ∧
      ∀ zR : R₀.R, (zR : Ω) = zf →
        (∀ π, InUnitBall (normValuation Ω) R₀.R R₀.x π → ∀ c : Ω, ‖c‖ < 1 →
          ∃ π', InUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsFlowTranslate k Ω A' zR c (insert Y.u (Set.range Z.b)) π π') ∧
        (‖zf‖₊ < A.cap → ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧
          ∀ π, InUnitBall (normValuation Ω) R₀.R R₀.x π → ∀ c : Ω, ‖c‖ = 1 → (∀ s ∈ S, ‖c - s‖ = 1) →
            ¬ ∃ π', InUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsFlowTranslate k Ω A' zR c (insert Y.u (Set.range Z.b)) π π') := by
  classical
  obtain ⟨A₁, hco, hSg₁', hfix, hSgR₁, hA₀₁, hα₁, hβ₁⟩ := FormalFlowExtension.exists_formalFlow_fieldRange_scaledCoeffsInChart hB hAxisExt hBA X Y Z i A z hzK hzth0 hlet hDB hzm hzρ hνA hzν b hQ₁ hmemu hmemb A₁₀ hco₁ hSg₁ hfix₁ u'' c'' hc'' hG'' C'' hB'' zf hzth hRA hcap₁ hF hR₁ hRZb hR₁u hR₁b hzfZ R₀ hC₂R₀ hR₀b hmono₂ hball hDenB rf hrf hGK hLeq
  obtain ⟨A', hExt', hSg', hSgR₀, hA₀⟩ := FormalFlowExtension.exists_extendsTo_localSubalgebra_eq_centerSubalgebra hB hAxisExt hBA X Y Z i A z hzK hzth0 hlet hDB hzm hzρ hνA hzν b hQ₁ hmemu hmemb A₁₀ hco₁ hSg₁ hfix₁ u'' c'' hc'' hG'' C'' hB'' zf hzth hRA hcap₁ hF hR₁ hRZb hR₁u hR₁b hzfZ R₀ hC₂R₀ hR₀b hmono₂ hball hDenB rf hrf hGK hLeq
  obtain ⟨B₀, hB₀a, hSgB₀⟩ := A.Sg_aff
  have hnormZ : ∀ i, ‖Z.b i‖₊ < 1 := fun i => by
    have h := Z.gauss.1 i
    rw [show normValuation _ (Z.b i) = ‖Z.b i‖₊ from rfl] at h
    rw [h]; exact (Z.r_mem i).2
  have hnormu : ‖Y.u‖₊ < 1 := by rw [(MonomialElements.nnnorm_parameter_and_nnnorm_pushVariables Y).1]; exact Y.ru_lt
  have hνne : ((X.νA : adjoinTuple K₀ T) : Ω) ≠ 0 := by
    intro h; rw [h, nnnorm_zero, mul_zero] at hνA; exact zero_ne_one hνA
  have hνinv : ‖((X.νA : adjoinTuple K₀ T) : Ω)‖₊ = X.ρA⁻¹ := eq_inv_of_mul_eq_one_right hνA
  have hzν' : ∃ zν : chartSubring X.C₂, ((zν : adjoinTuple K₀ T) : Ω) * ((X.νA : adjoinTuple K₀ T) : Ω) = ((⟨z, hzK⟩ : adjoinTuple K₀ T) : Ω) := by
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
  refine ⟨A', hExt', hSgR₀, hA₀, fun zR hzR => ?_⟩
  exact hBA hB X Y Z i A ⟨z, hzK⟩ (fun P s hP hs f hf => hlet P s hP hs f ⟨z, hzK⟩ rfl hf)
    ⟨B₀, hB₀a, hSgB₀, hDB B₀ hB₀a hSgB₀⟩ hzm hzρ hνA hzν' A₁ hco hSg₁' hfix hSgR₁ hA₀₁ hu₁ hb₁ (Z.b iz) ⟨iz, rfl⟩ hzth
    hmono₁ hα₁ hβ₁ R₀ hC₂R₀ hmono₂ hR₀zf hball A' hExt' hSg' hSgR₀ zR hzR

end PushedInductionDatum
end Desingularization.SemistableReduction.FormalFlows
