import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.Specializations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricHenselizationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.MonomialDivision
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem specializationMemHenselization_of_henselianFunctionValues (hHenselValues : HenselianFunctionValuesMemHenselization k Ω) : SpecializationMemHenselization (X := X) (Y := Y) := by
  intro Z j hj hB hc hΩ hk A₂ C₂' A₂' hA₂ hC₂ hP c ϑ hϑ
  have hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground
  obtain ⟨S, hS, hRS, hctr⟩ := PrimitiveHenselRoot.exists_subalgebra_coe_eq_localHenselization (ChartHenselizationProperties.chartHenselizationIsLocalIdempotent hw) C₂'
  have hS1 : ∀ f ∈ S, normValuation Ω f ≤ 1 := by
    obtain ⟨S', hS', -, hS'1, -⟩ := ((ChartHenselizationProperties.chartHenselizationIsLocalIdempotent hw) _ C₂').1
    intro f hf; apply hS'1; rw [← SetLike.mem_coe, hS', ← hS]; exact hf
  obtain ⟨hA₂', hR₂', hDen, -, hMv, hνu, -⟩ := hP
  have hA₂S : A₂ ≤ S := fun f hf => hRS (hDen.1 ((le_sup_left : A₂ ≤ A₂ ⊔ _) hf))
  have hC₂S : ∀ f ∈ X.C₂.R, f ∈ S := fun f hf => by
    rw [← SetLike.mem_coe, hC₂] at hf
    exact hctr A₂ hA₂S hf
  have hvS : ∀ i, allVars Z i ∈ S := fun i => hRS (hDen.1 ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) _ ≤ A₂ ⊔ _)
    (Algebra.subset_adjoin ⟨i, rfl⟩)))
  have hνS : ((X.ν₂ : K) : Ω) / Y.u ∈ S := hRS hνu
  let π₂ : chartSubring X.C₂ →+* Ω := K.val.toRingHom.comp (chartSubring X.C₂).subtype
  have hπ₂ : ∀ b : chartSubring X.C₂, π₂ b = ((b : K) : Ω) := fun _ => rfl
  let s : Fin X.e → Ω := fun i => π₂ X.ν₂ * (evalConstantsAtRatio Z j c i / Y.u)
  have hωS : Z.b j / Y.u ∈ S := by
    refine hRS (C₂'.div_mem_ring_of_isMonomial (hMv j.succ) (hMv 0) ?_)
    show normValuation Ω (Z.b j) = normValuation Ω Y.u
    rw [Z.gauss.1 j, hj, normValuation_distinguishedVar]
  have hcS : ∀ i, evalConstantsAtRatio Z j c i ∈ S := fun i => by
    simp only [evalConstantsAtRatio]
    rw [Polynomial.aeval_eq_sum_range]
    refine Subalgebra.sum_mem _ fun n _ => ?_
    rw [Algebra.smul_def]
    refine mul_mem ?_ (pow_mem hωS n)
    exact S.algebraMap_mem (⟨(c i).coeff n, (Valuation.mem_integer_iff _ _).2 (by
      rw [Valuation.comap_apply]; change ‖algebraMap k Ω ((c i).coeff n)‖₊ ≤ 1
      rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hϑ.1 i n)⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))
  have hsS : ∀ i, s i ∈ S := fun i => by
    have : s i = evalConstantsAtRatio Z j c i * (((X.ν₂ : K) : Ω) / Y.u) := by
      simp only [s, hπ₂]; ring
    rw [this]; exact mul_mem (hcS i) hνS
  have hπS : ∀ z, evalPoint π₂ s z ∈ S := fun z =>
    MvPolynomial.eval₂_mem (fun d _ => hC₂S _ (z.coeff d).2) hsS
  have hπI : ∀ z ∈ extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₂) X.e, ‖evalPoint π₂ s z‖ < 1 := by
    intro z hz
    refine Submodule.span_induction (fun q hq => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
    · obtain ⟨r, hr, rfl⟩ := hq
      simp only [evalPoint, MvPolynomial.eval₂Hom_C]
      exact hr
    · simp
    · rw [RingHom.map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
    · rw [smul_eq_mul, map_mul, norm_mul]
      have h1 : ‖evalPoint π₂ s q‖ ≤ 1 := by
        have := hS1 _ (hπS q); exact_mod_cast this
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) hx
  have hC1 : ∀ (b : chartSubring X.C₁) (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) → ϑ f ∈ S := by
    intro b f hf
    have hb' : ((b : K) : Ω) ∈ X.C₂.R := ValuationChart.IsRefinedBy.ring_le (X.h₂ true).le b.2
    let b' : chartSubring X.C₂ := ⟨(b : K), hb'⟩
    have hHF := (X.h₂ true).hf b b' rfl
    have h := (hHenselValues (adjoinParams (adjoinParams K ![Y.u]) Z.b) C₂' (MvPolynomial (Fin X.e) (chartSubring X.C₂))
      (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₂) X.e) (fun π => X.T₂ true π b) (MvPolynomial.C b') (evalPoint π₂ s) hHF
      (fun z => by rw [← hS]; exact hπS z) hπI).1
    rw [hϑ.2.2.1 π₂ hπ₂ b f hf, ← SetLike.mem_coe, hS]; exact h
  let T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := (S.comap (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map ((adjoinParams (adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))
  have hA1T : adjoinVars Z ≤ T := by
    refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
    · have hxK : x ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel.le_restrictScalars Z.hA₁.1 hx
      have hxL : x ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b :=
        (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b) ((le_sup_left : K ≤ adjoinParams K ![Y.u]) hxK)
      have hx1 : x ∈ X.C₁.R := by
        rw [← SetLike.mem_coe, Z.hA₁.2]; exact ⟨x, hx, 1, one_mem _, map_one _, (div_one x).symm⟩
      exact ⟨⟨x, hxL⟩, hC1 ⟨⟨x, hxK⟩, hx1⟩ ⟨x, hxL⟩ rfl, rfl⟩
    · rintro _ ⟨i, rfl⟩
      have hvL : allVars Z i ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b)
            ((le_sup_right : adjoin k _ ≤ adjoinParams K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩))
        · exact (le_sup_right : adjoin k _ ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b) (subset_adjoin k _ ⟨j, rfl⟩)
      refine ⟨⟨allVars Z i, hvL⟩, ?_, rfl⟩
      show ϑ ⟨allVars Z i, hvL⟩ ∈ S
      rw [hϑ.2.2.2 i _ rfl]; exact hvS i
  intro f hf
  obtain ⟨f', hf', hff'⟩ := hA1T hf
  have : f' = f := Subtype.ext hff'
  rw [← hS, SetLike.mem_coe, ← this]; exact hf'

end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
