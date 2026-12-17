import Desingularization.LogResolution.StableChartRefinement.SpecializationCharts
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.GroundSubfieldInCharts
import Desingularization.LogResolution.AdjoinedVariables.MonomialDivMem
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem mapsIntoHenselizationOfProductChart_of_henselianFunctionValues (hHenselValues : HenselianFunctionValuesMemHenselization k Ω) : MapsIntoHenselizationOfProductChart (X := X) (Y := Y) := by
  intro Z j hj hB hc hΩ hk A₂ C₂' A₂' hA₂ hC₂ hP c ϑ hϑ
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc0 => by
    ext; simpa using hB.triv c hc0
  have hG2 : C₂'.IsCenterOfFiniteType κg := ⟨A₂', hP.1, hP.2.1⟩
  obtain ⟨S, hS, hRS, hctr⟩ := HenselizationDescent.exists_subalgebra_eq_localHenselization (HahnFieldRefinements.chartHenselizationClosed hw) C₂' hG2
  have hS1 : ∀ f ∈ S, normValuation Ω f ≤ 1 := by
    obtain ⟨S', hS', -, hS'1, -⟩ := ((HahnFieldRefinements.chartHenselizationClosed hw) κg _ C₂' hG2).1
    intro f hf; apply hS'1; rw [← SetLike.mem_coe, hS', ← hS]; exact hf
  obtain ⟨hA₂', hR₂', hDen, -, hMv, hνu, -⟩ := hP
  have hA₂S : A₂ ≤ S := fun f hf => hRS (hDen.1 ((le_sup_left : A₂ ≤ A₂ ⊔ _) hf))
  have hC₂S : ∀ f ∈ X.C₂.R, f ∈ S := fun f hf => by
    rw [← SetLike.mem_coe, hC₂] at hf
    exact hctr A₂ hA₂S hf
  have hvS : ∀ i, allGaussVars Z i ∈ S := fun i => hRS (hDen.1 ((le_sup_right : Algebra.adjoin k _ ≤ A₂ ⊔ _)
    (Algebra.subset_adjoin ⟨i, rfl⟩)))
  have hνS : ((X.ν₂ : K) : Ω) / Y.u ∈ S := hRS hνu
  let π₂ : centerSubring X.C₂ →+* Ω := K.val.toRingHom.comp (centerSubring X.C₂).subtype
  have hπ₂ : ∀ b : centerSubring X.C₂, π₂ b = ((b : K) : Ω) := fun _ => rfl
  let s : Fin X.e → Ω := fun i => π₂ X.ν₂ * (constantsAtRatio Z j c i / Y.u)
  have hωS : Z.b j / Y.u ∈ S := by
    refine hRS (C₂'.div_mem_of_isMonomial (hMv j.succ) (hMv 0) ?_)
    show normValuation Ω (Z.b j) = normValuation Ω Y.u
    rw [Z.gauss.1 j, hj, normValuation_gaussVariable]
  have hcS : ∀ i, constantsAtRatio Z j c i ∈ S := fun i => by
    simp only [constantsAtRatio]
    rw [show Z.b j / Y.u = ((⟨Z.b j / Y.u, hωS⟩ : S) : Ω) from rfl, ← Polynomial.aeval_subalgebra_coe]
    exact SetLike.coe_mem _
  have hsS : ∀ i, s i ∈ S := fun i => by
    have : s i = constantsAtRatio Z j c i * (((X.ν₂ : K) : Ω) / Y.u) := by
      simp only [s, hπ₂]; ring
    rw [this]; exact mul_mem (hcS i) hνS
  have hπS : ∀ z, Desingularization.HenselianFunctions.evalPoint π₂ s z ∈ S := fun z =>
    MvPolynomial.eval₂_mem (fun d _ => hC₂S _ (z.coeff d).2) hsS
  have hπI : ∀ z ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) X.e, ‖Desingularization.HenselianFunctions.evalPoint π₂ s z‖ < 1 := by
    intro z hz
    refine Submodule.span_induction (fun q hq => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
    · obtain ⟨r, hr, rfl⟩ := hq
      simp only [Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]
      exact hr
    · simp
    · rw [RingHom.map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
    · rw [smul_eq_mul, map_mul, norm_mul]
      have h1 : ‖Desingularization.HenselianFunctions.evalPoint π₂ s q‖ ≤ 1 := by
        have := hS1 _ (hπS q); exact_mod_cast this
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) hx
  have hC1 : ∀ (b : centerSubring X.C₁) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) → ϑ f ∈ S := by
    intro b f hf
    have hb' : ((b : K) : Ω) ∈ X.C₂.R := ValuationChart.IsDominatedBy.centerRing_le (X.h₂ true).le b.2
    let b' : centerSubring X.C₂ := ⟨(b : K), hb'⟩
    have hHF := GroundSubfield.isPresentedFunctionWithResidue_secondChart X true b b' rfl
    have h := (hHenselValues κg (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) C₂' hG2 (MvPolynomial (Fin X.e) (centerSubring X.C₂)) _
      (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) X.e) (fun π => X.T₂ true π b) (MvPolynomial.C b') (Desingularization.HenselianFunctions.evalPoint π₂ s) hHF
      (fun z => by rw [← hS]; exact hπS z) hπI (GroundSubfield.exists_surjective_near_evalPoint (GroundSubfield.groundComapSubfield_le_centerSubring_secondChart X) π₂ s κg (fun _ hc => hc)
        fun z hz => ⟨⟨⟨z, X.mem_of_mem_ground z hz⟩, GroundSubfield.groundComapSubfield_le_centerSubring_secondChart X hz⟩, hz, rfl⟩)).1
    rw [hϑ.1 π₂ hπ₂ b f hf, ← SetLike.mem_coe, hS]; exact h
  let T : Subalgebra k Ω := (S.comap ϑ).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val
  have hA1T : adjoinVars Z ≤ T := by
    refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
    · have hxK : x ∈ K := Desingularization.LogResolution.LocalMonomialization.IsAffineModel.le_toSubalgebra Z.hA₁.1 hx
      have hxL : x ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
        (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) hxK)
      have hx1 : x ∈ X.C₁.R := by
        rw [← SetLike.mem_coe, Z.hA₁.2]; exact ⟨x, hx, 1, one_mem _, map_one _, (div_one x).symm⟩
      exact ⟨⟨x, hxL⟩, hC1 ⟨⟨x, hxK⟩, hx1⟩ ⟨x, hxL⟩ rfl, rfl⟩
    · rintro _ ⟨i, rfl⟩
      have hvL : allGaussVars Z i ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
            ((le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩))
        · exact (le_sup_right : adjoin k _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (subset_adjoin k _ ⟨j, rfl⟩)
      refine ⟨⟨allGaussVars Z i, hvL⟩, ?_, rfl⟩
      show ϑ ⟨allGaussVars Z i, hvL⟩ ∈ S
      rw [hϑ.2 i _ rfl]; exact hvS i
  intro f hf
  obtain ⟨f', hf', hff'⟩ := hA1T hf
  have : f' = f := Subtype.ext hff'
  rw [← hS, SetLike.mem_coe, ← this]; exact hf'

end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
