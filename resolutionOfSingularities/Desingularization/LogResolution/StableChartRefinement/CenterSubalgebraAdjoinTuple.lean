import Desingularization.LogResolution.StableChartRefinement.ImageOnBase
import Desingularization.LogResolution.StableChartRefinement.CompatibleFamilyCriterion
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.ChartTower
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem secondChart_sup_adjoin_le_adjoinTuple (X : ChartTower p K a FF ℓA) : X.C₂.R ⊔ Algebra.adjoin k (range a) ≤ (adjoinTuple K a).toSubalgebra :=
  sup_le (fun f hf => (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_centerRing X.C₂ hf))
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact apply_mem_adjoinTuple i))

theorem centerSubalgebraAdjoin_le_adjoinTuple (X : ChartTower p K a FF ℓA) : centerSubalgebraSupAdjoin X.C₂ a ≤ (adjoinTuple K a).toSubalgebra := by
  rintro _ ⟨g, hg, h, hh, -, rfl⟩
  exact (adjoinTuple K a).div_mem (secondChart_sup_adjoin_le_adjoinTuple X hg) (secondChart_sup_adjoin_le_adjoinTuple X hh)

theorem mem_centerSubalgebraAdjoin_of_mem_ground {C : ValuationChart (normValuation Ω) K} (hG : C.IsCenterOfFiniteType κg) {M : ℕ} (b : Fin M → Ω) : ∀ c ∈ κg, c ∈ centerSubalgebraSupAdjoin C b :=
  fun c hc => le_centerSubalgebra _ ((le_sup_left : C.R ≤ _) (mem_centerRing_of_isCenterOfFiniteType hG c hc))

theorem mem_localHenselization_of_mem_centerSubalgebraAdjoin [Desingularization.LogResolution.IsPerfectPrimeField k] (X : ChartTower p K a FF ℓA) {M : ℕ} {b : Fin M → Ω} {z : Ω} (hz : z ∈ centerSubalgebraSupAdjoin X.C₂ b) :
    z ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ b) := LocalHenselization.mem_localHenselization (mem_centerSubalgebraAdjoin_of_mem_ground X.secondChart_isCenterOfFiniteType b) hz

theorem norm_eq_one_of_normValuation_eq_one {h : Ω} (h1 : normValuation Ω h = 1) : ‖h‖ = 1 := by
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
  simpa [normValuation, NormedField.valuation_apply] using this

theorem isCenteredPoint_comp_inclusion (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q) :
    IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) ![] (Qa.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X))) := by
  refine ⟨fun f => ?_, fun i => Fin.elim0 i⟩
  obtain ⟨g, hg, h, hh, h1, hf⟩ := f.2
  have hgA := secondChart_sup_adjoin_le_adjoinTuple X hg
  have hhA := secondChart_sup_adjoin_le_adjoinTuple X hh
  have e : (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X) f : adjoinTuple K a) = (⟨g, hgA⟩ : adjoinTuple K a) / (⟨h, hhA⟩ : adjoinTuple K a) :=
    Subtype.ext (by
      simp only [Subalgebra.coe_inclusion]; rw [hf]; rfl)
  have Ng := norm_algHom_of_mem_secondChart_sup_adjoin Y hY hg1 hga Qa hQa ⟨g, hgA⟩ hg
  have Nh := norm_algHom_of_mem_secondChart_sup_adjoin Y hY hg1 hga Qa hQa ⟨h, hhA⟩ hh
  have hh1 : ‖h‖ = 1 := norm_eq_one_of_normValuation_eq_one h1
  have hQh : ‖Qa ⟨h, hhA⟩‖ = 1 := Nh.2.2 hh1
  simp only [AlgHom.comp_apply, e, map_div₀, norm_div, hQh, div_one]
  refine ⟨Ng.1, fun hlt => Ng.2.1 ?_⟩
  have : ‖(f : Ω)‖ = ‖g‖ := by rw [hf, norm_div, hh1, div_one]
  rw [← this]; exact hlt

theorem norm_imageOnBase_monomialCoords (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (i : Fin X.C₂.r) (f : K) (hf : (f : Ω) = X.C₂.x i) :
    ‖imageOnBase Y f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, he, he1, m, hm⟩ := (X.h₃ true).le.2 i
  have heK : e ∈ K := mem_of_mem_centerRing X.C₃ he
  have hxK : ∀ l, X.C₃.x l ∈ K := fun l => mem_of_mem_centerRing X.C₃ (X.C₃.x_mem l).1
  have hfe : f = ⟨e, heK⟩ * ∏ l, (⟨X.C₃.x l, hxK l⟩ : K) ^ m l := Subtype.ext (by
    rw [hf, hm]; push_cast; rfl)
  have hQe : ‖imageOnBase Y ⟨e, heK⟩‖ = 1 := by
    have h1 : ‖e‖ = 1 := norm_eq_one_of_normValuation_eq_one he1
    have := (norm_imageOnBase_of_mem_thirdChart Y hY ⟨e, heK⟩ he).2.2
    rw [← h1]; exact norm_eq_of_norm_sub_lt (by rw [h1]; exact this)
  have hQx : ∀ l, ‖imageOnBase Y ⟨X.C₃.x l, hxK l⟩‖ = ‖X.C₃.x l‖ := fun l =>
    hY.2.1 l (IntermediateField.inclusion le_sup_left ⟨X.C₃.x l, hxK l⟩) rfl
  rw [hfe, map_mul, map_prod, norm_mul, norm_prod, hQe, one_mul]
  simp only [map_zpow₀, norm_zpow, hQx]
  rw [show ((⟨e, heK⟩ * ∏ l, (⟨X.C₃.x l, hxK l⟩ : K) ^ m l : K) : Ω) = e * ∏ l, X.C₃.x l ^ m l by
    push_cast; rfl]
  rw [norm_mul, norm_eq_one_of_normValuation_eq_one he1, one_mul, norm_prod]
  simp only [norm_zpow]

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
