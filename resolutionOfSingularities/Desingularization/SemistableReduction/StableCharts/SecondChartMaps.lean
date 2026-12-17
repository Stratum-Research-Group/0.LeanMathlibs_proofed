import Desingularization.SemistableReduction.StableCharts.SecondChartUnitBallPoints
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement Desingularization.SemistableReduction.FormalFlows.ToricRefinementExistence
namespace TowerExtensions
namespace UnitBallLifting
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def secondChartToBase (X : ChartTowerData p K a FF ℓA) : X.C₂.R →ₐ[k] K where
  toFun f := ⟨f, mem_of_mem_localRing X.C₂ f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def secondChartToFirst (Z : LaterGaussExtension Y) : X.C₂.R →ₐ[k] productChartRing Z.R₁ a :=
  ((Y.Q.comp (IntermediateField.inclusion le_sup_left)).comp (secondChartToBase X)).codRestrict (productChartRing Z.R₁ a)
    (fun f => chart_le_productChartRing Z (embedding_mem_chart_of_mem_thirdChart Z _ (secondChart_subset_thirdChart X f.2)))

theorem coe_secondChartToFirst (Z : LaterGaussExtension Y) (f : X.C₂.R) :
    ((secondChartToFirst Z f : productChartRing Z.R₁ a) : Ω) = Y.Q (inclusion le_sup_left (⟨f, mem_of_mem_localRing X.C₂ f.2⟩ : K)) := rfl

theorem exists_isCentredPoint_secondChart_of_isGaussTuple (Z : LaterGaussExtension Y) [CompleteSpace Ω] [IsAlgClosed Ω]
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (ρ : productChartRing Z.R₁ a →ₐ[k] Ω) (hρ : InUnitBallOf Z.R₁.x (productChartRing Z.R₁ a).val ρ) :
    ∃ ph : productChartRing X.C₂ a →ₐ[k] Ω, IsCentredPoint (productChartRing X.C₂ a) X.C₂.x ph ∧ (∀ i (f : productChartRing X.C₂ a), (f : Ω) = a i → ph f = a i) ∧
      ∀ (b : chartSubring X.C₂) (f₁ : productChartRing Z.R₁ a), (f₁ : Ω) = Y.Q (inclusion le_sup_left (b : K)) →
        restrictToChartRing X.C₂ (secondChart_le_productChartRing X) ph b = ρ f₁ := by
  let φ : X.C₂.R →ₐ[k] Ω := ρ.comp (secondChartToFirst Z)
  have hρ1 : ∀ f : productChartRing Z.R₁ a, ‖ρ f - f‖ < 1 := fun f => by simpa using hρ.1 f
  have hφ : ∀ f : X.C₂.R, ‖φ f - f‖ < 1 := fun f => by
    have h1 := hρ1 (secondChartToFirst Z f)
    have h2 := norm_embedding_sub_lt_one (Y := Y) (⟨⟨f, mem_of_mem_localRing X.C₂ f.2⟩, secondChart_subset_thirdChart X f.2⟩ : chartSubring X.C₃)
    rw [coe_secondChartToFirst] at h1
    have e : φ f - f = (ρ (secondChartToFirst Z f) - Y.Q (inclusion le_sup_left (⟨f, mem_of_mem_localRing X.C₂ f.2⟩ : K))) +
        (Y.Q (inclusion le_sup_left (⟨f, mem_of_mem_localRing X.C₂ f.2⟩ : K)) - f) := by
      rw [AlgHom.comp_apply]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  obtain ⟨ph, hP, hnear⟩ := exists_algHom_extend_evalMapped (mem_adjoinTuple_of_mem_secondChart Z) (norm_le_one_of_mem_localRing X.C₂) hGa φ hφ
  have hphB : ∀ (f : productChartRing X.C₂ a) (g : X.C₂.R), (f : Ω) = g → ph f = ρ (secondChartToFirst Z g) := fun f g hf => by
    rw [apply_eq_algHom_of_coe_eq φ ph hP f g hf, AlgHom.comp_apply]
  refine ⟨ph, isCentredPoint_of_norm_sub_lt_one (norm_eq_one_of_isGaussTuple_adjoinTuple Z hGa) ph hnear (fun i f hf => ?_), fun i f hf => apply_eq_tuple_of_coe_eq φ ph hP f i hf,
    fun b f₁ hf₁ => ?_⟩
  · have hxR : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
    rw [hphB f ⟨_, hxR⟩ hf]
    let bK : K := ⟨X.C₂.x i, mem_of_mem_localRing X.C₂ hxR⟩
    obtain ⟨f', hf', hq⟩ := exists_extendedEmbedding_eq_embedding Z bK
    have hab := Z.above f' (by rw [hf']; exact secondChart_subset_thirdChart X hxR)
    have hmono : Z.R₁.IsMonomial (Y.Q (inclusion le_sup_left bK)) := by
      rw [← hq]; exact hab.2.2 (by rw [hf']; exact (X.h₃ true).le.2 i)
    have hmem : Y.Q (inclusion le_sup_left bK) ∈ Z.R₁.R := by rw [← hq]; exact hab.1
    have hx : ∀ j, ‖ρ ⟨Z.R₁.x j, chart_le_productChartRing Z (Z.R₁.x_mem j).1⟩ - Z.R₁.x j‖ < ‖Z.R₁.x j‖ := fun j => by
      have := hρ.2 j ⟨Z.R₁.x j, chart_le_productChartRing Z (Z.R₁.x_mem j).1⟩ rfl
      simpa using this
    have hm := norm_apply_monomial_eq Z.R₁ (productChartRing Z.R₁ a) (chart_le_productChartRing Z) ρ hρ1 hx hmono hmem
    have hqm := norm_embedding_eq_of_isMonomial (Y := Y) (⟨bK, secondChart_subset_thirdChart X hxR⟩ : chartSubring X.C₃) ((X.h₃ true).le.2 i)
    exact hm.trans hqm
  · show ph ⟨((b : K) : Ω), secondChart_le_productChartRing X (coe_chartSubring_mem_localRing b)⟩ = ρ f₁
    rw [hphB _ ⟨_, coe_chartSubring_mem_localRing b⟩ rfl]
    exact congrArg ρ (Subtype.ext (by rw [coe_secondChartToFirst, hf₁]))

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
