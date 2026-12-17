import Desingularization.LogResolution.StableChartRefinement.CenterLocalizationAlgHom
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem mem_henselizationOver_of_isPointOfImage (hLH : PointsExtendToHenselization k Ω) (hP1 : ExistsProductChart k Ω) (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y)
    (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1) (hga : IsGaussTuple (normValuation Ω) K.val a 1)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a))
    (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQK : ∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) (hQa_a : ∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q)
    (z : S) : π z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver Y.pushedGround (normValuation Ω) Qa.fieldRange := by
  have hRS : ∀ w ∈ centerSubalgebraSupAdjoin X.C₂ a, w ∈ S := fun w hw => by
    rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X hw
  have hB : ∀ (f : S), (f : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ a → π f ∈ Qa.fieldRange := fun f hf => by
    have := apply_eq_of_isPointOfImage Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ f hf
    exact ⟨_, this.symm⟩
  obtain ⟨C', hC'R, -, hG', -⟩ := hP1 K X.C₂ N a hga
  have hS' : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun w hw => hRS w (by rw [← hC'R]; exact hw)
  refine mem_henselizationOver_of_isCentredPoint hLH C' (hG' _ X.secondChart_isCenterOfFiniteType) (X.isFull_adjoinTuple (fun _ => zero_lt_one) hga) S hle hS' π
    ⟨hπ.1.1, fun i => Fin.elim0 i⟩ _ _ (fun f => hB _ (by rw [← hC'R]; exact f.2)) (fun f hf => ?_) z
  have hK : (f : Ω) ∈ adjoinTuple K ![Y.u] := (le_sup_left : K ≤ _) (X.mem_of_mem_ground _ hf)
  rw [hπ.2.1 ⟨f, hK⟩ _ (mem_centerRing_of_isCenterOfFiniteType X.secondChart_isCenterOfFiniteType _ hf) rfl]
  exact mem_movedGround.2 ⟨⟨f, hK⟩, hf, rfl⟩

theorem exists_norm_le_lt_one_of_isCentredPoint [IsAlgClosed Ω] (hLH : PointsExtendToHenselization k Ω) (hP1 : ExistsProductChart k Ω) (C : ValuationChart (normValuation Ω) K) (hG : C.IsCenterOfFiniteType κg)
    (hF : IsFull (normValuation Ω) K) {M : ℕ} {b : Fin M → Ω} (hgb : IsGaussTuple (normValuation Ω) K.val b 1) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C b)) (π : S →ₐ[k] Ω) (hπ : IsCentredPoint S ![] π) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ z : S, ‖(z : Ω)‖ < 1 → ‖π z‖ ≤ θ := by
  obtain ⟨C', hC'R, -, hG', -⟩ := hP1 K C M b hgb
  have hS' : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun w hw => by
    rw [← SetLike.mem_coe, hS']; exact LocalHenselization.mem_localHenselization (mem_centerRing_of_isCenterOfFiniteType (hG' _ hG)) hw
  obtain ⟨⟨S₀, hS₀, -, h1, -⟩, -⟩ := HahnFieldRefinements.chartHenselizationClosed (k := k) (Ω := Ω) (fun c hc => NNReal.eq (norm_algebraMap_eq_one_of_ne_zero c hc))
    κg _ C' (hG' _ hG)
  refine exists_lt_one_uniform_norm_bound_of_isCentredPoint hLH C' (hG' _ hG) ((isFull_iff_isFull_adjoinTuple ⟨_, hG.choose_spec.1⟩ (fun _ => zero_lt_one) hgb).1 hF) S hle hS'
    (fun z hz => h1 z ?_) π hπ
  rw [← SetLike.mem_coe, hS₀, ← hS']; exact hz

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
