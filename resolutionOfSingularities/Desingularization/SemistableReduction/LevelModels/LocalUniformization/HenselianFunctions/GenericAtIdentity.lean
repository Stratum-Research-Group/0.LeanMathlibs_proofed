import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinedField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem norm_coeff_le_norm_eval₂_of_isGaussTuple {A : Type*} [CommRing A] (F : IntermediateField k Ω) (φ : A →+* Ω)
    (hφ : ∀ x, φ x ∈ F) {e : ℕ} {s : Fin e → Ω} (hG : IsGaussTuple (normValuation Ω) F.val s 1)
    (q : MvPolynomial (Fin e) A) (d : Fin e →₀ ℕ) : ‖φ (q.coeff d)‖ ≤ ‖eval₂ φ s q‖ := by
  let ψ : A →+* F := φ.codRestrict F hφ
  have hψ : (F.val : F →+* Ω).comp ψ = φ := RingHom.ext fun x => rfl
  have h := hG.2 (MvPolynomial.map ψ q) d
  rw [coeff_map, eval₂_map, hψ] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  have h' : ‖φ (q.coeff d)‖₊ ≤ ‖eval₂ φ s q‖₊ := h
  exact_mod_cast h'

theorem mem_adjoinParams_of_mem_productChartRing (C : ValuationChart (normValuation Ω) K) : ∀ f ∈ productChartRing C a, f ∈ adjoinParams K a := by
  have hB : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ (adjoinParams K a).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := by
    refine sup_le (fun f hf => (le_sup_left : K ≤ adjoinParams K a) (mem_of_mem_valuationChart_ring C f hf)) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self K a i
  rintro f ⟨g, hg, h, hh, -, rfl⟩
  exact div_mem (hB hg) (hB hh)

theorem variables_mem_adjoinedField (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : BallDynamics.allVars Z i ∈ adjoinedField Z := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have : Y.u ∈ adjoinParams (adjoinParams K a) ![Y.u] := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self (adjoinParams K a) ![Y.u] 0
    simpa [BallDynamics.allVars] using (le_sup_left : adjoinParams (adjoinParams K a) ![Y.u] ≤ adjoinedField Z) this
  · simpa [BallDynamics.allVars] using Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self (adjoinParams (adjoinParams K a) ![Y.u]) Z.b j

theorem eval₂_variables_mem_adjoinedField (Z : LaterGaussExtension Y) (x : MvPolynomial (Fin (Z.m + 1)) (productChartRing X.C₁ a)) :
    eval₂Hom ((productChartRing X.C₁ a).val : productChartRing X.C₁ a →+* Ω) (BallDynamics.allVars Z) x ∈ adjoinedField Z := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [eval₂Hom_C]
    exact (le_sup_left.trans le_sup_left : adjoinParams K a ≤ adjoinedField Z) (mem_adjoinParams_of_mem_productChartRing X.C₁ _ c.2)
  | add p q hp hq => rw [RingHom.map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (variables_mem_adjoinedField Z i)

theorem genericAtIdentity : GenericAtIdentity (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ _
  obtain ⟨hu, hs⟩ := MonomialElements.nnnorm_distinguishedVar_and_letterVar Y
  have hu0 : Y.u ≠ 0 := by
    intro h0; rw [h0, nnnorm_zero] at hu; exact (ne_of_lt Y.ru_pos) hu
  have h0 : (BallDynamics.identityPoint Z).2 0 = Y.u := by simp [BallDynamics.identityPoint, BallDynamics.allVars]
  have hsu : ∀ i, (Y.s' / fun _ => Y.u : Fin X.e → Ω) i * (BallDynamics.identityPoint Z).2 0 = Y.s' i := fun i => by
    rw [h0, Pi.div_apply, div_mul_cancel₀ _ hu0]
  refine ⟨by rw [h0], fun i => ?_, fun q d => ?_⟩
  · rw [hsu i]
    have : ‖Y.s' i‖ = 1 := by rw [← coe_nnnorm, hs i]; rfl
    rw [this]
  · have e : (fun i => (Y.s' / fun _ => Y.u : Fin X.e → Ω) i * (BallDynamics.identityPoint Z).2 0) = Y.s' := funext hsu
    rw [e]
    exact norm_coeff_le_norm_eval₂_of_isGaussTuple (adjoinedField Z) _ (eval₂_variables_mem_adjoinedField Z) (isGaussTuple_letterVar_adjoinedField Z) q d

end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
