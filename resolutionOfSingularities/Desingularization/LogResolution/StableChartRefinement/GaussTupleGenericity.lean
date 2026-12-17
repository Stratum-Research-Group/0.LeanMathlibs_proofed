import Desingularization.LogResolution.StableChartRefinement.AdjoinedGaussField
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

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

theorem mem_adjoinTuple_of_mem_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) K) : ∀ f ∈ centerSubalgebraSupAdjoin C a, f ∈ adjoinTuple K a := by
  have hB : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ (adjoinTuple K a).toSubalgebra := by
    refine sup_le (fun f hf => (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_centerRing C f hf)) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    exact Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.apply_mem_sup_adjoin_range K a i
  rintro f ⟨g, hg, h, hh, -, rfl⟩
  exact div_mem (hB hg) (hB hh)

theorem variables_mem_adjoinedField (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : ChartDynamics.allGaussVars Z i ∈ adjoinedField Z := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have : Y.u ∈ adjoinTuple (adjoinTuple K a) ![Y.u] := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.apply_mem_sup_adjoin_range (adjoinTuple K a) ![Y.u] 0
    simpa [ChartDynamics.allGaussVars] using (le_sup_left : adjoinTuple (adjoinTuple K a) ![Y.u] ≤ adjoinedField Z) this
  · simpa [ChartDynamics.allGaussVars] using Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.apply_mem_sup_adjoin_range (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b j

theorem eval₂_variables_mem_adjoinedField (Z : GaussExtension Y) (x : MvPolynomial (Fin (Z.m + 1)) (centerSubalgebraSupAdjoin X.C₁ a)) :
    eval₂Hom ((centerSubalgebraSupAdjoin X.C₁ a).val : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (ChartDynamics.allGaussVars Z) x ∈ adjoinedField Z := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [eval₂Hom_C]
    exact (le_sup_left.trans le_sup_left : adjoinTuple K a ≤ adjoinedField Z) (mem_adjoinTuple_of_mem_centerSubalgebraAdjoin X.C₁ _ c.2)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (variables_mem_adjoinedField Z i)

theorem isGenericAtIdentity : IsGenericAtIdentity (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ _
  obtain ⟨hu, hs⟩ := MonomialElements.nnnorm_gaussVariable_and_scaledParams Y
  have hu0 : Y.u ≠ 0 := by
    intro h0; rw [h0, nnnorm_zero] at hu; exact (ne_of_lt Y.ru_pos) hu
  have h0 : (ChartDynamics.identityPoint Z).2 0 = Y.u := by simp [ChartDynamics.identityPoint, ChartDynamics.allGaussVars]
  have hsu : ∀ i, (Y.s' / fun _ => Y.u : Fin X.e → Ω) i * (ChartDynamics.identityPoint Z).2 0 = Y.s' i := fun i => by
    rw [h0, Pi.div_apply, div_mul_cancel₀ _ hu0]
  refine ⟨by rw [h0], fun i => ?_, fun q d => ?_⟩
  · rw [hsu i]
    have : ‖Y.s' i‖ = 1 := by rw [← coe_nnnorm, hs i]; rfl
    rw [this]
  · have e : (fun i => (Y.s' / fun _ => Y.u : Fin X.e → Ω) i * (ChartDynamics.identityPoint Z).2 0) = Y.s' := funext hsu
    rw [e]
    exact norm_coeff_le_norm_eval₂_of_isGaussTuple (adjoinedField Z) _ (eval₂_variables_mem_adjoinedField Z) (isGaussTuple_scaledParams_adjoinedField Z) q d

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
