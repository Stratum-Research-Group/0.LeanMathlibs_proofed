import Desingularization.LogResolution.StableChartRefinement.MapPointByAutomorphism
import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfConjugate
import Desingularization.LogResolution.StableChartRefinement.GaussTupleIsometryExtension
import Desingularization.LogResolution.StableChartRefinement.GenericParameterBounds
import Desingularization.LogResolution.StableChartRefinement.ConjugateOfIdentity
import Desingularization.LogResolution.StableChartRefinement.FieldRangeEquiv
import Desingularization.LogResolution.StableChartRefinement.IsometricExtension
import Desingularization.LogResolution.StableChartRefinement.StableToricRefinementOfProductChart
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
namespace FieldOfPoint
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def fieldOfPoint (Z : GaussExtension Y) (P : Point Z) : IntermediateField k Ω :=
  adjoin k (Set.range P.1) ⊔ adjoin k (Set.range P.2)

theorem isSmall_fieldOfPoint (Z : GaussExtension Y) (P : Point Z) : IsSmall (fieldOfPoint Z P) := by
  have h1 : Cardinal.mk (Set.range P.1) ≤ Cardinal.mk (adjoinTuple K a) :=
    Cardinal.mk_range_le.trans (Cardinal.mk_le_of_injective
      (f := fun x : centerSubalgebraSupAdjoin X.C₁ a => (⟨x, StableToricRefinement.mem_adjoinTuple_of_mem_centerSubalgebraAdjoin X.C₁ x x.2⟩ : adjoinTuple K a))
      fun x y h => Subtype.ext (Subtype.mk.inj h))
  have h2 : IsSmall (K ⊔ adjoin k (Set.range P.1)) :=
    X.isSmall.of_subset_closure _ (lt_of_le_of_lt (max_le_max_right _ h1) (X.isSmall.adjoinTuple a)) (sup_adjoin_subset_closure K _)
  exact (h2.mono le_sup_right).sup_adjoin (Set.finite_range _)

theorem fst_apply_mem_fieldOfPoint (Z : GaussExtension Y) (P : Point Z) (f : centerSubalgebraSupAdjoin X.C₁ a) : P.1 f ∈ fieldOfPoint Z P :=
  (le_sup_left : _ ≤ fieldOfPoint Z P) (subset_adjoin k _ ⟨f, rfl⟩)

theorem snd_apply_mem_fieldOfPoint (Z : GaussExtension Y) (P : Point Z) (i : Fin (Z.m + 1)) : P.2 i ∈ fieldOfPoint Z P :=
  (le_sup_right : _ ≤ fieldOfPoint Z P) (subset_adjoin k _ ⟨i, rfl⟩)

theorem eval₂_mem_fieldOfPoint (Z : GaussExtension Y) (P : Point Z) (q : MvPolynomial (Fin (Z.m + 1)) (centerSubalgebraSupAdjoin X.C₁ a)) :
    eval₂ (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2 q ∈ fieldOfPoint Z P := by
  induction q using MvPolynomial.induction_on with
  | C r => rw [eval₂_C]; exact fst_apply_mem_fieldOfPoint Z P r
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | mul_X p i hp => rw [eval₂_mul, eval₂_X]; exact mul_mem hp (snd_apply_mem_fieldOfPoint Z P i)

theorem fieldOfPoint_le_valueField (Z : GaussExtension Y) (P : Point Z) : fieldOfPoint Z P ≤ ValueField.valueField Z P :=
  sup_le (adjoin_le_iff.2 (by rintro _ ⟨f, rfl⟩; exact ValueField.point_fst_mem_closure_valueRing Z P f))
    (adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ValueField.point_snd_mem_closure_valueRing Z P i))

theorem isGaussTuple_mul_of_isGenericParam (Z : GaussExtension Y) (P : Point Z) (s : Fin X.e → Ω) (hgen : IsGenericParam Z P s) :
    IsGaussTuple (normValuation Ω) (fieldOfPoint Z P).val (fun i => s i * P.2 0) 1 :=
  ValueField.isGaussTuple_of_norm_coeff_le _ _ (ValueField.valueRing Z P) (ValueField.norm_coeff_le_norm_eval_mul Z P s hgen) hgen.2.1 (fun f => fieldOfPoint_le_valueField Z P f.2)

theorem isGenericParam_of_isGaussTuple (Z : GaussExtension Y) (P : Point Z) (M : IntermediateField k Ω) (hM : fieldOfPoint Z P ≤ M)
    (h0 : ‖P.2 0‖ = ‖Y.u‖) (c : Fin X.e → Ω) (hG : IsGaussTuple (normValuation Ω) M.val (fun i => c i * P.2 0) 1) :
    IsGenericParam Z P c := by
  have hn := Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.norm_eq_and_le_of_isGaussTuple hG
  have h1 : ∀ i, ‖c i * P.2 0‖ = 1 := fun i => by rw [hn.1 i]; simp
  refine ⟨h0, fun i => (h1 i).le, fun q d => ?_⟩
  let φ : MvPolynomial (Fin (Z.m + 1)) (centerSubalgebraSupAdjoin X.C₁ a) →+* M :=
    (eval₂Hom (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2).codRestrict M (fun q => hM (eval₂_mem_fieldOfPoint Z P q))
  have h := hn.2 (q.map φ) d
  have e1 : (M.val : M →+* Ω).comp φ = eval₂Hom (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2 := RingHom.ext fun _ => rfl
  rw [coeff_map, eval₂_map, e1] at h
  have hp : ‖∏ i, (c i * P.2 0) ^ d i‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, h1, one_pow]
  rw [hp, mul_one] at h
  exact h

theorem isGenericParam_mapPointByAut (Z : GaussExtension Y) (P : Point Z) (ι : Ω ≃ₐ[k] Ω) (hι : ∀ z, ‖ι z‖ = ‖z‖) (c : Fin X.e → Ω)
    (hgen : IsGenericParam Z P c) : IsGenericParam Z (StableToricRefinement.AutomorphismAction.mapPointByAut Z ι P) (fun i => ι (c i)) := by
  obtain ⟨h0, h1, h2⟩ := hgen
  have e : ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (eval₂Hom (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2) =
      eval₂Hom ((((ι : Ω →ₐ[k] Ω).comp P.1 : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω)) : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (fun i => ι (P.2 i)) := by
    ext r <;> simp
  refine ⟨by simp only [StableToricRefinement.AutomorphismAction.mapPointByAut]; rw [hι]; exact h0, fun i => ?_, fun q d => ?_⟩
  · simp only [StableToricRefinement.AutomorphismAction.mapPointByAut]; rw [← map_mul, hι]; exact h1 i
  · have h := h2 q d
    have e1 := RingHom.congr_fun e (q.coeff d)
    have e2 : eval₂ (eval₂Hom ((((ι : Ω →ₐ[k] Ω).comp P.1 : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω)) : centerSubalgebraSupAdjoin X.C₁ a →+* Ω)
        (fun i => ι (P.2 i))) (fun i => ι (c i) * ι (P.2 0)) q =
        ι (eval₂ (eval₂Hom (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2) (fun i => c i * P.2 0) q) := by
      have h3 := eval₂_comp_left ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω) (eval₂Hom (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2)
        (fun i => c i * P.2 0) q
      rw [e] at h3
      refine Eq.trans ?_ h3.symm
      congr 1
      funext i
      simp
    simp only [StableToricRefinement.AutomorphismAction.mapPointByAut]
    simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom] at e1
    rw [e2, ← e1]
    exact le_of_eq_of_le (hι _) (le_of_le_of_eq h (hι _).symm)

end
end FieldOfPoint
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
