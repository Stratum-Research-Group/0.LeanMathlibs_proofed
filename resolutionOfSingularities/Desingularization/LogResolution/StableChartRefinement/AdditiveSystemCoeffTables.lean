import Desingularization.LogResolution.StableChartRefinement.FamilyPreservingPointsAndBalls
import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemNormBounds
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
namespace AdditiveSystems
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem additiveSystemValue_map (h : Ω ≃ₐ[k] Ω) {e : ℕ} (ψ : Fin e ⊕ Fin e → Polynomial Ω) (c : Ω → Ω)
    (s s' : Fin e → Ω) :
    additiveSystemValue p ψ (fun z => h (c z)) (fun i => h (s i)) (fun i => h (s' i)) = h (additiveSystemValue p ψ c s s') := by
  unfold additiveSystemValue
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Polynomial.sum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  cases j <;> rfl

def sourceCoeffTable (X : ChartTower p K a FF ℓA) (t : Fin n) (c : Ω → Ω) : Fin X.e → Fin X.e → ℕ → Ω :=
  fun l j i => c ((X.ψ t l (Sum.inl j)).coeff i)

def targetCoeffTable (X : ChartTower p K a FF ℓA) (t : Fin n) (c : Ω → Ω) : Fin X.e → Fin X.e → ℕ → Ω :=
  fun l j i => c ((X.ψ t l (Sum.inr j)).coeff i)

theorem additiveSystemValue_eq_add_additiveSystemEval (t : Fin n) (c : Ω → Ω) (hc : c 0 = 0) (s s' : Fin X.e → Ω) (l : Fin X.e) :
    additiveSystemValue p (X.ψ t l) c s s' = additiveSystemEval p X.D (sourceCoeffTable X t c) s l + additiveSystemEval p X.D (targetCoeffTable X t c) s' l :=
  additiveSystemValue_eq_sum p X.D (X.ψ t l) (fun j => X.ψ_deg t l j) c hc s s'

open Classical in
noncomputable def extendByZero {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) : Ω → Ω := fun z => if h : z ∈ S then π ⟨z, h⟩ else 0

theorem extendByZero_coe {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) (f : S) : extendByZero π f = π f := by
  classical
  unfold extendByZero; rw [dif_pos f.2]

theorem extendByZero_zero {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) : extendByZero π 0 = 0 := by
  have := extendByZero_coe π 0; rw [map_zero] at this; exact this

theorem extendByZero_one {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) : extendByZero π 1 = 1 := by
  have := extendByZero_coe π 1; rw [map_one] at this; exact this

theorem norm_gaussVariable : ‖Y.u‖ = Y.ru := by
  have h := Y.gauss.1 0
  have e1 : (Fin.append ![Y.u] (Fin.append Y.s' Y.c) : Fin (1 + (X.e + X.e)) → Ω) 0 = Y.u := rfl
  have e2 : (Fin.append ![Y.ru] 1 : Fin (1 + (X.e + X.e)) → ℝ≥0) 0 = Y.ru := rfl
  rw [e1, e2] at h
  have h' : ‖Y.u‖₊ = Y.ru := h
  exact congrArg NNReal.toReal h'

theorem one_lt_inv_gaussRadius : (1 : ℝ) < (Y.ru : ℝ)⁻¹ :=
  one_lt_inv₀ (by exact_mod_cast Y.ru_pos) |>.mpr (by exact_mod_cast Y.ru_lt)

theorem norm_le_inv_gaussRadius_of_isGenericParam (Z : GaussExtension Y) (P : ChartDynamics.Point Z) (s : Fin X.e → Ω) (hg : ChartDynamics.IsGenericParam Z P s) (i : Fin X.e) :
    ‖s i‖ ≤ (Y.ru : ℝ)⁻¹ := by
  obtain ⟨h1, h2, -⟩ := hg
  have hu : ‖P.2 0‖ = Y.ru := h1.trans norm_gaussVariable
  have h := h2 i
  rw [norm_mul, hu] at h
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  calc ‖s i‖ = (‖s i‖ * Y.ru) * (Y.ru : ℝ)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    _ ≤ 1 * (Y.ru : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hr.le)
    _ = _ := one_mul _

theorem nnnorm_mul_gaussRadius_lt_one (δ : Ω) (h : ‖δ‖ < (Y.ru : ℝ)⁻¹) : ‖δ‖₊ * Y.ru < 1 := by
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  have h2 : ‖δ‖ * Y.ru < 1 := by
    calc ‖δ‖ * Y.ru < (Y.ru : ℝ)⁻¹ * Y.ru := mul_lt_mul_of_pos_right h hr
      _ = 1 := inv_mul_cancel₀ hr.ne'
  rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, NNReal.coe_one]
  exact h2

theorem mapByAut_symm_mapByAut (Z : GaussExtension Y) (g : Ω ≃ₐ[k] Ω) (P : ChartDynamics.Point Z) : mapByAut Z g.symm (mapByAut Z g P) = P :=
  Prod.ext (AlgHom.ext fun f => by
      show g.symm (g (P.1 f)) = P.1 f
      exact g.symm_apply_apply _)
    (funext fun i => g.symm_apply_apply (P.2 i))

theorem isCentredPoint_comp_of_norm_eq {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} (h : IsCentredPoint S x π)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) : IsCentredPoint S x ((j : Ω →ₐ[k] Ω).comp π) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hj]; exact h.1 f
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hj]; exact h.2 i f hf

theorem eq_mapByAut_identityPoint_and_mapByFamily (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (Z : GaussExtension Y)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (t : Fin n) (g : Ω ≃ₐ[k] Ω) (hG : IsIsometricExtensionOfFamily Z t g)
    (P : ChartDynamics.Point Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hj1 : ∀ f : centerSubalgebraSupAdjoin X.C₁ a, P.1 f = j f)
    (hj2 : ∀ i, P.2 i = j (ChartDynamics.allGaussVars Z i)) (hl : P.1 ∈ X.Lev 6) :
    P = mapByAut Z j (ChartDynamics.identityPoint Z) ∧ mapByFamily Z true t P = mapByAut Z (g.trans j) (ChartDynamics.identityPoint Z) ∧
      mapByFamily Z false t P = mapByAut Z (g.symm.trans j) (ChartDynamics.identityPoint Z) := by
  obtain ⟨hi, hg, hu, hb⟩ := hG
  have fixv := apply_variables_eq_of_fixes_gaussVars Z g hu hb
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_centerRing X.C₁
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, hpt, -, -⟩ := exists_localHenselization_subalgebra_identityPoint (X := X) hP1 hLF hGK
  have hl1 := mem_pointLevel_one_of_mem_pointLevel_six hl
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)), (FF t).apply_param_eq]
  have hπ := isCentredPoint_comp_of_norm_eq hpt j hj
  have hPe : ((j : Ω →ₐ[k] Ω).comp S₂.val).comp (Subalgebra.inclusion hRa2) = P.1 := AlgHom.ext fun f => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion, hj1 f,
      AlgEquiv.coe_toAlgHom]
  have key : ∀ bb : Bool, ∀ h : Ω ≃ₐ[k] Ω,
      (∀ f ∈ X.C₁.R, h f = (if bb then (FF t).g else (FF t).g.symm) f) →
      (∀ i, h (a i) = a i) → (∀ i, h (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i) →
      mapByFamily Z bb t P = mapByAut Z (h.trans j) (ChartDynamics.identityPoint Z) := by
    intro bb h hh ha hv
    have eq : X.mφ bb t P.1 = ((h.trans j : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin X.C₁ a).val := by
      refine centerSubalgebraAdjoin_ext_of_apply_eq X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
      · have hm : (if bb then (FF t).g else (FF t).g.symm) f ∈ S₂ := by
          rw [← SetLike.mem_coe, hS₂']
          cases bb
          · exact (X.g_mem t f hf).2
          · exact (X.g_mem t f hf).1
        have := X.mφ_eq S₂ hRa2 hS₂' _ hπ bb t f ⟨_, hm⟩ rfl
        rw [hPe] at this
        rw [this, AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply,
          AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, hh f hf]
      · rw [(X.moves_apply_eq_of_mem_pointLevel_one _ hl1 i f hf).2.1 bb t, AlgHom.comp_apply, Subalgebra.val_apply, AlgEquiv.coe_toAlgHom,
          AlgEquiv.trans_apply, hj1 f, hf, ha]
    exact Prod.ext eq (funext fun i => by
      show P.2 i = (h.trans j) (ChartDynamics.allGaussVars Z i)
      rw [hj2 i, AlgEquiv.trans_apply, hv i])
  refine ⟨Prod.ext (AlgHom.ext fun f => ?_) (funext fun i => hj2 i), key true g
      (fun f hf => hg f ((le_sup_left : K ≤ adjoinTuple K a) (hK f hf))) ga fixv,
    key false g.symm (fun f hf => symm_eq_automorphismFamily_symm (FF t) g hi hg f (hK f hf))
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (ga i).symm)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (fixv i).symm)⟩
  exact hj1 f

end AdditiveSystems
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
