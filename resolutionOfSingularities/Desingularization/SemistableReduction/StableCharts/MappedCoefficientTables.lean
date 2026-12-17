import Desingularization.SemistableReduction.StableCharts.FamilySolvability
import Desingularization.SemistableReduction.StableCharts.AdditiveSystems
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace ConjugationFamilies
namespace AdditiveSystems
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem evalAdditiveSystem_map_algEquiv (h : Ω ≃ₐ[k] Ω) {e : ℕ} (ψ : Fin e ⊕ Fin e → Polynomial Ω) (c : Ω → Ω)
    (s s' : Fin e → Ω) :
    evalAdditiveSystem p ψ (fun z => h (c z)) (fun i => h (s i)) (fun i => h (s' i)) = h (evalAdditiveSystem p ψ c s s') := by
  unfold evalAdditiveSystem
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Polynomial.sum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  cases j <;> rfl

def mappedCoeffTableInl (X : ChartTowerData p K a FF ℓA) (t : Fin n) (c : Ω → Ω) : Fin X.e → Fin X.e → ℕ → Ω :=
  fun l j i => c ((X.ψ t l (Sum.inl j)).coeff i)

def mappedCoeffTableInr (X : ChartTowerData p K a FF ℓA) (t : Fin n) (c : Ω → Ω) : Fin X.e → Fin X.e → ℕ → Ω :=
  fun l j i => c ((X.ψ t l (Sum.inr j)).coeff i)

theorem evalAdditiveSystem_additiveSystem_eq_mappedCoeffTable (t : Fin n) (c : Ω → Ω) (hc : c 0 = 0) (s s' : Fin X.e → Ω) (l : Fin X.e) :
    evalAdditiveSystem p (X.ψ t l) c s s' = additiveSystemEval p X.D (mappedCoeffTableInl X t c) s l + additiveSystemEval p X.D (mappedCoeffTableInr X t c) s' l :=
  evalAdditiveSystem_eq_sum_inl_add_sum_inr p X.D (X.ψ t l) (fun j => X.ψ_deg t l j) c hc s s'

open Classical in
noncomputable def extendByZero {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) : Ω → Ω := fun z => if h : z ∈ S then π ⟨z, h⟩ else 0

theorem extendByZero_apply_coe {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) (f : S) : extendByZero π f = π f := by
  classical
  unfold extendByZero; rw [dif_pos f.2]

theorem extendByZero_zero {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) : extendByZero π 0 = 0 := by
  have := extendByZero_apply_coe π 0; rw [map_zero] at this; exact this

theorem extendByZero_one {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) : extendByZero π 1 = 1 := by
  have := extendByZero_apply_coe π 1; rw [map_one] at this; exact this

theorem norm_parameter : ‖Y.u‖ = Y.ru := by
  have h := Y.gauss.1 0
  have e1 : (Fin.append ![Y.u] (Fin.append Y.s' Y.c) : Fin (1 + (X.e + X.e)) → Ω) 0 = Y.u := rfl
  have e2 : (Fin.append ![Y.ru] 1 : Fin (1 + (X.e + X.e)) → ℝ≥0) 0 = Y.ru := rfl
  rw [e1, e2] at h
  have h' : ‖Y.u‖₊ = Y.ru := h
  exact congrArg NNReal.toReal h'

theorem one_lt_inv_parameterNorm : (1 : ℝ) < (Y.ru : ℝ)⁻¹ :=
  one_lt_inv₀ (by exact_mod_cast Y.ru_pos) |>.mpr (by exact_mod_cast Y.ru_lt)

theorem norm_le_inv_parameterNorm_of_isGenericParameter (Z : LaterGaussExtension Y) (P : TowerExtensions.Point Z) (s : Fin X.e → Ω) (hg : TowerExtensions.IsGenericParameter Z P s) (i : Fin X.e) :
    ‖s i‖ ≤ (Y.ru : ℝ)⁻¹ := by
  obtain ⟨h1, h2, -⟩ := hg
  have hu : ‖P.2 0‖ = Y.ru := h1.trans norm_parameter
  have h := h2 i
  rw [norm_mul, hu] at h
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  calc ‖s i‖ = (‖s i‖ * Y.ru) * (Y.ru : ℝ)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    _ ≤ 1 * (Y.ru : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hr.le)
    _ = _ := one_mul _

theorem nnnorm_mul_parameterNorm_lt_one (δ : Ω) (h : ‖δ‖ < (Y.ru : ℝ)⁻¹) : ‖δ‖₊ * Y.ru < 1 := by
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  have h2 : ‖δ‖ * Y.ru < 1 := by
    calc ‖δ‖ * Y.ru < (Y.ru : ℝ)⁻¹ * Y.ru := mul_lt_mul_of_pos_right h hr
      _ = 1 := inv_mul_cancel₀ hr.ne'
  rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, NNReal.coe_one]
  exact h2

theorem autPoint_symm_autPoint (Z : LaterGaussExtension Y) (g : Ω ≃ₐ[k] Ω) (P : TowerExtensions.Point Z) : autPoint Z g.symm (autPoint Z g P) = P :=
  Prod.ext (AlgHom.ext fun f => by
      show g.symm (g (P.1 f)) = P.1 f
      exact g.symm_apply_apply _)
    (funext fun i => g.symm_apply_apply (P.2 i))

theorem isCentredPoint_algEquiv_comp {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} (h : IsCentredPoint S x π)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) : IsCentredPoint S x ((j : Ω →ₐ[k] Ω).comp π) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hj]; exact h.1 f
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hj]; exact h.2 i f hf

theorem familyPoint_eq_autPoint_identityPoint (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (Z : LaterGaussExtension Y)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (t : Fin n) (g : Ω ≃ₐ[k] Ω) (hG : IsCompatibleAutomorphism Z t g)
    (P : TowerExtensions.Point Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hj1 : ∀ f : productChartRing X.C₁ a, P.1 f = j f)
    (hj2 : ∀ i, P.2 i = j (TowerExtensions.parameterAndGaussVariables Z i)) (hl : P.1 ∈ X.Lev 6) :
    P = autPoint Z j (TowerExtensions.identityPoint Z) ∧ familyPoint Z true t P = autPoint Z (g.trans j) (TowerExtensions.identityPoint Z) ∧
      familyPoint Z false t P = autPoint Z (g.symm.trans j) (TowerExtensions.identityPoint Z) := by
  obtain ⟨hi, hg, hu, hb⟩ := hG
  have fixv := map_variables_eq_of_map_parameter_eq_of_map_gaussVariables_eq Z g hu hb
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_localRing X.C₁
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, hpt, -, -⟩ := exists_localHenselization_secondChart_subalgebra (X := X) hP1 hLF hGK
  have hl1 := mem_pointLevel_one_of_mem_pointLevel_six hl
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)), (FF t).apply_param]
  have hπ := isCentredPoint_algEquiv_comp hpt j hj
  have hPe : ((j : Ω →ₐ[k] Ω).comp S₂.val).comp (Subalgebra.inclusion hRa2) = P.1 := AlgHom.ext fun f => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion, hj1 f,
      AlgEquiv.coe_toAlgHom]
  have key : ∀ bb : Bool, ∀ h : Ω ≃ₐ[k] Ω,
      (∀ f ∈ X.C₁.R, h f = (if bb then (FF t).g else (FF t).g.symm) f) →
      (∀ i, h (a i) = a i) → (∀ i, h (TowerExtensions.parameterAndGaussVariables Z i) = TowerExtensions.parameterAndGaussVariables Z i) →
      familyPoint Z bb t P = autPoint Z (h.trans j) (TowerExtensions.identityPoint Z) := by
    intro bb h hh ha hv
    have eq : X.mφ bb t P.1 = ((h.trans j : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (productChartRing X.C₁ a).val := by
      refine productChartRing_algHom_ext X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
      · have hm : (if bb then (FF t).g else (FF t).g.symm) f ∈ S₂ := by
          rw [← SetLike.mem_coe, hS₂']
          cases bb
          · exact (X.g_mem t f hf).2
          · exact (X.g_mem t f hf).1
        have := X.mφ_eq S₂ hRa2 hS₂' _ hπ bb t f ⟨_, hm⟩ rfl
        rw [hPe] at this
        rw [this, AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply,
          AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, hh f hf]
      · rw [(X.moves_apply_coordinate_eq _ hl1 i f hf).2.1 bb t, AlgHom.comp_apply, Subalgebra.val_apply, AlgEquiv.coe_toAlgHom,
          AlgEquiv.trans_apply, hj1 f, hf, ha]
    exact Prod.ext eq (funext fun i => by
      show P.2 i = (h.trans j) (TowerExtensions.parameterAndGaussVariables Z i)
      rw [hj2 i, AlgEquiv.trans_apply, hv i])
  refine ⟨Prod.ext (AlgHom.ext fun f => ?_) (funext fun i => hj2 i), key true g
      (fun f hf => hg f ((le_sup_left : K ≤ adjoinTuple K a) (hK f hf))) ga fixv,
    key false g.symm (fun f hf => symm_eq_isometricFamily_symm (FF t) g hi hg f (hK f hf))
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (ga i).symm)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (fixv i).symm)⟩
  exact hj1 f

end AdditiveSystems
end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
