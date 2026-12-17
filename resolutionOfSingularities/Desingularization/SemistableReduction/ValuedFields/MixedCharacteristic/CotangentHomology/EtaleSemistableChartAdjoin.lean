import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.DerivationConstants
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.CotangentHomologyGenericFiber
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.CotangentHomologyOfGenerators
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.EpsilonBounds.AlgClosedCountableValued
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.StandardCoordinateModel
open Algebra
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology

open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

attribute [local instance] chartAlgebra

theorem cotangentDual_tau (C : MonomialChart w K) {d : C.Index → Derivation k K Ω} (hd : C.IsDual d) (i l : C.Index) (f : K)
    (hf : (f : Ω) = tauConstant w C l) : d i f = if i = l then C.valuation l else 0 := by
  rcases l with a | b | c
  · exact hd i _ f hf
  · have hfe : f = 1 + parameterInField C (Sum.inr (Sum.inl b)) := Subtype.ext hf
    rw [hfe, map_add, Derivation.map_one_eq_zero, zero_add]
    exact hd i _ _ rfl
  · exact hd i _ f hf

instance instIsScalarTowerValuationRingInteger : IsScalarTower (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (restrict w K).integer Ω :=
  ⟨fun a f x => by
    have e1 : ∀ (g : (restrict w K).integer) (y : Ω), g • y = ((g : K) : Ω) * y := fun g y => by
      rw [Subring.smul_def, Algebra.smul_def]; rfl
    have e2 : ∀ (b : Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (y : Ω), b • y = algebraMap k Ω (b : k) * y := fun b y => by
      rw [Subring.smul_def, Algebra.smul_def]
    rw [e1, e1, e2, ← mul_assoc]
    rfl⟩

noncomputable def derivation (D : Derivation k K Ω) : Derivation (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (restrict w K).integer Ω :=
  Derivation.mk'
    { toFun := fun f => D (f : K)
      map_add' := fun a b => map_add D (a : K) (b : K)
      map_smul' := fun a f => by
        have h : ((a • f : (restrict w K).integer) : K) = (a : k) • (f : K) := by
          rw [Algebra.smul_def, Algebra.smul_def]; rfl
        change D ((a • f : (restrict w K).integer) : K) = (a : k) • D (f : K)
        rw [h, D.map_smul] }
    (fun a b => D.leibniz (a : K) (b : K))

theorem firstCotangentHomology_subsingleton_adjoin_t (hD : ValuationCharts.IsDualBasis k Ω w) (hK : Algebra.EssFiniteType k K) (hE : LocalUniformizationAbove w K) (C : MonomialChart w K) {n : ℕ}
    (e : Fin n ≃ C.Index) (τ : Fin n → (restrict w K).integer) (hτ : ∀ j, ((τ j : K) : Ω) = tauConstant w C (e j)) :
    Subsingleton (H1Cotangent (Algebra.adjoin (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (Set.range τ)) (restrict w K).integer) := by
  obtain ⟨d, hd⟩ := (hD K C).1
  refine firstCotangentHomology_subsingleton_of_adjoin τ (N := Ω) (fun i => derivation (d (e i))) (fun i j hij => ?_) (fun i a ha => ?_) (firstCotangentHomology_subsingleton_generic_fiber hK hE)
  · change d (e i) (τ j : K) = 0
    rw [cotangentDual_tau C hd (e i) (e j) _ (hτ j), if_neg (fun h => hij (e.injective h))]
  · have h1 : ((a : K) : Ω) * d (e i) (τ i : K) = 0 := ha
    rw [cotangentDual_tau C hd (e i) (e i) _ (hτ i), if_pos rfl] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right (order_ne_zero C _)
    exact Subtype.ext (Subtype.ext h2)

theorem exists_isEtaleSemistableChart_ge (hO : LocalUniformization.LocalUniformizationOfDimensionOne k Ω w) (hR : LocalUniformization.IsToric k Ω w) (hK : Algebra.EssFiniteType k K) (hE : LocalUniformizationAbove w K) (C : MonomialChart w K)
    {f : Ω} (hfK : f ∈ K) (hf1 : w f ≤ 1) {δ : ℝ≥0} (hδ : δ < 1) :
    ∃ C' : MonomialChart w K, C.Dominates C' ∧ f ∈ C'.R ∧ δ < w (algebraMap k Ω C'.π) := by
  classical
  obtain ⟨A, hA, hfA⟩ := exists_isAffine (w := w) K hK {f} (by
    intro z hz; rw [Finset.mem_singleton.1 hz]; exact ⟨hfK, hf1⟩)
  obtain ⟨C₁, hden, -⟩ := hE A hA ∅ (by simp)
  obtain ⟨C₂, h02, h12⟩ := (hO K).2 hE C C₁
  obtain ⟨δ', hδ'1, hδ'⟩ := exists_root_lt hδ C₂.r
  obtain ⟨C₃, h23, -, -, ⟨e, -⟩, hx, hx0, -⟩ := hR K C₂ ∅ (by simp) δ' hδ'1
  refine ⟨C₃, h02.trans h23, h23.le (h12.le (hden.1 (hfA f (Finset.mem_singleton_self f)))), ?_⟩
  rw [← C₃.prod_eq, map_mul, map_prod]
  have hr : C₃.r = C₂.r := by simpa using (Fintype.card_congr e).symm
  calc δ < δ' ^ (C₂.r + 1) := hδ'
    _ = δ' * ∏ _i : Fin C₃.r, δ' := by simp [hr, pow_succ']
    _ ≤ w C₃.x0 * ∏ i, w (C₃.x i) := by
        gcongr with i _
        exact hx i

theorem derivation_eq_zero_adjoin_t {M : Type*} [AddCommGroup M] [Module (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) M] [Module (restrict w K).integer M]
    [IsScalarTower (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (restrict w K).integer M] (hD : ValuationCharts.IsDualBasis k Ω w) (hS : LocalUniformization.StandardForm k Ω w) (hO : LocalUniformization.LocalUniformizationOfDimensionOne k Ω w)
    (hR : LocalUniformization.IsToric k Ω w) (hK : Algebra.EssFiniteType k K) (hE : LocalUniformizationAbove w K) (C : MonomialChart w K) {H : ℝ≥0} (hH : 1 < H)
    (heps : H⁻¹ < C.expNegEpsilon) (hpi : H⁻¹ < w (algebraMap k Ω C.π)) (DV : Derivation (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (restrict w K).integer M)
    (ht : ∀ i (f : (restrict w K).integer), ((f : K) : Ω) = C.parameter i → DV f = 0) (a : Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w)
    (ha : w (algebraMap k Ω a) * H ^ 3 ≤ 1) (f : (restrict w K).integer) :
    algebraMap (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (restrict w K).integer a • DV f = 0 := by
  have hH0 : 0 < H := lt_trans one_pos hH
  obtain ⟨C', hLE, hfC', hπ'⟩ := exists_isEtaleSemistableChart_ge hO hR hK hE C (f : K).2 f.2 (inv_lt_one_of_one_lt₀ hH)
  obtain ⟨J, hJ⟩ := (jacobian_unique hD K C C').1
  obtain ⟨c, hc, hc0⟩ := derivation_eq_zero_on_constants hD hS (Le.relation_of_le hLE) DV ht hJ f hfC'
  have h1 : H⁻¹ < w (∏ i, C.x i) := by
    refine lt_of_lt_of_le hpi ?_
    rw [← C.prod_eq, map_mul]
    exact mul_le_of_le_one_left zero_le C.x0_mem.2.le
  have h2 : H⁻¹ < w J := lt_of_lt_of_le heps (exp_neg_epsilon_le hLE hJ)
  have h3 : (H ^ 3)⁻¹ < w ((c : K) : Ω) := by
    rw [hc]
    calc (H ^ 3)⁻¹ = H⁻¹ * H⁻¹ * H⁻¹ := by rw [← inv_pow]; ring
      _ < w (∏ i, C.x i) * w J * w (algebraMap k Ω C'.π) := by gcongr
  have h4 : w (algebraMap k Ω a) ≤ w ((c : K) : Ω) := by
    refine le_trans ?_ h3.le
    rw [← one_div, le_div_iff₀ (pow_pos hH0 3)]
    exact ha
  have hc00 : ((c : K) : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at h3; exact absurd h3 (not_lt.2 zero_le)
  have hcK : (c : K) ≠ 0 := fun h0 => hc00 (by rw [h0]; rfl)
  let uK : K := algebraMap k K a / (c : K)
  have hu1 : restrict w K uK ≤ 1 := by
    change w ((uK : K) : Ω) ≤ 1
    have hval : ((uK : K) : Ω) = algebraMap k Ω a / ((c : K) : Ω) := by
      simp only [uK, IntermediateField.coe_div]; rfl
    rw [hval, map_div₀]
    exact div_le_one_of_le₀ h4 zero_le
  have hfac : algebraMap (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (restrict w K).integer a = (⟨uK, hu1⟩ : (restrict w K).integer) * c := by
    apply Subtype.ext
    change algebraMap k K a = uK * (c : K)
    exact (div_mul_cancel₀ _ hcK).symm
  rw [hfac, mul_smul, hc0, smul_zero]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology
