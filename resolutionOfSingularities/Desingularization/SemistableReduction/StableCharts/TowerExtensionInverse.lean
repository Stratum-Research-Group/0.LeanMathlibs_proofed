import Desingularization.SemistableReduction.StableCharts.SpecializationTimesUnit
import Desingularization.SemistableReduction.GoodOpenLoci.GaussTupleNorm
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
namespace ProductChartMemLocalHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

set_option maxHeartbeats 850000 in
theorem of_towerExtensionInverse (hTowerExtensionInverse : TowerExtensionInverse (X := X)) : ProductChartMemLocalHenselization (X := X) (Y := Y) := by
  classical
  intro Z j₀ hj hZ hV hGa A₂ C₂' A₂' hA₂ hC₂ hP hIF hH1 hH2 H₀ hG
  obtain ⟨hB, hc, hΩ, hk, hvars⟩ := hZ
  let x3L : Fin X.C₃.r → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun i => ⟨X.C₃.x i, le_adjoinTuple_parameter_gaussVariables Z (mem_of_mem_localRing X.C₃ (X.C₃.x_mem i).1)⟩
  let y3L : Fin X.C₃.c → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun j => ⟨X.C₃.y j, le_adjoinTuple_parameter_gaussVariables Z (mem_of_mem_localRing X.C₃ (X.C₃.y_mem j).1)⟩
  let cxL : Fin C₂'.r → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun i => ⟨C₂'.x i, mem_of_mem_localRing C₂' (C₂'.x_mem i).1⟩
  let x2L : Fin X.C₂.r → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun j => ofBase Z ⟨X.C₂.x j, secondChart_monomialCoordinates_mem j⟩
  have hνL : ((X.ν₃ : K) : Ω) / Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := div_mem (le_adjoinTuple_parameter_gaussVariables Z (X.ν₃ : K).2) (variables_mem_adjoinTuple Z 0)
  let fν : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨_, hνL⟩
  obtain ⟨H1, k1⟩ := exists_preservesNorms_thirdChart_mem_localRing hB hc hΩ hk hj hG
  obtain ⟨H2, k2⟩ := exists_preservesNorms_div_prod_mem_localRing hG x3L
    (fun i => (Z.above (x3L i) (X.C₃.x_mem i).1).2.1 (norm_lt_one_of_normValuation_lt_one (X.C₃.x_mem i).2))
  obtain ⟨H3, k3⟩ := exists_preservesNorms_div_prod_mem_localRing hG y3L
    (fun j => (Z.above (y3L j) (X.C₃.y_mem j).1).2.1 (norm_lt_one_of_normValuation_lt_one (X.C₃.y_mem j).2))
  obtain ⟨H4, k4⟩ := exists_preservesNorms_div_prod_mem_localRing hG (varElem Z) (fun l => by rw [extendedEmbedding_varElem]; exact hvars l)
  obtain ⟨H5, k5⟩ := exists_preservesNorms_div_prod_mem_localRing hG cxL (fun i => hIF i (cxL i) rfl)
  obtain ⟨H6, k6⟩ := exists_preservesNorms_eq_unit_mul_monomial hG x2L
    (fun j => (Z.above (x2L j) ((X.h₃ true).le.1.1 (X.C₂.x_mem j).1)).2.2 ((X.h₃ true).le.2 j))
  obtain ⟨H7, k7⟩ := exists_preservesNorms_eq_unit_mul_monomial hG (varElem Z) (isMonomial_extendedEmbedding_varElem Z)
  obtain ⟨H8, k8⟩ := exists_preservesNorms_forall_mem_localRing hG (fun _ : Unit => fν) (fun _ => isMultipleOfFullMonomial_mem_localRing _ (Z.nu fν rfl))
  refine ⟨H1 ∪ H2 ∪ H3 ∪ H4 ∪ H5 ∪ H6 ∪ H7 ∪ H8, fun c ϑ hϑ hK C' hR hX => ?_⟩
  have sub : ∀ H' : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), H' ⊆ H1 ∪ H2 ∪ H3 ∪ H4 ∪ H5 ∪ H6 ∪ H7 ∪ H8 → PreservesNorms Z H' ϑ :=
    fun H' hs h hh => hK h (hs hh)
  have K1 := sub H1 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K2 := sub H2 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K3 := sub H3 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K4 := sub H4 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K5 := sub H5 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K6 := sub H6 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K7 := sub H7 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K8 := sub H8 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  obtain ⟨S, hS, hRS, hS1, hSinv⟩ := exists_subalgebra_eq_localHenselization hB hc hΩ hk C'
  have hChartImageMem := k1 c ϑ hϑ K1 C' hR
  have h2 := k2 ϑ K2 C' hR hX
  have h3 := k3 ϑ K3 C' hR hX
  have h4 := k4 ϑ K4 C' hR hX
  have h5 := k5 ϑ K5 C' hR hX
  have h6 := k6 ϑ K6 C' hR hX
  have h7 := k7 ϑ K7 C' hR hX
  have hνC : ϑ fν ∈ C'.R := (k8 ϑ K8 C' hR ()).1
  have hμC : ∏ i, C'.x i ∈ C'.R := prod_mem fun i _ => (C'.x_mem i).1
  have hϑv : ∀ l, ϑ (varElem Z l) = parameterAndGaussVariables Z l := fun l => hϑ.2 l (varElem Z l) rfl
  have hmono : ∀ l, C'.IsMonomial (parameterAndGaussVariables Z l) := fun l => by
    obtain ⟨ε, e, hε, hε1, hϑx⟩ := h7 l
    refine ⟨ε, hε, ?_, e, by rw [← hϑv l]; exact hϑx⟩
    rw [Desingularization.SemistableReduction.OneParameterFlows.UnitBallValuation.normValuation_apply_eq_nnnorm]; exact NNReal.eq (by simpa using hε1)
  have hbu : ‖parameterAndGaussVariables Z j₀.succ‖ = ‖parameterAndGaussVariables Z 0‖ := by
    have h1 : ‖Z.b j₀‖₊ = Y.ru := (Z.gauss.1 j₀).trans hj
    simp only [parameterAndGaussVariables, Fin.cons_succ, Fin.cons_zero]
    have h0 := Y.gauss.1 (Fin.castAdd (X.e + X.e) 0)
    simp only [Fin.append_left] at h0
    have h0' : ‖Y.u‖₊ = Y.ru := h0
    rw [← coe_nnnorm, ← coe_nnnorm Y.u, h1, h0']
  have hom : Z.b j₀ / Y.u ∈ C'.R := by
    have := (Desingularization.SemistableReduction.OneParameterFlows.UnitBallValuation.div_mem_and_eq_one_of_isMonomial C' (hmono j₀.succ) (hmono 0) (by
      rw [Desingularization.SemistableReduction.OneParameterFlows.UnitBallValuation.normValuation_apply_eq_nnnorm, Desingularization.SemistableReduction.OneParameterFlows.UnitBallValuation.normValuation_apply_eq_nnnorm]; exact NNReal.eq (by simpa using hbu))).1
    simpa [parameterAndGaussVariables] using this
  have hcA : ∀ i, polynomialConstants Z j₀ c i ∈ C'.R := fun i => by
    show Polynomial.aeval (Z.b j₀ / Y.u) (c i) ∈ C'.R
    exact Desingularization.SemistableReduction.OneParameterFlows.UnitBallValuation.aeval_mem C'.R hom (c i)
  have hNu : ∀ i, ϑ (ofBase Z (X.ν₃ : K)) * elemParam Y (polynomialConstants Z j₀ c) i ∈ C'.R := by
    intro i
    have e1 : ofBase Z (X.ν₃ : K) = fν * varElem Z 0 := Subtype.ext (by
      show ((X.ν₃ : K) : Ω) = ((X.ν₃ : K) : Ω) / Y.u * parameterAndGaussVariables Z 0
      simp only [parameterAndGaussVariables, Fin.cons_zero]; rw [div_mul_cancel₀ _ (parameter_ne_zero Y)])
    rw [e1, map_mul, hϑv 0]
    have e3 : ϑ fν * parameterAndGaussVariables Z 0 * elemParam Y (polynomialConstants Z j₀ c) i = polynomialConstants Z j₀ c i * ϑ fν := by
      simp only [elemParam, parameterAndGaussVariables, Fin.cons_zero]; field_simp [parameter_ne_zero Y]
    rw [e3]; exact mul_mem (hcA i) hνC
  have hM : ∀ b : chartSubring X.C₃, ‖((b : K) : Ω)‖ < 1 → ϑ (ofBase Z (b : K)) / ∏ i, C'.x i ∈ C'.R := by
    intro b hb
    obtain ⟨a₁, b₁, ha, hb', heq⟩ := X.C₃.max_eq _ b.2 (by rw [normValuation_apply]; exact_mod_cast hb)
    let aL : Fin X.C₃.r → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun i => ⟨a₁ i, le_adjoinTuple_parameter_gaussVariables Z (mem_of_mem_localRing X.C₃ (ha i))⟩
    let bL : Fin X.C₃.c → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun j => ⟨b₁ j, le_adjoinTuple_parameter_gaussVariables Z (mem_of_mem_localRing X.C₃ (hb' j))⟩
    have eL : ofBase Z (b : K) = ∑ i, aL i * x3L i + ∑ j, bL j * y3L j := by
      apply Subtype.ext
      show ((b : K) : Ω) = (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (∑ i, aL i * x3L i + ∑ j, bL j * y3L j)
      rw [map_add, map_sum, map_sum]; simp only [map_mul]; exact heq
    rw [eL, map_add, map_sum, map_sum, add_div, Finset.sum_div, Finset.sum_div]
    refine add_mem (Subalgebra.sum_mem _ fun i _ => ?_) (Subalgebra.sum_mem _ fun j _ => ?_)
    · rw [map_mul, mul_div_assoc]
      exact mul_mem (hChartImageMem ⟨⟨a₁ i, mem_of_mem_localRing X.C₃ (ha i)⟩, ha i⟩ (aL i) rfl) (h2 i)
    · rw [map_mul, mul_div_assoc]
      exact mul_mem (hChartImageMem ⟨⟨b₁ j, mem_of_mem_localRing X.C₃ (hb' j)⟩, hb' j⟩ (bL j) rfl) (h3 j)
  obtain ⟨T1, T2, T3⟩ := secondChart_mem_localHenselization_of_thirdChart hB hc hΩ hk hTowerExtensionInverse hV hGa hj hϑ hChartImageMem hNu
  have T3' := T3 hM
  have toS : ∀ x, x ∈ localHenselization (normValuation Ω) C'.R → x ∈ S := fun x hx => by rw [← SetLike.mem_coe, hS]; exact hx
  have hR2S : ∀ x ∈ X.C₂.R, x ∈ S := fun x hx => toS _ (T1 ⟨⟨x, mem_of_mem_localRing X.C₂ hx⟩, hx⟩)
  have hA2R : ∀ x ∈ A₂, x ∈ X.C₂.R := fun x hx => by
    rw [← SetLike.mem_coe, hC₂]; exact ⟨x, hx, 1, one_mem _, map_one _, (div_one x).symm⟩
  have hA2K : ∀ x ∈ A₂, x ∈ K := fun x hx => mem_of_mem_localRing X.C₂ (hA2R x hx)
  have hA2m : ∀ x ∈ A₂, ‖x‖ < 1 → x / ∏ i, C'.x i ∈ S := by
    intro x hx hx1
    have hxR := hA2R x hx
    have t := toS _ (T3' ⟨⟨x, mem_of_mem_localRing X.C₂ hxR⟩, hxR⟩)
    have m := hM ⟨⟨x, mem_of_mem_localRing X.C₂ hxR⟩, (X.h₃ true).le.1.1 hxR⟩ hx1
    have e : x / ∏ i, C'.x i = (x - ϑ (ofBase Z ⟨x, mem_of_mem_localRing X.C₂ hxR⟩)) / ∏ i, C'.x i +
        ϑ (ofBase Z ⟨x, mem_of_mem_localRing X.C₂ hxR⟩) / ∏ i, C'.x i := by ring
    rw [e]; exact add_mem t (hRS m)
  have hvar : ∀ l, parameterAndGaussVariables Z l ∈ S ∧ parameterAndGaussVariables Z l / ∏ i, C'.x i ∈ S := by
    intro l
    have h := h4 l; rw [hϑv l] at h
    refine ⟨?_, hRS h⟩
    have hne : ∏ i, C'.x i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => C'.valIndep.1 i)
    rw [← div_mul_cancel₀ (parameterAndGaussVariables Z l) hne]; exact hRS (mul_mem h hμC)
  have hx2MU : ∀ j, IsUnitTimesMonomial C' S (X.C₂.x j) := by
    intro j
    obtain ⟨y, hy, hy1, hxy⟩ := T2 ⟨⟨X.C₂.x j, secondChart_monomialCoordinates_mem j⟩, (X.C₂.x_mem j).1⟩ (isMonomial_monomialCoordinates X.C₂ j)
    obtain ⟨ε, e, hε, hε1, hϑx⟩ := h6 j
    refine ⟨ε * y, mul_mem (hRS hε) (toS _ hy), by rw [norm_mul, hε1, hy1, one_mul], e, ?_⟩
    have : ϑ (ofBase Z ⟨X.C₂.x j, secondChart_monomialCoordinates_mem j⟩) = ε * ∏ l, C'.x l ^ e l := hϑx
    have hxy' : X.C₂.x j = ϑ (ofBase Z ⟨X.C₂.x j, secondChart_monomialCoordinates_mem j⟩) * y := hxy
    show X.C₂.x j = _
    rw [hxy', this]; ring
  have hvMU : ∀ l, IsUnitTimesMonomial C' S (parameterAndGaussVariables Z l) := by
    intro l
    obtain ⟨ε, e, hε, hε1, hϑx⟩ := h7 l
    exact ⟨ε, hRS hε, hε1, e, by rw [← hϑv l]; exact hϑx⟩
  have hC2x : ∀ i, C₂'.x i ∈ S ∧ C₂'.x i / ∏ l, C'.x l ∈ S := by
    intro i
    obtain ⟨e, α, β, heR, he1, hx⟩ := hH1 i
    have heK : e ∈ K := mem_of_mem_localRing X.C₂ heR
    have gE : IsSpecializationTimesUnit ϑ S (ofBase Z ⟨e, heK⟩) := by
      have eth := specializationMap_apply_eq_fourthExtensionMap hB hc hΩ hk hj hϑ ⟨⟨e, heK⟩, (X.h₃ true).le.1.1 heR⟩ (ofBase Z ⟨e, heK⟩) rfl
      have hcl := (norm_fourthExtensionMap_polynomialConstants_sub_lt_one (Y := Y) hB hc hΩ hj c ⟨⟨e, heK⟩, (X.h₃ true).le.1.1 heR⟩).1
      rw [← eth] at hcl
      have hn : ‖ϑ (ofBase Z ⟨e, heK⟩)‖ = 1 := norm_eq_one_of_norm_sub_lt_one he1 hcl
      have hmem : ϑ (ofBase Z ⟨e, heK⟩) ∈ C'.R := hChartImageMem ⟨⟨e, heK⟩, (X.h₃ true).le.1.1 heR⟩ _ rfl
      have hne : ϑ (ofBase Z ⟨e, heK⟩) ≠ 0 := by intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
      refine ⟨e * (ϑ (ofBase Z ⟨e, heK⟩))⁻¹, mul_mem (hR2S e heR) (hSinv _ (hRS hmem) hn), ?_, ?_⟩
      · rw [norm_mul, norm_inv, hn, he1]; simp
      · show e = _; field_simp
    have gX : ∀ j, IsSpecializationTimesUnit ϑ S (x2L j) := by
      intro j
      obtain ⟨y, hy, hy1, hxy⟩ := T2 ⟨⟨X.C₂.x j, secondChart_monomialCoordinates_mem j⟩, (X.C₂.x_mem j).1⟩ (isMonomial_monomialCoordinates X.C₂ j)
      exact ⟨y, toS _ hy, hy1, hxy⟩
    have gV : ∀ l, IsSpecializationTimesUnit ϑ S (varElem Z l) := fun l => ⟨1, one_mem _, norm_one, by rw [mul_one, hϑv l]; rfl⟩
    have eL : cxL i = ofBase Z ⟨e, heK⟩ * (∏ j, x2L j ^ α j) * ∏ l, varElem Z l ^ β l := by
      apply Subtype.ext
      show C₂'.x i = (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (ofBase Z ⟨e, heK⟩ * (∏ j, x2L j ^ α j) * ∏ l, varElem Z l ^ β l)
      rw [map_mul, map_mul, map_prod, map_prod]; simp only [map_zpow₀]; exact hx
    have gC : IsSpecializationTimesUnit ϑ S (cxL i) := by
      rw [eL]
      exact IsSpecializationTimesUnit.mul ϑ S (IsSpecializationTimesUnit.mul ϑ S gE (IsSpecializationTimesUnit.prod ϑ S _ _ fun j _ => IsSpecializationTimesUnit.zpow ϑ S hSinv (gX j) (α j)))
        (IsSpecializationTimesUnit.prod ϑ S _ _ fun l _ => IsSpecializationTimesUnit.zpow ϑ S hSinv (gV l) (β l))
    obtain ⟨W, hW, -, hcx⟩ := gC
    have hcx' : C₂'.x i = ϑ (cxL i) * W := hcx
    have hne : ∏ i, C'.x i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => C'.valIndep.1 i)
    have hd : C₂'.x i / ∏ l, C'.x l = ϑ (cxL i) / (∏ l, C'.x l) * W := by rw [hcx']; ring
    refine ⟨?_, ?_⟩
    · have e2 : C₂'.x i = (ϑ (cxL i) / (∏ l, C'.x l) * ∏ l, C'.x l) * W := by
        rw [div_mul_cancel₀ _ hne]; exact hcx'
      rw [e2]; exact mul_mem (hRS (mul_mem (h5 i) hμC)) hW
    · rw [hd]; exact mul_mem (hRS (h5 i)) hW
  exact mem_localHenselization_of_isProductChart hS hS1 hSinv (fun x hx => hR2S x (hA2R x hx)) hA2m hA2K hvar hx2MU hvMU
    (fun e he _ => hR2S e he) hC2x hP hH1 hH2

end ProductChartMemLocalHenselization
end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
