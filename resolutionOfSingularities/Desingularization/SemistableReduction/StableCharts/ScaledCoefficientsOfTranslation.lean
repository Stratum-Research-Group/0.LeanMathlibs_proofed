import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.TranslationPoleDivisibility
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace JetApproximation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_algebraMap_eq_one_of_largeField (hB : LargeField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
  show ‖algebraMap k Ω c‖₊ = 1
  rw [← NNReal.coe_eq_one, coe_nnnorm]
  exact hB.triv c hc

theorem exists_subalgebra_eq_localHenselization [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) {L : IntermediateField k Ω}
    (C : MonomialChart (normValuation Ω) L) {N : ℕ} (a : Fin N → Ω) (hGa : IsGaussTuple (normValuation Ω) L.val a 1) :
    ∃ S : Subalgebra k Ω, (S : Set Ω) = localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) ∧
      (∀ f ∈ C.R, f ∈ S) ∧ ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S := by
  have hw := normValuation_algebraMap_eq_one_of_largeField hB
  obtain ⟨C', hC', -⟩ := existsProductChart hw L C N a hGa
  obtain ⟨⟨S, hS, hRS, -, hinv⟩, -⟩ := chartHenselizationClosed_of_chartsIntegrallyClosed hw (Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw) (adjoinTuple L a) C'
  refine ⟨S, by rw [hS, hC']; exact StableToricRefinement.localHenselization_centerSubalgebra _ _, fun f hf => hRS ?_, hinv⟩
  rw [hC']
  exact StableToricRefinement.le_centerSubalgebra _ _ (Algebra.mem_sup_left hf)

theorem toAlgEquiv_monomialCoordinates_div_mem_and_inv_mem {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (Φ : IsometricFamily L a)
    (S : Subalgebra k Ω) (hSe : (S : Set Ω) = localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) (hSt : StableAt C a Φ.g) (i : Fin C.r) :
    Φ.g (C.x i) / C.x i ∈ S ∧ (Φ.g (C.x i) / C.x i)⁻¹ ∈ S := by
  have h1 : Φ.g (C.x i) / C.x i ∈ S := by
    have := hSt.2 i
    rw [← hSe] at this
    exact this
  refine ⟨h1, hinv _ h1 ?_⟩
  show ‖Φ.g (C.x i) / C.x i‖₊ = 1
  have hn : ‖Φ.g (C.x i)‖₊ = ‖C.x i‖₊ := Subtype.ext (Φ.iso _)
  rw [nnnorm_div, hn, div_self (nnnorm_ne_zero_iff.2 (C.valIndep.1 i))]

theorem toAlgEquiv_div_mem_of_isMonomial {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (Φ : IsometricFamily L a)
    (S : Subalgebra k Ω) (hSe : (S : Set Ω) = localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (hRS : ∀ f ∈ C.R, f ∈ S) (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) (hSt : StableAt C a Φ.g)
    {b : Ω} (hb : C.IsMonomial b) : Φ.g b / b ∈ S := by
  have gS : ∀ f ∈ S, Φ.g f ∈ S := fun f hf => by
    have hf' : f ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) := by
      rw [← hSe]; exact hf
    have := Set.mem_image_of_mem Φ.g hf'
    rw [hSt.1, ← hSe] at this
    exact this
  obtain ⟨u, huR, hu, m, rfl⟩ := hb
  have key : Φ.g (u * ∏ i, C.x i ^ m i) / (u * ∏ i, C.x i ^ m i) =
      (Φ.g u * u⁻¹) * ∏ i, (Φ.g (C.x i) / C.x i) ^ m i := by
    rw [map_mul, map_prod]
    simp only [map_zpow₀, div_zpow, Finset.prod_div_distrib]
    ring
  rw [key]
  refine mul_mem (mul_mem (gS u (hRS u huR)) (hinv u (hRS u huR) hu)) (prod_mem fun i _ => ?_)
  obtain ⟨h1, h2⟩ := toAlgEquiv_monomialCoordinates_div_mem_and_inv_mem C Φ S hSe hinv hSt i
  exact zpow_mem_of_inv_mem S h1 h2 (m i)

end JetApproximation

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem scaledCoeffsInChartOfStable_of_translationPoleDivisibility (hP : TranslationPoleDivisibility k Ω) : ScaledCoeffsInChartOfStable k Ω := by
  intro _ _ _ hB L N a A z j Φ C hGa hAx hFix hSt hA₀ hSg hz hz1
  obtain ⟨S, hSe, hRS, hinv⟩ := JetApproximation.exists_subalgebra_eq_localHenselization hB C a hGa
  have gS : ∀ f ∈ C.R, Φ.g f ∈ S := fun f hf => by
    have hf' : f ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) := by
      rw [← hSe]; exact hRS f hf
    have := Set.mem_image_of_mem Φ.g hf'
    rw [hSt.1, ← hSe] at this
    exact this
  have hP' := fun n μ hn hμ hμR hζ =>
    hP hB L N a A z j Φ C hGa hAx hFix hSt hA₀ hSg hz hz1 n μ hn hμ hμR hζ
  obtain ⟨A₀, -, hA₀S, hDen⟩ := hA₀
  have hbeta : ∀ b : L, (b : Ω) ∈ A₀ → C.IsMonomial (b : Ω) → ∀ e, z ^ e * A.coeff e b / b ∈ C.R :=
    fun b hbA hbM =>
      hP' b b (hA₀S hbA) hbM (hDen.1 hbA)
        (by rw [← hSe]; exact JetApproximation.toAlgEquiv_div_mem_of_isMonomial C Φ S hSe hRS hinv hSt hbM)
  refine ⟨fun f hf e => ?_, fun i f hf e => ?_⟩
  · obtain ⟨b, hbA, hbM, hfb⟩ := hDen.2 _ hf
    set bL : L := ⟨b, ScaledCoeffsInChartIffBall.mem_of_mem_localRing C (hDen.1 hbA)⟩ with hbL
    have hb0 : (b : Ω) ≠ 0 := JetApproximation.ne_zero_of_isMonomial C hbM
    have hn : (((f * bL : L)) : Ω) = f * b := rfl
    have hν := hP' (f * bL) b (by rw [hn]; exact hA₀S hfb) hbM (hDen.1 hbA) (by
      rw [← hSe, hn, map_mul, mul_div_assoc]
      exact mul_mem (gS f hf) (JetApproximation.toAlgEquiv_div_mem_of_isMonomial C Φ S hSe hRS hinv hSt hbM))
    refine JetApproximation.coeff_mem_of_convolution_mem_of_constantCoeff_one C.R (fun e => z ^ e * A.coeff e f) (fun e => z ^ e * A.coeff e bL / b)
      (fun e => z ^ e * A.coeff e (f * bL) / b) ?_ (hbeta bL hbA hbM) hν (fun e => ?_) e
    · simp only [pow_zero, one_mul, ScaledCoeffsInChartIffBall.coeff_zero]
      exact div_self hb0
    · have := JetApproximation.scaledCoeff_mul_div_mul_eq_sum_antidiagonal A z 1 b f bL e
      simp only [one_mul, div_one] at this
      exact this
  · have hxR : C.x i ∈ C.R := (C.x_mem i).1
    obtain ⟨b, hbA, hbM, hfb⟩ := hDen.2 _ hxR
    set bL : L := ⟨b, ScaledCoeffsInChartIffBall.mem_of_mem_localRing C (hDen.1 hbA)⟩ with hbL
    have hb0 : (b : Ω) ≠ 0 := JetApproximation.ne_zero_of_isMonomial C hbM
    have hn : (((f * bL : L)) : Ω) = C.x i * b := by rw [← hf]; rfl
    have hμ : C.IsMonomial (C.x i * b) := JetApproximation.isMonomial_mul C (JetApproximation.isMonomial_monomialCoordinates C i) hbM
    have hν := hP' (f * bL) (C.x i * b) (by rw [hn]; exact hA₀S hfb) hμ
      (mul_mem hxR (hDen.1 hbA)) (by
      rw [← hSe, hn, map_mul, mul_div_mul_comm]
      exact mul_mem (JetApproximation.toAlgEquiv_monomialCoordinates_div_mem_and_inv_mem C Φ S hSe hinv hSt i).1
        (JetApproximation.toAlgEquiv_div_mem_of_isMonomial C Φ S hSe hRS hinv hSt hbM))
    refine JetApproximation.coeff_mem_of_convolution_mem_of_constantCoeff_one C.R (fun e => z ^ e * A.coeff e f / C.x i)
      (fun e => z ^ e * A.coeff e bL / b)
      (fun e => z ^ e * A.coeff e (f * bL) / (C.x i * b)) ?_ (hbeta bL hbA hbM) hν (fun e => ?_) e
    · simp only [pow_zero, one_mul, ScaledCoeffsInChartIffBall.coeff_zero]
      exact div_self hb0
    · exact JetApproximation.scaledCoeff_mul_div_mul_eq_sum_antidiagonal A z (C.x i) b f bL e

end Desingularization.SemistableReduction.FormalFlows
