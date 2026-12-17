import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.TranslationCoordinates
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def SeriesPoleDivisibility : Prop := ∀ [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω →
  ∀ (L : IntermediateField k Ω) (C : MonomialChart (normValuation Ω) L) (N : ℕ) (a : Fin N → Ω) (j : Fin N), IsGaussTuple (normValuation Ω) L.val a 1 →
  ∀ z : Ω, z ∈ C.R → ‖z‖ < 1 → ∀ (d : ℕ → Ω) (s μ : Ω), (∀ e, d e ∈ C.R) → C.IsMonomial μ → μ ∈ C.R →
  HasSum (fun e => d e * (z * a j) ^ e) s →
  (∀ E, (s - ∑ e ∈ Finset.range E, d e * (z * a j) ^ e) / z ^ E ∈
    localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a))) →
  s / μ ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) → ∀ e, z ^ e * d e / μ ∈ C.R
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem translationPoleDivisibility_of_seriesPoleDivisibility (hS : SeriesPoleDivisibility k Ω) : TranslationPoleDivisibility k Ω := by
  intro _ _ _ hB L N a A z j Φ C hGa hAx hFix hSt hA₀ hSg hz hz1 n μ hn hμ hμR hζ e
  refine hS hB L C N a j hGa z hz hz1 (fun e => A.coeff e n) (Φ.g n) μ (fun e => hSg (A.Sg_co n e hn)) hμ hμR
    (hAx.1 n hn) ?_ hζ e
  have hw := JetApproximation.normValuation_algebraMap_eq_one_of_largeField hB
  obtain ⟨C', hC', -⟩ := existsProductChart hw L C N a hGa
  obtain ⟨⟨S, hS', hCS, -, hinv⟩, -⟩ := chartHenselizationClosed_of_chartsIntegrallyClosed hw (Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw) (adjoinTuple L a) C'
  have hSe : (S : Set Ω) = localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) := by
    rw [hS', hC']; exact StableToricRefinement.localHenselization_centerSubalgebra _ _
  have hRC : ∀ x ∈ C.R, x ∈ C'.R := fun x hx => by
    rw [hC']; exact StableToricRefinement.le_centerSubalgebra _ _ (Algebra.mem_sup_left hx)
  have hRS : ∀ x ∈ C.R, x ∈ S := fun x hx => hCS (hRC x hx)
  have hajC : a j ∈ C'.R := by
    rw [hC']; exact StableToricRefinement.le_centerSubalgebra _ _ (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨j, rfl⟩))
  intro E
  rw [← hSe]
  by_cases hz0 : z = 0
  · rcases Nat.eq_zero_or_pos E with rfl | hE
    · simp only [Finset.sum_range_zero, sub_zero, pow_zero, div_one]
      have hn' : (n : Ω) ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) := by
        rw [← hSe]; exact hRS _ (hSg hn)
      have := Set.mem_image_of_mem Φ.g hn'
      rw [hSt.1, ← hSe] at this; exact this
    · rw [hz0, zero_pow hE.ne', div_zero]; exact zero_mem _
  have hRle : ∀ x ∈ C.R, ‖x‖ ≤ 1 := fun x hx => ScaledCoeffsInChartIffBall.norm_le_one_of_mem_localRing C hx
  have haj1 : ‖a j‖ ≤ 1 := (LocalHenselianPoint.normValuation_eq_one_iff.1 (hGa.1 j)).le
  have hSgR : ∀ x ∈ A.Sg, x ∈ C.R := fun x hx => hSg hx
  have htt : ∀ i e, A.coeff e (A.tt i) ∈ C.R := fun i e => hSg (A.Sg_co _ e (A.tt_mem i))
  have hθSg : ((A.θ : L) : Ω) ∈ A.Sg := JetApproximation.mem_localSubalgebra_of_mem_adjoinTranslationCoordinates A (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hθ : ∀ e, A.coeff e A.θ ∈ C.R := fun e => hSg (A.Sg_co _ e hθSg)
  have T_tt : ∀ i, JetApproximation.TailsMem A Φ.g z (a j) S (A.tt i) := fun i => by
    obtain ⟨d, hd⟩ := A.poly i
    exact JetApproximation.tailsMem_of_hasSum_of_coeff_eq_zero C.R hRS hz hz0 (hCS hajC) (A.tt i) (htt i) d hd (hAx.1 _ (A.tt_mem i))
  have T_θ := JetApproximation.tailsMem_etaleGen hw A Φ.g Φ.iso z (a j) C' S hS' (fun x hx => hCS hx) C.R hRC hRle hz hz0 hz1
    hajC haj1 htt hθ (fun i => hAx.1 _ (A.tt_mem i)) (hAx.1 _ hθSg)
  have T_n := JetApproximation.tailsMem_of_mem_localSubalgebra A Φ.g Φ.iso z (a j) S C.R hRS hz hz0 (hCS hajC) hSgR hinv T_tt T_θ n hn E
  rw [JetApproximation.jet_eq_sum] at T_n
  exact T_n

theorem scaledCoeffsInChartOfStable_of_seriesPoleDivisibility (hS : SeriesPoleDivisibility k Ω) : ScaledCoeffsInChartOfStable k Ω :=
  scaledCoeffsInChartOfStable_of_translationPoleDivisibility (translationPoleDivisibility_of_seriesPoleDivisibility hS)

end Desingularization.SemistableReduction.FormalFlows
