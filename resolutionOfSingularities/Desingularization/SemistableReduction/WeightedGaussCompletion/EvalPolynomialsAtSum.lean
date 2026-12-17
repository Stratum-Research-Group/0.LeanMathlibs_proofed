import Desingularization.SemistableReduction.WeightedGaussCompletion.AdjoinImageSubring
import Desingularization.SemistableReduction.WeightedGaussCompletion.SeparableTranscendenceData
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (F : AffinoidFrames.OrthonormalFlagFrame T) (Δ : AffinoidFrames.FramedDatum F) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  {z : Fin j → T.K'} (d : SeparableTranscendenceData T F Δ z)

noncomputable def evalPolynomialsAtSum (l : Fin d.i) : T.KK := MvPolynomial.eval₂ (coeffFieldInclusion T) (matrixGenSum T F Δ) (d.Y l)

lemma coe_matrixGenSum_eq_sum (a : Fin Δ.Fr.m) :
    (matrixGenSum T F Δ a : P) = ∑ l', (Δ.Fr.M a l' : P) * η (F.h (Fin.cast Δ.em l')) := by
  rw [matrixGenSum]; push_cast; rfl

lemma coe_evalPolynomialsAtSum (l : Fin d.i) : (evalPolynomialsAtSum T F Δ d l : P) = MvPolynomial.eval₂ T.K'.subtype
    (fun a => ∑ l', (Δ.Fr.M a l' : P) * η (F.h (Fin.cast Δ.em l'))) (d.Y l) := by
  rw [evalPolynomialsAtSum, coe_eval₂_coeffFieldInclusion]
  congr 1
  funext a; exact coe_matrixGenSum_eq_sum T F Δ a

lemma evalPolynomialsAtSum_mem_adjoinImageSubring (l : Fin d.i) : (evalPolynomialsAtSum T F Δ d l : P) ∈ adjoinImageSubring T := by
  rw [evalPolynomialsAtSum, coe_eval₂_coeffFieldInclusion]
  exact eval₂_mem_subring _ _ _ (fun r => mem_adjoinImageSubring_of_mem_coeffField T r.2) (fun a => matrixGenSum_mem_adjoinImageSubring T F Δ a) _

lemma norm_evalPolynomialsAtSum_le_one (l : Fin d.i) : ‖evalPolynomialsAtSum T F Δ d l‖ ≤ 1 := by
  change ‖(evalPolynomialsAtSum T F Δ d l : P)‖ ≤ 1
  rw [evalPolynomialsAtSum, coe_eval₂_coeffFieldInclusion]
  exact norm_eval₂_le_one _ _ _ (fun β => d.Y_le l β) (fun a => norm_matrixGenSum_le_one T F Δ a)

include hte in
theorem norm_coeff_le_norm_eval₂_polynomials (hO : T.OrthonormalPreserved) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (G₁ : MvPolynomial (Fin d.i) (extensionHomRange T G G'))
    (β : Fin d.i →₀ ℕ) : ‖G₁.coeff β‖ ≤ ‖MvPolynomial.eval₂ (extensionHomRange T G G').subtype
      (fun l => MvPolynomial.eval₂ (extensionHomRange T G G').subtype (fun a => ∑ l',
        ((Δ.Fr.M.map (thetaCoeffField T G G' tay' htl) a l' : extensionHomRange T G G') : G.E) * thetaGen T F Δ G l')
        (MvPolynomial.map (thetaCoeffField T G G' tay' htl) (d.Y l))) G₁‖ := by
  classical
  by_cases hβ : β ∈ G₁.support
  swap
  · rw [MvPolynomial.notMem_support_iff.mp hβ, norm_zero]; exact norm_nonneg _
  simp_rw [sum_map_matrix_mul_thetaGen_eq T F Δ G G' tay' htl hte]
  simp_rw [eval₂_map_thetaCoeffField T G G' tay' htl hte]
  rw [MvPolynomial.eval₂_eq]
  set y : (Fin d.i →₀ ℕ) → T.KK := fun b => ∏ i ∈ b.support, evalPolynomialsAtSum T F Δ d i ^ b i with hy
  have e : ∀ b, (∏ i ∈ b.support, taylorEmbedding T G (MvPolynomial.eval₂ (coeffFieldInclusion T) (matrixGenSum T F Δ) (d.Y i)) ^ b i) =
      taylorEmbedding T G (y b) := fun b => by rw [hy, map_prod]; simp only [map_pow]; rfl
  simp_rw [e]
  refine norm_le_norm_finset_sum_mul_taylorEmbedding T G G' hO hbig G₁.support y (fun s _ => ⟨?_, ?_⟩) ?_ (fun b => ((G₁.coeff b : extensionHomRange T G G') : G.E))
    (fun b _ => (G₁.coeff b).2) β hβ
  · apply mem_adjoinClosure_of_mem_adjoinImageSubring
    rw [hy]; push_cast
    exact (adjoinImageSubring T).prod_mem fun i _ => (adjoinImageSubring T).pow_mem (evalPolynomialsAtSum_mem_adjoinImageSubring T F Δ d i) _
  · rw [hy, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_evalPolynomialsAtSum_le_one T F Δ d i)
  · intro c hc s hs
    let c' : (Fin d.i →₀ ℕ) → T.K' := fun b => if h : b ∈ G₁.support then ⟨c b, hc b h⟩ else 0
    let Q : MvPolynomial (Fin d.i) T.K' := ∑ b ∈ G₁.support, MvPolynomial.monomial b (c' b)
    have hQc : Q.coeff s = c' s := by
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' G₁.support s, if_pos hs]
    have key := d.Y_ind Q s
    rw [hQc] at key
    simp only [c', dif_pos hs] at key
    refine key.trans (le_of_eq ?_)
    congr 1
    rw [show Q = ∑ b ∈ G₁.support, MvPolynomial.monomial b (c' b) from rfl, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [MvPolynomial.eval₂_monomial]
    simp only [c', dif_pos hb, hy]
    push_cast
    rw [Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [coe_evalPolynomialsAtSum]
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
