import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.BasePointConstruction
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.InitialEndomorphismData
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (F : AffineSemistableModels.OrthogonalFrame T) (Δ : AffineSemistableModels.ReductionData F) (G : GlobalFrame p n P) (G' : GlobalFrame p j P)
  (tay' : T.K' →+* series j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))
  {z : Fin j → T.K'} (d : InitialEndomorphismData T F Δ z)

noncomputable def initialWeight (l : Fin d.i) : T.KK := MvPolynomial.eval₂ (inclusion T) (basePoint T F Δ) (d.Y l)

lemma coe_basePoint_eq (a : Fin Δ.Fr.m) :
    (basePoint T F Δ a : P) = ∑ l', (Δ.Fr.M a l' : P) * η (F.h (Fin.cast Δ.em l')) := by
  rw [basePoint]; push_cast; rfl

lemma coe_initialVector (l : Fin d.i) : (initialWeight T F Δ d l : P) = MvPolynomial.eval₂ T.K'.subtype
    (fun a => ∑ l', (Δ.Fr.M a l' : P) * η (F.h (Fin.cast Δ.em l'))) (d.Y l) := by
  rw [initialWeight, coe_eval_inclusion]
  congr 1
  funext a; exact coe_basePoint_eq T F Δ a

lemma initialVector_mem_closedBall (l : Fin d.i) : (initialWeight T F Δ d l : P) ∈ initialSet T := by
  rw [initialWeight, coe_eval_inclusion]
  exact eval₂_mem_subring _ _ _ (fun r => subfield_subset_closedBall T r.2) (fun a => basePoint_mem_closedBall T F Δ a) _

lemma norm_initialVector_le (l : Fin d.i) : ‖initialWeight T F Δ d l‖ ≤ 1 := by
  change ‖(initialWeight T F Δ d l : P)‖ ≤ 1
  rw [initialWeight, coe_eval_inclusion]
  exact norm_eval₂_le _ _ _ (fun β => d.Y_le l β) (fun a => norm_basePoint_le T F Δ a)

include hte in
theorem approximation_induction (hO : T.orthogonalComplement) (hbig : LargeAction k P) (G₁ : MvPolynomial (Fin d.i) (firstExtensionField T G G'))
    (β : Fin d.i →₀ ℕ) : ‖G₁.coeff β‖ ≤ ‖MvPolynomial.eval₂ (firstExtensionField T G G').subtype
      (fun l => MvPolynomial.eval₂ (firstExtensionField T G G').subtype (fun a => ∑ l',
        ((Δ.Fr.M.map (reducedThetaSeries T G G' tay' htl) a l' : firstExtensionField T G G') : G.E) * firstHeight T F Δ G l')
        (MvPolynomial.map (reducedThetaSeries T G G' tay' htl) (d.Y l))) G₁‖ := by
  classical
  by_cases hβ : β ∈ G₁.support
  swap
  · rw [MvPolynomial.notMem_support_iff.mp hβ, norm_zero]; exact norm_nonneg _
  simp_rw [nextPoint_eq T F Δ G G' tay' htl hte]
  simp_rw [eval_map_substitution T G G' tay' htl hte]
  rw [MvPolynomial.eval₂_eq]
  set y : (Fin d.i →₀ ℕ) → T.KK := fun b => ∏ i ∈ b.support, initialWeight T F Δ d i ^ b i with hy
  have e : ∀ b, (∏ i ∈ b.support, thetaSeries T G (MvPolynomial.eval₂ (inclusion T) (basePoint T F Δ) (d.Y i)) ^ b i) =
      thetaSeries T G (y b) := fun b => by rw [hy, map_prod]; simp only [map_pow]; rfl
  simp_rw [e]
  refine isOrthogonal_finsetSum T G G' hO hbig G₁.support y (fun s _ => ⟨?_, ?_⟩) ?_ (fun b => ((G₁.coeff b : firstExtensionField T G G') : G.E))
    (fun b _ => (G₁.coeff b).2) β hβ
  · apply closedBall_subset_algebraic
    rw [hy]; push_cast
    exact (initialSet T).prod_mem fun i _ => (initialSet T).pow_mem (initialVector_mem_closedBall T F Δ d i) _
  · rw [hy, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_initialVector_le T F Δ d i)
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
    rw [coe_initialVector]
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
