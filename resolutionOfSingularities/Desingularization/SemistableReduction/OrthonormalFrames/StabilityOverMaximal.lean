import Desingularization.SemistableReduction.OrthonormalFrames.SeparableFrobeniusPowers
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeparableStability
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions
open MvPolynomial

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}

lemma norm_digitMonomial_le_one (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) {a : ℕ} (D : Fin a → Fin j → Fin p) :
    ‖digitMonomial u D‖ ≤ 1 := by
  rw [digitMonomial, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun t _ => ?_
  rw [norm_pow, reducedMonomial, norm_prod]
  refine pow_le_one₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_pBasis_le_one hu i)

lemma norm_powerProduct_le_one (hw : ∀ i, ‖w i‖ ≤ 1) {a : ℕ} (J : Fin m → Fin (p ^ a)) : ‖powerProduct w J‖ ≤ 1 := by
  rw [powerProduct, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hw i)

end Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions

namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions

theorem stabilityOverMaximal_of_existsDenseOrthonormalFamily {p : ℕ} [Fact p.Prime] (hG : Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsDenseOrthonormalFamilyOfSeparable.{u} p) : StabilityOverMaximal.{u} p := by
  intro E _ _ _ _ _ K' F j m u w hsph hval hu hw hRF ⟨s, θs, hθs⟩
  classical
  set R := adjoinSubfield K' w with hRdef
  obtain ⟨D, f, a, θ, hfF, hspanf, hθsep, hT⟩ := exists_span_family_pow_mem_of_separable_mem (p := p) R F hRF θs hθs
  set Fs : Subfield E := K' ⊔ Subfield.closure (insert θ (Set.range w)) with hFs
  have hLeClosure : R ≤ Fs := sup_le_sup_left (Subfield.closure_mono (Set.subset_insert _ _)) K'
  have hθT : θ ∈ Fs := (le_sup_right : _ ≤ Fs) (Subfield.subset_closure (Set.mem_insert _ _))
  set K1 := Fs.topologicalClosure with hK1
  obtain ⟨r, β, -, hBD⟩ := hG E K' Fs K1 hsph
    (fun x hx => (hval x hx).imp fun y hy => ⟨hy.1, hy.2.1⟩)
    j m u w θ hu hw.2 hw.1 hθsep rfl rfl
  set q := p ^ a
  have hq : 0 < q := zero_lt_pow_char a
  choose ρβ hρβ using fun i => IsAlgClosed.exists_pow_nat_eq (β i) hq
  choose g0 hg0 using fun k : DigitIndex j m p a =>
    IsAlgClosed.exists_pow_nat_eq (digitMonomial u k.1 * powerProduct w k.2) hq
  let ι := Fin r × DigitIndex j m p a
  let eq := Fintype.equivFin ι
  let N := Fintype.card ι
  let g : Fin N → E := fun k => ρβ (eq.symm k).1 * g0 (eq.symm k).2
  have hg1 : ∀ k, ‖g k‖ ≤ 1 := by
    intro k
    have h1 : ‖g k‖ ^ q ≤ 1 ^ q := by
      rw [← norm_pow, mul_pow, hρβ, hg0, one_pow, norm_mul, norm_mul]
      exact mul_le_one₀ (hBD.1 _).2 (by positivity)
        (mul_le_one₀ (norm_digitMonomial_le_one hu _) (norm_nonneg _) (norm_powerProduct_le_one hw.1 _))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one hq.ne').1 h1
  have hsum : ∀ c : Fin N → E, ∑ k, c k * g k = ∑ x : ι, c (eq x) * (ρβ x.1 * g0 x.2) := by
    intro c
    rw [← eq.sum_comp]
    simp [g]
  have hgR : ∀ c : Fin N → E, (∀ k, c k ∈ R) → ∀ k, ‖c k‖ ≤ ‖∑ k', c k' * g k'‖ := by
    intro c hc k
    rw [hsum]
    have := norm_le_norm_sum_mul_root_of_mem_adjoinSubfield hu hw.1 β ρβ hρβ hBD.2.1 g0 hg0 (fun x => c (eq x)) (fun x => hc _)
      (eq.symm k)
    simpa using this
  have hdense : ∀ t, ∀ ε : ℝ, 0 < ε →
      ∃ c : Fin N → E, (∀ k, c k ∈ R) ∧ ‖f t - ∑ k, c k * g k‖ < ε := by
    intro t ε hε
    have hK1 : f t ^ q ∈ K1 := Subfield.le_topologicalClosure _ (hT Fs hLeClosure hθT t)
    obtain ⟨c, hcR, hc⟩ := exists_approx_sum_mul_root hu β ρβ hρβ g0 hg0 (f t)
      (fun ε hε => hBD.2.2 _ hK1 ε hε) ε hε
    refine ⟨fun k => c (eq.symm k), fun k => hcR _, ?_⟩
    rw [hsum]
    simpa using hc
  set Kc := R.topologicalClosure
  have hK : (Kc : Set E) = closure (R : Set E) := rfl
  have hgKc := norm_le_norm_linearCombination_of_closure R Kc hK g hg1 hgR
  choose b hb using fun t => exists_linearCombination_eq_of_approx R Kc hK g hgR (f t) (hdense t)
  exact exists_orthonormal_family_dense_span Kc R F (Subfield.le_topologicalClosure R) hRF (exists_norm_sub_lt_of_mem_closure R Kc hK) g hg1
    hgKc f hfF hspanf (Matrix.of fun t k => b t k) hb

end Desingularization.SemistableReduction.AffinoidFrames
