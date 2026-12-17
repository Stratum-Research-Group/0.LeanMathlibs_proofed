import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.WeightedGaussCompletion.DiscSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis MvPolynomial Cardinal
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm (residue residue_eq_isLocalRing_residue residue_mul residue_pow residue_sum exists_norm_le_one_residue_eq residue_ne_zero_iff_norm_eq_one residue_one)

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma residue_prod {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residue (∏ i ∈ s, f i) = ∏ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a s ha ih =>
    have hs : ‖∏ i ∈ s, f i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i hi => h i (by simp [hi]))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, residue_mul (h a (by simp)) hs,
      ih (fun i hi => h i (by simp [hi]))]

lemma exists_algebraicIndependent_of_max_card_lt {L : Type u} [Field L] (F : Subfield L) (hF : max #F ℵ₀ < #L) (m : ℕ) :
    ∃ ζ : Fin m → L, AlgebraicIndependent F ζ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F L
  have halg := hs.isAlgebraic
  have h1 := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin F (Set.range ((↑) : s → L))) L
  have h2 := Algebra.cardinalMk_adjoin_le F (Set.range ((↑) : s → L))
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hr : #(Set.range ((↑) : s → L)) < ℵ₀ :=
      (Cardinal.mk_range_le).trans_lt (Cardinal.lt_aleph0_of_finite s)
    have h3 : #F ⊔ #(Set.range ((↑) : s → L)) ⊔ ℵ₀ ≤ max #F ℵ₀ :=
      sup_le (sup_le (le_max_left _ _) (hr.le.trans (le_max_right _ _))) (le_max_right _ _)
    have hle : #L ≤ max #F ℵ₀ := h1.trans (max_le (h2.trans h3) (le_max_right _ _))
    exact absurd hF (not_lt.2 hle)
  obtain ⟨e⟩ : Nonempty (Fin m ↪ s) := ⟨Fin.valEmbedding.trans (Infinite.natEmbedding s)⟩
  exact ⟨_, hs.1.comp e e.injective⟩

theorem exists_gaussPoint_of_card_lt (N : Subfield P) (hN : #N < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hω : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (m : ℕ) :
    ∃ z : Fin m → P, (∀ l, ‖z l‖ ≤ 1) ∧ ∀ G : MvPolynomial (Fin m) P, (∀ I, G.coeff I ∈ N) →
      ∀ I, ‖G.coeff I‖ ≤ ‖eval z G‖ := by
  classical
  let S : Set P := {x | x ∈ N ∧ ‖x‖ ≤ 1}
  let F : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := Subfield.closure (residue '' S)
  have hF : max #F ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    have hS : #S ≤ #N := Cardinal.mk_le_mk_of_subset (fun x hx => hx.1)
    have hcl := Subfield.cardinalMk_closure_le_max (residue '' S)
    exact max_lt (hcl.trans_lt (max_lt ((Cardinal.mk_image_le.trans hS).trans_lt hN) hω)) hω
  obtain ⟨ζ, hζ⟩ := exists_algebraicIndependent_of_max_card_lt F hF m
  choose z hz1 hz2 using fun l => exists_norm_le_one_residue_eq (ζ l)
  refine ⟨z, hz1, fun G hG I => ?_⟩
  by_cases hG0 : G = 0
  · simp [hG0]
  obtain ⟨I₀, hI₀, hmax⟩ := G.support.exists_max_image (fun I => ‖G.coeff I‖)
    (by rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hG0)
  set c := G.coeff I₀ with hc
  have hc0 : c ≠ 0 := mem_support_iff.1 hI₀
  have hle : ∀ J, ‖G.coeff J‖ ≤ ‖c‖ := by
    intro J
    by_cases hJ : J ∈ G.support
    · exact hmax J hJ
    · rw [notMem_support_iff.1 hJ, norm_zero]; exact norm_nonneg _
  let a : (Fin m →₀ ℕ) → P := fun J => c⁻¹ * G.coeff J
  have ha1 : ∀ J, ‖a J‖ ≤ 1 := by
    intro J; simp only [a, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hc0), mul_one]; exact hle J
  have haN : ∀ J, a J ∈ N := fun J => mul_mem (inv_mem (hG I₀)) (hG J)
  have hpow : ∀ l : Fin m, ∀ e : ℕ, ‖z l ^ e‖ ≤ 1 := fun l e => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz1 l)
  have hmono : ∀ J : Fin m →₀ ℕ, ‖J.prod fun l e => z l ^ e‖ ≤ 1 := by
    intro J; rw [Finsupp.prod, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun l _ => hpow l _)
  have hev : c⁻¹ * eval z G = ∑ J ∈ G.support, a J * J.prod fun l e => z l ^ e := by
    rw [eval_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => ?_
    simp only [a, Finsupp.prod]; ring
  have hterm : ∀ J ∈ G.support, ‖a J * J.prod fun l e => z l ^ e‖ ≤ 1 := fun J _ => by
    rw [norm_mul]; exact mul_le_one₀ (ha1 J) (norm_nonneg _) (hmono J)
  let q : (Fin m →₀ ℕ) → F :=
    fun J => ⟨residue (a J), Subfield.subset_closure ⟨a J, ⟨haN J, ha1 J⟩, rfl⟩⟩
  let Q : MvPolynomial (Fin m) F := ∑ J ∈ G.support, monomial J (q J)
  have hQ : Q.coeff I₀ = 1 := by
    simp only [Q, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single I₀ (fun J _ hJ => if_neg hJ) (fun h => absurd hI₀ h), if_pos rfl]
    apply Subtype.ext
    show residue (c⁻¹ * c) = _
    rw [inv_mul_cancel₀ hc0, residue_one]; rfl
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h, MvPolynomial.coeff_zero_apply] at hQ; exact zero_ne_one hQ
  have hres : residue (c⁻¹ * eval z G) = aeval ζ Q := by
    rw [hev, residue_sum _ _ hterm]
    simp only [Q, map_sum, aeval_monomial]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [residue_mul (ha1 J) (hmono J), Finsupp.prod, residue_prod _ _ (fun l _ => hpow l _),
      Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [residue_pow (hz1 l), hz2 l]
  have hne : residue (c⁻¹ * eval z G) ≠ 0 := by
    rw [hres]; intro h
    exact hQ0 (hζ (by rw [h, map_zero]))
  have hnorm1 : ‖c⁻¹ * eval z G‖ ≤ 1 := by
    rw [hev]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one hterm
  have h1 : ‖c⁻¹ * eval z G‖ = 1 := (residue_ne_zero_iff_norm_eq_one hnorm1).1 hne
  rw [norm_mul, norm_inv] at h1
  have hfin : ‖eval z G‖ = ‖c‖ := by
    field_simp at h1; linarith
  rw [hfin]; exact hle I

end
end Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry
