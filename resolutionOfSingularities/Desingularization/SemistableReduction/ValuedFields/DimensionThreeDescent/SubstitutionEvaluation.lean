import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.OrthonormalBasisExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {R S : Type u} [CommRing R] [CommRing S] {σ : Type}

lemma eval₂_mem_subring (f : R →+* S) (g : σ → S) (A : Subring S) (hf : ∀ r, f r ∈ A)
    (hg : ∀ l, g l ∈ A) (Q : MvPolynomial σ R) : MvPolynomial.eval₂ f g Q ∈ A := by
  rw [MvPolynomial.eval₂_eq]
  exact A.sum_mem fun d _ => A.mul_mem (hf _) (A.prod_mem fun l _ => A.pow_mem (hg l) _)

lemma norm_eval₂_le {E : Type u} [NormedField E] [IsUltrametricDist E] (f : R →+* E) (g : σ → E)
    (Q : MvPolynomial σ R) (hf : ∀ d, ‖f (Q.coeff d)‖ ≤ 1) (hg : ∀ l, ‖g l‖ ≤ 1) :
    ‖MvPolynomial.eval₂ f g Q‖ ≤ 1 := by
  rw [MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  have h2 : ∏ l ∈ d.support, ‖g l ^ d l‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hg l)
  have h3 : 0 ≤ ∏ l ∈ d.support, ‖g l ^ d l‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  nlinarith [hf d, norm_nonneg (f (Q.coeff d))]
end

section
lemma finite_support_sum {ι M : Type*} [AddCommMonoid M] (S : Finset ι) (f : ι → M) :
    ∑ b ∈ S, f b = ∑ i : Fin S.card, f (S.equivFin.symm i) := by
  rw [← Finset.sum_coe_sort S f]
  exact Fintype.sum_equiv S.equivFin _ _ fun x => by simp
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P) (tay' : T.K' →+* series j P)
  (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) (hte : ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))

def inclusion : T.K' →+* T.KK := Subfield.inclusion T.le₂

include hte in
lemma substitution_comp : (firstExtensionField T G G').subtype.comp (reducedThetaSeries T G G' tay' htl) = (thetaSeries T G).comp (inclusion T) :=
  RingHom.ext fun x => restrictedTranslation_coe T G G' tay' htl hte x

include hte in
lemma eval_map_substitution {σ : Type} (Q : MvPolynomial σ T.K') (pt : σ → T.KK) :
    MvPolynomial.eval₂ (firstExtensionField T G G').subtype (fun l => thetaSeries T G (pt l))
      (MvPolynomial.map (reducedThetaSeries T G G' tay' htl) Q) = thetaSeries T G (MvPolynomial.eval₂ (inclusion T) pt Q) := by
  rw [MvPolynomial.eval₂_map, substitution_comp T G G' tay' htl hte, MvPolynomial.eval₂_comp_left]
  rfl

lemma coe_eval_inclusion {σ : Type} (Q : MvPolynomial σ T.K') (pt : σ → T.KK) :
    ((MvPolynomial.eval₂ (inclusion T) pt Q : T.KK) : P) =
      MvPolynomial.eval₂ T.K'.subtype (fun l => (pt l : P)) Q := by
  have := MvPolynomial.eval₂_comp_left T.KK.subtype (inclusion T) pt Q
  exact this

theorem isOrthogonal_finsetSum (hO : T.orthogonalComplement) (hbig : LargeAction k P) {ι : Type} (S : Finset ι) (y : ι → T.KK)
    (hy : ∀ s ∈ S, (y s : P) ∈ T.ambientAlgebra ∧ ‖y s‖ ≤ 1)
    (hyo : ∀ c : ι → P, (∀ s ∈ S, c s ∈ T.K') → ∀ s ∈ S, ‖c s‖ ≤ ‖∑ b ∈ S, c b * y b‖)
    (c : ι → G.E) (hc : ∀ s ∈ S, c s ∈ firstExtensionField T G G') (s : ι) (hs : s ∈ S) :
    ‖c s‖ ≤ ‖∑ b ∈ S, c b * thetaSeries T G (y b)‖ := by
  classical
  set e := S.equivFin
  have h1 := isOrthogonal_basis T G G' hO hbig (fun i => y (e.symm i)) (fun i => hy _ (e.symm i).2)
    (fun c' hc' b => by
      let c0 : ι → P := fun s => if h : s ∈ S then c' (e ⟨s, h⟩) else 0
      have hc0 : ∀ s ∈ S, c0 s ∈ T.K' := fun s h => by simp only [c0, dif_pos h]; exact hc' _
      have hsum : ∑ b ∈ S, c0 b * (y b : P) = ∑ i, c' i * (y (e.symm i) : P) := by
        rw [finite_support_sum]
        refine Fintype.sum_congr _ _ fun i => ?_
        simp only [c0, dif_pos (e.symm i).2, e, Subtype.coe_eta, Equiv.apply_symm_apply]
      have := hyo c0 hc0 _ (e.symm b).2
      simp only [c0, dif_pos (e.symm b).2] at this
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply] at this
      rw [← hsum]
      exact this)
    (fun i => c (e.symm i)) (fun i => hc _ (e.symm i).2) (e ⟨s, hs⟩)
  simp only [Equiv.symm_apply_apply] at h1
  rw [finite_support_sum S]
  exact h1
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
