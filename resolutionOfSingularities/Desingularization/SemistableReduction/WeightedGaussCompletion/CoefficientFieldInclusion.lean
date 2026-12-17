import Desingularization.SemistableReduction.WeightedGaussCompletion.BestApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

section
variable {R S : Type u} [CommRing R] [CommRing S] {σ : Type}

lemma eval₂_mem_subring (f : R →+* S) (g : σ → S) (A : Subring S) (hf : ∀ r, f r ∈ A)
    (hg : ∀ l, g l ∈ A) (Q : MvPolynomial σ R) : MvPolynomial.eval₂ f g Q ∈ A := by
  rw [MvPolynomial.eval₂_eq]
  refine A.sum_mem fun d _ => A.mul_mem (hf _) ?_
  exact A.prod_mem fun l _ => A.pow_mem (hg l) _

lemma norm_eval₂_le_one {E : Type u} [NormedField E] [IsUltrametricDist E] (f : R →+* E) (g : σ → E)
    (Q : MvPolynomial σ R) (hf : ∀ d, ‖f (Q.coeff d)‖ ≤ 1) (hg : ∀ l, ‖g l‖ ≤ 1) :
    ‖MvPolynomial.eval₂ f g Q‖ ≤ 1 := by
  rw [MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  have hle : ∏ l ∈ d.support, ‖g l ^ d l‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hg l)
  have hnn : 0 ≤ ∏ l ∈ d.support, ‖g l ^ d l‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  nlinarith [hf d, norm_nonneg (f (Q.coeff d))]
end

section
lemma sum_eq_sum_equivFin_symm {ι M : Type*} [AddCommMonoid M] (S : Finset ι) (f : ι → M) :
    ∑ b ∈ S, f b = ∑ i : Fin S.card, f (S.equivFin.symm i) := by
  rw [← Finset.sum_coe_sort S f]
  exact Fintype.sum_equiv S.equivFin _ _ fun x => by simp
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffinoidFrames.TangentSetting p η n 0 j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) (hte : ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))

def coeffFieldInclusion : T.K' →+* T.KK := Subfield.inclusion T.le₂

include hte in
lemma subtype_comp_thetaCoeffField : (extensionHomRange T G G').subtype.comp (thetaCoeffField T G G' tay' htl) = (taylorEmbedding T G).comp (coeffFieldInclusion T) :=
  RingHom.ext fun x => coe_thetaCoeffField T G G' tay' htl hte x

include hte in
lemma eval₂_map_thetaCoeffField {σ : Type} (Q : MvPolynomial σ T.K') (pt : σ → T.KK) :
    MvPolynomial.eval₂ (extensionHomRange T G G').subtype (fun l => taylorEmbedding T G (pt l))
      (MvPolynomial.map (thetaCoeffField T G G' tay' htl) Q) = taylorEmbedding T G (MvPolynomial.eval₂ (coeffFieldInclusion T) pt Q) := by
  rw [MvPolynomial.eval₂_map, subtype_comp_thetaCoeffField T G G' tay' htl hte, MvPolynomial.eval₂_comp_left]
  rfl

lemma coe_eval₂_coeffFieldInclusion {σ : Type} (Q : MvPolynomial σ T.K') (pt : σ → T.KK) :
    ((MvPolynomial.eval₂ (coeffFieldInclusion T) pt Q : T.KK) : P) =
      MvPolynomial.eval₂ T.K'.subtype (fun l => (pt l : P)) Q := by
  have h := MvPolynomial.eval₂_comp_left T.KK.subtype (coeffFieldInclusion T) pt Q
  exact h

theorem norm_le_norm_finset_sum_mul_taylorEmbedding (hO : T.OrthonormalPreserved) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {ι : Type} (S : Finset ι) (y : ι → T.KK)
    (hy : ∀ s ∈ S, (y s : P) ∈ T.adjoinClosure ∧ ‖y s‖ ≤ 1)
    (hyo : ∀ c : ι → P, (∀ s ∈ S, c s ∈ T.K') → ∀ s ∈ S, ‖c s‖ ≤ ‖∑ b ∈ S, c b * y b‖)
    (c : ι → G.E) (hc : ∀ s ∈ S, c s ∈ extensionHomRange T G G') (s : ι) (hs : s ∈ S) :
    ‖c s‖ ≤ ‖∑ b ∈ S, c b * taylorEmbedding T G (y b)‖ := by
  classical
  set e := S.equivFin
  have h1 := norm_le_norm_sum_mul_taylorEmbedding T G G' hO hbig (fun i => y (e.symm i)) (fun i => hy _ (e.symm i).2)
    (fun c' hc' b => by
      let c0 : ι → P := fun s => if h : s ∈ S then c' (e ⟨s, h⟩) else 0
      have hc0 : ∀ s ∈ S, c0 s ∈ T.K' := fun s h => by
        simp only [c0, dif_pos h]
        exact hc' _
      have hsum : ∑ b ∈ S, c0 b * (y b : P) = ∑ i, c' i * (y (e.symm i) : P) := by
        rw [sum_eq_sum_equivFin_symm]
        refine Fintype.sum_congr _ _ fun i => ?_
        simp only [c0, dif_pos (e.symm i).2, e, Subtype.coe_eta, Equiv.apply_symm_apply]
      have h2 := hyo c0 hc0 _ (e.symm b).2
      simp only [c0, dif_pos (e.symm b).2] at h2
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply] at h2
      rw [← hsum]
      exact h2)
    (fun i => c (e.symm i)) (fun i => hc _ (e.symm i).2) (e ⟨s, hs⟩)
  simp only [Equiv.symm_apply_apply] at h1
  rw [sum_eq_sum_equivFin_symm S]
  exact h1
end

end Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure
