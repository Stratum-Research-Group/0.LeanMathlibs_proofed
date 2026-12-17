import Desingularization.SemistableReduction.WeightedGaussCompletion.ResiduePolynomial
import Mathlib
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

theorem residue_prod {K : Type u} [NormedField K] [IsUltrametricDist K] {ι : Type*}
    (s : Finset ι) (f : ι → K) (h : ∀ j ∈ s, ‖f j‖ ≤ 1) :
    ‖∏ j ∈ s, f j‖ ≤ 1 ∧ residue (∏ j ∈ s, f j) = ∏ j ∈ s, residue (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, norm_mul, residue_mul ha' h1, h2]
    exact ⟨mul_le_one₀ ha' (norm_nonneg _) h1, rfl⟩

theorem residue_eval₂_eq_aeval_residue {K : Type u} [NormedField K] [IsUltrametricDist K] (K' : Subfield K)
    {σ : Type*} [Fintype σ] (G : MvPolynomial σ K') (Gb : MvPolynomial σ (residueSubfield K')) (z : σ → K)
    (hz : ∀ s, ‖z s‖ ≤ 1) (hG : ∀ d, ‖((G.coeff d : K') : K)‖ ≤ 1)
    (hc : ∀ d, ((Gb.coeff d : residueSubfield K') : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = residue ((G.coeff d : K') : K)) :
    ‖MvPolynomial.eval₂ K'.subtype z G‖ ≤ 1 ∧
      residue (MvPolynomial.eval₂ K'.subtype z G) = MvPolynomial.aeval (fun s => residue (z s)) Gb := by
  classical
  set S := G.support ∪ Gb.support
  have hmon : ∀ d : σ →₀ ℕ, ‖∏ s, z s ^ d s‖ ≤ 1 ∧
      residue (∏ s, z s ^ d s) = ∏ s, residue (z s) ^ d s := by
    intro d
    obtain ⟨h1, h2⟩ := residue_prod Finset.univ (fun s => z s ^ d s)
      (fun s _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz s))
    refine ⟨h1, ?_⟩
    rw [h2]
    exact Finset.prod_congr rfl fun s _ => residue_pow (hz s) _
  have hterm : ∀ d, ‖((G.coeff d : K') : K) * ∏ s, z s ^ d s‖ ≤ 1 := fun d => by
    rw [norm_mul]
    exact mul_le_one₀ (hG d) (norm_nonneg _) (hmon d).1
  have e1 : MvPolynomial.eval₂ K'.subtype z G =
      ∑ d ∈ S, ((G.coeff d : K') : K) * ∏ s, z s ^ d s := by
    rw [MvPolynomial.eval₂_eq']
    apply Finset.sum_subset Finset.subset_union_left
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.1 hd]
    simp
  have e2 : MvPolynomial.aeval (fun s => residue (z s)) Gb =
      ∑ d ∈ S, ((Gb.coeff d : residueSubfield K') : Desingularization.NonarchimedeanAnalysis.NormResidueField K) * ∏ s, residue (z s) ^ d s := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Finset.sum_subset Finset.subset_union_right
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.1 hd]
    simp
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact norm_sum_le_of_norm_le _ _ zero_le_one fun d _ => hterm d
  · rw [e1, e2, residue_sum _ _ fun d _ => hterm d]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [residue_mul (hG d) (hmon d).1, (hmon d).2, hc d]

noncomputable def mapCoeffs {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R → S)
    (p : MvPolynomial σ R) : MvPolynomial σ S :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (f (p.coeff d))

theorem mapCoeffs_coeff {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R → S)
    (hf0 : f 0 = 0) (p : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (mapCoeffs f p).coeff d = f (p.coeff d) := by
  classical
  unfold mapCoeffs
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ p.support
  · rw [Finset.sum_eq_single d (fun b _ hb => if_neg hb) (fun h => absurd hd h), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun (h : b = d) => hd (h ▸ hb))),
      MvPolynomial.notMem_support_iff.1 hd, hf0]

theorem algebraicIndependent_residue_of_norm_coeff_le {K : Type u} [NormedField K] [IsUltrametricDist K] (K' : Subfield K) {m i : ℕ}
    (x : Fin m → K) (hx : ∀ a, ‖x a‖ ≤ 1) (Y : Fin i → MvPolynomial (Fin m) K')
    (hY : ∀ l β, ‖(((Y l).coeff β : K') : K)‖ ≤ 1)
    (hind : ∀ (G : MvPolynomial (Fin i) K') β, ‖((G.coeff β : K') : K)‖ ≤
      ‖MvPolynomial.eval₂ K'.subtype (fun l => MvPolynomial.eval₂ K'.subtype x (Y l)) G‖) :
    AlgebraicIndependent (residueSubfield K') (fun l => residue (MvPolynomial.eval₂ K'.subtype x (Y l))) ∧
      ∀ l, residue (MvPolynomial.eval₂ K'.subtype x (Y l)) ∈
        Algebra.adjoin (residueSubfield K') (Set.range fun a => residue (x a)) := by
  classical
  let f : K' → residueSubfield K' := fun c =>
    if h : ‖(c : K)‖ ≤ 1 then ⟨residue (c : K), residue_mem_residueSubfield c.2 h⟩ else 0
  have hf0 : f 0 = 0 := by
    apply Subtype.ext
    simp [f, residue_zero]
  have hY' : ∀ l, ‖MvPolynomial.eval₂ K'.subtype x (Y l)‖ ≤ 1 ∧
      residue (MvPolynomial.eval₂ K'.subtype x (Y l)) =
        MvPolynomial.aeval (fun a => residue (x a)) (mapCoeffs f (Y l)) := by
    intro l
    refine residue_eval₂_eq_aeval_residue K' (Y l) _ x hx (hY l) fun d => ?_
    rw [mapCoeffs_coeff f hf0]
    simp only [f]
    rw [dif_pos (hY l d)]
  refine ⟨?_, fun l => ?_⟩
  · rw [algebraicIndependent_iff]
    intro Gb hGb
    by_contra hne
    have hlift : ∀ c : residueSubfield K', ∃ z : K', ‖(z : K)‖ ≤ 1 ∧ residue (z : K) = (c : Desingularization.NonarchimedeanAnalysis.NormResidueField K) ∧
        (c = 0 → z = 0) := by
      intro c
      by_cases hc : c = 0
      · exact ⟨0, by simp, by rw [hc]; simp [residue_zero], fun _ => rfl⟩
      · obtain ⟨z, hzK, hz1, hzr⟩ := mem_residueSubfield.1 c.2
        exact ⟨⟨z, hzK⟩, hz1, hzr, fun h => absurd h hc⟩
    choose g hg1 hg2 hg3 using hlift
    have hg0 : g 0 = 0 := hg3 0 rfl
    let G : MvPolynomial (Fin i) K' := mapCoeffs g Gb
    have hGc : ∀ d, G.coeff d = g (Gb.coeff d) := fun d => mapCoeffs_coeff g hg0 Gb d
    obtain ⟨h1, h2⟩ := residue_eval₂_eq_aeval_residue K' G Gb (fun l => MvPolynomial.eval₂ K'.subtype x (Y l))
      (fun l => (hY' l).1) (fun d => by rw [hGc]; exact hg1 _) (fun d => by rw [hGc, hg2])
    have h3 : residue (MvPolynomial.eval₂ K'.subtype
        (fun l => MvPolynomial.eval₂ K'.subtype x (Y l)) G) = 0 := h2.trans hGb
    have hlt := (residue_eq_zero_iff h1).1 h3
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hne
    have hres : residue ((G.coeff d : K') : K) ≠ 0 := by
      rw [hGc, hg2]
      exact fun h => hd (Subtype.ext h)
    have hn1 := (residue_ne_zero_iff_norm_eq_one (by rw [hGc]; exact hg1 _)).1 hres
    have := hind G d
    rw [hn1] at this
    linarith
  · rw [(hY' l).2, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
