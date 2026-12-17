import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ReductionSeminorm
import Mathlib
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

theorem lowDegree_residue_prod {K : Type u} [NormedField K] [IsUltrametricDist K] {ι : Type*}
    (s : Finset ι) (f : ι → K) (h : ∀ j ∈ s, ‖f j‖ ≤ 1) :
    ‖∏ j ∈ s, f j‖ ≤ 1 ∧ restriction (∏ j ∈ s, f j) = ∏ j ∈ s, restriction (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, norm_mul, residue_mul ha' h1, h2]
    exact ⟨mul_le_one₀ ha' (norm_nonneg _) h1, rfl⟩

theorem lowDegree_spec {K : Type u} [NormedField K] [IsUltrametricDist K] (K' : Subfield K)
    {σ : Type*} [Fintype σ] (G : MvPolynomial σ K') (Gb : MvPolynomial σ (residueSet K')) (z : σ → K)
    (hz : ∀ s, ‖z s‖ ≤ 1) (hG : ∀ d, ‖((G.coeff d : K') : K)‖ ≤ 1)
    (hc : ∀ d, ((Gb.coeff d : residueSet K') : residue K) = restriction ((G.coeff d : K') : K)) :
    ‖MvPolynomial.eval₂ K'.subtype z G‖ ≤ 1 ∧
      restriction (MvPolynomial.eval₂ K'.subtype z G) = MvPolynomial.aeval (fun s => restriction (z s)) Gb := by
  classical
  set S := G.support ∪ Gb.support
  have hmon : ∀ d : σ →₀ ℕ, ‖∏ s, z s ^ d s‖ ≤ 1 ∧ restriction (∏ s, z s ^ d s) = ∏ s, restriction (z s) ^ d s := by
    intro d
    obtain ⟨h1, h2⟩ := lowDegree_residue_prod Finset.univ (fun s => z s ^ d s)
      (fun s _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz s))
    refine ⟨h1, ?_⟩
    rw [h2]; exact Finset.prod_congr rfl fun s _ => residue_pow (hz s) _
  have hterm : ∀ d, ‖((G.coeff d : K') : K) * ∏ s, z s ^ d s‖ ≤ 1 := fun d => by
    rw [norm_mul]; exact mul_le_one₀ (hG d) (norm_nonneg _) (hmon d).1
  have e1 : MvPolynomial.eval₂ K'.subtype z G = ∑ d ∈ S, ((G.coeff d : K') : K) * ∏ s, z s ^ d s := by
    rw [MvPolynomial.eval₂_eq']
    apply Finset.sum_subset Finset.subset_union_left
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.1 hd]; simp
  have e2 : MvPolynomial.aeval (fun s => restriction (z s)) Gb =
      ∑ d ∈ S, ((Gb.coeff d : residueSet K') : residue K) * ∏ s, restriction (z s) ^ d s := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Finset.sum_subset Finset.subset_union_right
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.1 hd]; simp
  refine ⟨?_, ?_⟩
  · rw [e1]; exact Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.norm_sum_le _ _ zero_le_one fun d _ => hterm d
  · rw [e1, e2, residue_sum _ _ fun d _ => hterm d]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [residue_mul (hG d) (hmon d).1, (hmon d).2, hc d]

noncomputable def restrictedMap {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R → S)
    (p : MvPolynomial σ R) : MvPolynomial σ S :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (f (p.coeff d))

theorem lowDegree_map_C_coeff {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R → S)
    (hf0 : f 0 = 0) (p : MvPolynomial σ R) (d : σ →₀ ℕ) : (restrictedMap f p).coeff d = f (p.coeff d) := by
  classical
  unfold restrictedMap
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ p.support
  · rw [Finset.sum_eq_single d (fun b _ hb => if_neg hb) (fun h => absurd hd h), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun (h : b = d) => hd (h ▸ hb))),
      MvPolynomial.notMem_support_iff.1 hd, hf0]

theorem lowDegree_linearIndependent {K : Type u} [NormedField K] [IsUltrametricDist K] (K' : Subfield K) {m i : ℕ}
    (x : Fin m → K) (hx : ∀ a, ‖x a‖ ≤ 1) (Y : Fin i → MvPolynomial (Fin m) K')
    (hY : ∀ l β, ‖(((Y l).coeff β : K') : K)‖ ≤ 1)
    (hind : ∀ (G : MvPolynomial (Fin i) K') β, ‖((G.coeff β : K') : K)‖ ≤
      ‖MvPolynomial.eval₂ K'.subtype (fun l => MvPolynomial.eval₂ K'.subtype x (Y l)) G‖) :
    AlgebraicIndependent (residueSet K') (fun l => restriction (MvPolynomial.eval₂ K'.subtype x (Y l))) ∧
      ∀ l, restriction (MvPolynomial.eval₂ K'.subtype x (Y l)) ∈ Algebra.adjoin (residueSet K') (Set.range fun a => restriction (x a)) := by
  classical
  let f : K' → residueSet K' := fun c => if h : ‖(c : K)‖ ≤ 1 then ⟨restriction (c : K), residue_mem_subring c.2 h⟩ else 0
  have hf0 : f 0 = 0 := by
    apply Subtype.ext
    simp [f, residue_zero]
  have hY' : ∀ l, ‖MvPolynomial.eval₂ K'.subtype x (Y l)‖ ≤ 1 ∧
      restriction (MvPolynomial.eval₂ K'.subtype x (Y l)) =
        MvPolynomial.aeval (fun a => restriction (x a))
          (restrictedMap f (Y l)) := by
    intro l
    refine lowDegree_spec K' (Y l) _ x hx (hY l) fun d => ?_
    rw [lowDegree_map_C_coeff f hf0]
    simp only [f]; rw [dif_pos (hY l d)]
  refine ⟨?_, fun l => ?_⟩
  · rw [algebraicIndependent_iff]
    intro Gb hGb
    by_contra hne
    have hlift : ∀ c : residueSet K', ∃ z : K', ‖(z : K)‖ ≤ 1 ∧ restriction (z : K) = (c : residue K) ∧
        (c = 0 → z = 0) := by
      intro c
      by_cases hc : c = 0
      · exact ⟨0, by simp, by rw [hc]; simp [residue_zero], fun _ => rfl⟩
      · obtain ⟨z, hzK, hz1, hzr⟩ := mem_subring.1 c.2
        exact ⟨⟨z, hzK⟩, hz1, hzr, fun h => absurd h hc⟩
    choose g hg1 hg2 hg3 using hlift
    have hg0 : g 0 = 0 := hg3 0 rfl
    let G : MvPolynomial (Fin i) K' := restrictedMap g Gb
    have hGc : ∀ d, G.coeff d = g (Gb.coeff d) := fun d => lowDegree_map_C_coeff g hg0 Gb d
    obtain ⟨h1, h2⟩ := lowDegree_spec K' G Gb (fun l => MvPolynomial.eval₂ K'.subtype x (Y l))
      (fun l => (hY' l).1) (fun d => by rw [hGc]; exact hg1 _) (fun d => by rw [hGc, hg2])
    have h3 : restriction (MvPolynomial.eval₂ K'.subtype
        (fun l => MvPolynomial.eval₂ K'.subtype x (Y l)) G) = 0 := h2.trans hGb
    have hlt := (residue_eq_zero_iff h1).1 h3
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hne
    have hres : restriction ((G.coeff d : K') : K) ≠ 0 := by
      rw [hGc, hg2]; exact fun h => hd (Subtype.ext h)
    have hn1 := (residue_ne_zero_iff (by rw [hGc]; exact hg1 _)).1 hres
    have := hind G d
    rw [hn1] at this
    linarith
  · rw [(hY' l).2, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
