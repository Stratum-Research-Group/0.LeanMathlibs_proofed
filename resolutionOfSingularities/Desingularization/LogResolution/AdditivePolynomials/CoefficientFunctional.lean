import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.DiagonalLeadingTerm
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

variable {M : ℕ} {κ : Type u} [Field κ]

noncomputable def coeffFunctional (l : (Fin M →₀ ℕ) →₀ κ) (G : MvPolynomial (Fin M) κ) : κ :=
  l.sum fun β c => c * coeff β G

lemma basis_mem_restrictSupport_of_monomialWeight_lt {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : WeightEchelonBasis I Cb) {j : Fin F.m} {w : ℕ} (hw : monomialWeight F.N (F.α j) < w) :
    F.y j ∈ restrictSupport κ (lowWeightMonomials (M := M) F.N w) := by
  have e : F.y j = monomial (F.α j) 1 + (F.y j - monomial (F.α j) 1) := by ring
  rw [e]
  refine add_mem ?_ ((restrictSupport_mono κ ?_) (weightLt_iff_mem_restrictSupport.mp (F.lead j)))
  · rw [mem_restrictSupport_iff]
    intro γ hγ
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hγ))]
    exact ⟨F.deg j, hw⟩
  · intro γ hγ; exact ⟨hγ.1, hγ.2.trans hw⟩

lemma linearIndependent_mkQ_basis {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : WeightEchelonBasis I Cb) : LinearIndependent κ fun i => (I.restrictScalars κ).mkQ (F.y i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp_rw [← map_smul, ← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.restrictScalars_mem] at hg
  by_contra hne
  simp only [not_forall] at hne
  set s := Finset.univ.filter fun i => g i ≠ 0 with hsdef
  have hsn : s.Nonempty := by
    obtain ⟨i, hi⟩ := hne; exact ⟨i, by simp [hsdef, hi]⟩
  set i₀ := s.max' hsn
  have hi₀ : g i₀ ≠ 0 := by simpa [hsdef] using s.max'_mem hsn
  have hgt : ∀ j, i₀ < j → g j = 0 := by
    intro j hj; by_contra h
    exact absurd (s.le_max' j (by simp [hsdef, h])) (not_le.mpr hj)
  let t : Fin F.m → MvPolynomial (Fin M) κ := fun j =>
    ((g i₀)⁻¹ * g j) • F.y j - if j = i₀ then monomial (F.α i₀) 1 else 0
  have hsum : ∑ j, t j = (g i₀)⁻¹ • ∑ j, g j • F.y j - monomial (F.α i₀) 1 := by
    simp only [t, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.smul_sum, smul_smul]
  have ht : ∀ j, t j ∈ restrictSupport κ (lowWeightMonomials (M := M) F.N (monomialWeight F.N (F.α i₀))) := by
    intro j
    by_cases hj : j = i₀
    · subst hj
      simp only [t, if_true, inv_mul_cancel₀ hi₀, one_smul]
      exact weightLt_iff_mem_restrictSupport.mp (F.lead _)
    · simp only [t, hj, if_false, sub_zero]
      rcases lt_or_gt_of_ne hj with h | h
      · exact Submodule.smul_mem _ _ (basis_mem_restrictSupport_of_monomialWeight_lt F (F.mono h))
      · rw [hgt j h, mul_zero, zero_smul]; exact zero_mem _
  apply F.min i₀ (-∑ j, t j)
  · exact weightLt_iff_mem_restrictSupport.mpr (neg_mem (sum_mem fun j _ => ht j))
  · rw [sub_neg_eq_add, hsum, add_sub_cancel, smul_eq_C_mul]
    exact I.mul_mem_left _ hg

lemma exists_functional_vanishing_on_ideal_dual_to_basis {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : WeightEchelonBasis I Cb) (i : Fin F.m) : ∃ f : MvPolynomial (Fin M) κ →ₗ[κ] κ,
      (∀ G ∈ I, f G = 0) ∧ ∀ j, f (F.y j) = if j = i then 1 else 0 := by
  classical
  have li := linearIndependent_mkQ_basis F
  obtain ⟨h, hh⟩ := LinearMap.exists_extend ((Finsupp.lapply i).comp li.repr)
  refine ⟨h.comp (I.restrictScalars κ).mkQ, ?_, ?_⟩
  · intro G hG
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.restrictScalars_mem _ _ _).mpr hG), map_zero]
  · intro j
    have hmem : (I.restrictScalars κ).mkQ (F.y j) ∈
        Submodule.span κ (Set.range fun i => (I.restrictScalars κ).mkQ (F.y i)) :=
      Submodule.subset_span ⟨j, rfl⟩
    have := LinearMap.congr_fun hh ⟨_, hmem⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      li.repr_eq_single j _ rfl, Finsupp.lapply_apply, Finsupp.single_apply] at this
    rw [LinearMap.comp_apply, this]

lemma exists_coeffFunctional_eq_of_totalDegree_le (N : ℕ) (f : MvPolynomial (Fin M) κ →ₗ[κ] κ) :
    ∃ l : (Fin M →₀ ℕ) →₀ κ, ∀ G, G.totalDegree ≤ N → coeffFunctional l G = f G := by
  classical
  set S := (Finset.range (N+1)).biUnion fun n => (Finset.univ : Finset (Fin M)).finsuppAntidiag n
  have hS : ∀ β : Fin M →₀ ℕ, β.degree ≤ N → β ∈ S := by
    intro β hβ
    refine Finset.mem_biUnion.mpr ⟨β.degree, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨(Finsupp.degree_eq_sum β).symm, Finset.subset_univ _⟩
  refine ⟨Finsupp.onFinset S (fun β => if β ∈ S then f (monomial β 1) else 0)
    (by intro β h; by_contra hb; simp [hb] at h), ?_⟩
  intro G hG
  rw [coeffFunctional, Finsupp.onFinset_sum _ (fun _ => zero_mul _)]
  have hsub : G.support ⊆ S := fun β hβ => hS β (totalDegree_le_iff_forall_degree_le.mp hG β hβ)
  conv_rhs => rw [G.as_sum, Finset.sum_subset hsub (fun β _ hβ => by
    rw [notMem_support_iff.mp hβ, monomial_zero])]
  rw [map_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [if_pos hβ, ← mul_one (coeff β G), ← smul_eq_mul (coeff β G), ← smul_monomial, map_smul,
    smul_eq_mul, mul_comm, mul_one]
  exact (smul_eq_mul _ _).symm

lemma exists_coeffFunctional_dual_to_basis {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : WeightEchelonBasis I Cb) : ∃ l : Fin F.m → (Fin M →₀ ℕ) →₀ κ,
      (∀ i, ∀ G ∈ I, G.totalDegree ≤ F.N → coeffFunctional (l i) G = 0) ∧
      ∀ i j, coeffFunctional (l i) (F.y j) = if j = i then 1 else 0 := by
  choose f hf1 hf2 using exists_functional_vanishing_on_ideal_dual_to_basis F
  choose l hl using fun i => exists_coeffFunctional_eq_of_totalDegree_le F.N (f i)
  refine ⟨l, fun i G hG hd => (hl i G hd).trans (hf1 i G hG), fun i j => ?_⟩
  rw [hl i _ ((weightLt_iff_mem_restrictSupport.mpr (basis_mem_restrictSupport_of_monomialWeight_lt F (Nat.lt_succ_self _))).1), hf2]

end Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm
