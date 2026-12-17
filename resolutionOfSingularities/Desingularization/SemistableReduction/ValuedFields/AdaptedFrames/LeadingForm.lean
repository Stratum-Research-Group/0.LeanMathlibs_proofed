import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LowWeight
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LowWeightComposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {M : ℕ} {κ : Type u} [Field κ]

noncomputable def LeadingForm (l : (Fin M →₀ ℕ) →₀ κ) (G : MvPolynomial (Fin M) κ) : κ :=
  l.sum fun β c => c * coeff β G

lemma weight_lt_Y {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : CoordinateFrame I Cb) {j : Fin F.m} {w : ℕ} (hw : weight F.N (F.α j) < w) :
    F.y j ∈ restrictSupport κ (Swapped (M := M) F.N w) := by
  have e : F.y j = monomial (F.α j) 1 + (F.y j - monomial (F.α j) 1) := by ring
  rw [e]
  refine add_mem ?_ ((restrictSupport_mono κ ?_) (weight_lt_iff.mp (F.lead j)))
  · rw [mem_restrictSupport_iff]
    intro γ hγ
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset (Finset.mem_coe.mp hγ))]
    exact ⟨F.deg j, hw⟩
  · intro γ hγ; exact ⟨hγ.1, hγ.2.trans hw⟩

lemma linearIndependent {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : CoordinateFrame I Cb) : LinearIndependent κ fun i => (I.restrictScalars κ).mkQ (F.y i) := by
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
  have ht : ∀ j, t j ∈ restrictSupport κ (Swapped (M := M) F.N (weight F.N (F.α i₀))) := by
    intro j
    by_cases hj : j = i₀
    · subst hj
      simp only [t, if_true, inv_mul_cancel₀ hi₀, one_smul]
      exact weight_lt_iff.mp (F.lead _)
    · simp only [t, hj, if_false, sub_zero]
      rcases lt_or_gt_of_ne hj with h | h
      · exact Submodule.smul_mem _ _ (weight_lt_Y F (F.mono h))
      · rw [hgt j h, mul_zero, zero_smul]; exact zero_mem _
  apply F.min i₀ (-∑ j, t j)
  · exact weight_lt_iff.mpr (neg_mem (sum_mem fun j _ => ht j))
  · rw [sub_neg_eq_add, hsum, add_sub_cancel, smul_eq_C_mul]
    exact I.mul_mem_left _ hg

lemma exists_polynomial {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : CoordinateFrame I Cb) (i : Fin F.m) : ∃ f : MvPolynomial (Fin M) κ →ₗ[κ] κ,
      (∀ G ∈ I, f G = 0) ∧ ∀ j, f (F.y j) = if j = i then 1 else 0 := by
  classical
  have li := linearIndependent F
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

lemma exists_vector (N : ℕ) (f : MvPolynomial (Fin M) κ →ₗ[κ] κ) :
    ∃ l : (Fin M →₀ ℕ) →₀ κ, ∀ G, G.totalDegree ≤ N → LeadingForm l G = f G := by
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
  rw [LeadingForm, Finsupp.onFinset_sum _ (fun _ => zero_mul _)]
  have hsub : G.support ⊆ S := fun β hβ => hS β (totalDegree_le_iff.mp hG β hβ)
  conv_rhs => rw [G.as_sum, Finset.sum_subset hsub (fun β _ hβ => by
    rw [notMem_support_iff.mp hβ, monomial_zero])]
  rw [map_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [if_pos hβ, ← mul_one (coeff β G), ← smul_eq_mul (coeff β G), ← smul_monomial, map_smul,
    smul_eq_mul, mul_comm, mul_one]
  exact (smul_eq_mul _ _).symm

lemma exists_linearForm {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : CoordinateFrame I Cb) : ∃ l : Fin F.m → (Fin M →₀ ℕ) →₀ κ,
      (∀ i, ∀ G ∈ I, G.totalDegree ≤ F.N → LeadingForm (l i) G = 0) ∧
      ∀ i j, LeadingForm (l i) (F.y j) = if j = i then 1 else 0 := by
  choose f hf1 hf2 using exists_polynomial F
  choose l hl using fun i => exists_vector F.N (f i)
  refine ⟨l, fun i G hG hd => (hl i G hd).trans (hf1 i G hG), fun i j => ?_⟩
  rw [hl i _ ((weight_lt_iff.mpr (weight_lt_Y F (Nat.lt_succ_self _))).1), hf2]

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LowWeightComposition
