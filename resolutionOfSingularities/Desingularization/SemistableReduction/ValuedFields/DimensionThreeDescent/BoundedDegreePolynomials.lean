import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ApproximationInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {A B : Type u} [Field A] [Field B] {σ : Type}

lemma map_mem_span (f : A →+* B) (I : Set (MvPolynomial σ A)) (Q : MvPolynomial σ A)
    (hQ : Q ∈ Submodule.span A I) :
    MvPolynomial.map f Q ∈ Submodule.span B (MvPolynomial.map f '' I) := by
  induction hQ using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hx

lemma finite_setOf_natDegree_le (m N : ℕ) : {α : Fin m →₀ ℕ | (α.sum fun _ e => e) ≤ N}.Finite := by
  apply (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin m => N)).subset
  intro α hα
  rw [Set.mem_Iic, Finsupp.le_def]
  intro i
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  refine le_trans ?_ hα
  by_cases hi : i ∈ α.support
  · exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

lemma natDegree_sum_le {R : Type u} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R)
    {N : ℕ} (h : ∀ i ∈ s, (f i).totalDegree ≤ N) : (∑ i ∈ s, f i).totalDegree ≤ N := by
  apply (MvPolynomial.mem_restrictTotalDegree σ N _).mp
  exact Submodule.sum_mem _ fun i hi => (MvPolynomial.mem_restrictTotalDegree σ N _).mpr (h i hi)
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (F : AffineSemistableModels.OrthogonalFrame T) (Δ : AffineSemistableModels.ReductionData F) (G : GlobalFrame p n P) (G' : GlobalFrame p j P)
  (tay' : T.K' →+* series j P) (htl : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
  (hte : ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x))

lemma natDegree_map_le {A B : Type u} [CommRing A] [CommRing B] {σ : Type} (f : A →+* B)
    (Q : MvPolynomial σ A) : (MvPolynomial.map f Q).totalDegree ≤ Q.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset f Q)

lemma closedBall_le_completion {x : P} (hx : x ∈ initialSet T) : x ∈ T.KK := by
  have : initialSet T ≤ T.KK.toSubring := Subring.closure_le.mpr (Set.union_subset (fun x hx => T.le₂ hx)
    (by rintro _ ⟨h, rfl⟩; exact T.L_le h))
  exact this hx

lemma eval_zero_coe (Q : MvPolynomial (Fin Δ.Fr.m) T.K') :
    ((MvPolynomial.eval₂ (inclusion T) (initialHeight T F Δ) Q : T.KK) : P) =
      MvPolynomial.eval₂ T.K'.subtype (fun l => η (F.h (Fin.cast Δ.em l))) Q :=
  coe_eval_inclusion T Q _

include hte in
theorem mem_of_ideal_eq_top (G₁ : MvPolynomial (Fin Δ.Fr.m) (firstExtensionField T G G'))
    (hG : G₁ ∈ Submodule.span (firstExtensionField T G G') (MvPolynomial.map (reducedThetaSeries T G G' tay' htl) '' Δ.Fr.I)) :
    G₁.totalDegree ≤ F.N ∧ MvPolynomial.eval₂ (firstExtensionField T G G').subtype (firstHeight T F Δ G) G₁ = 0 := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨G₀, hG₀, rfl⟩ := hx
    obtain ⟨hd, he⟩ := (Δ.I_eq G₀).1 (Submodule.subset_span hG₀)
    refine ⟨(natDegree_map_le _ _).trans hd, ?_⟩
    have := eval_map_substitution T G G' tay' htl hte G₀ (initialHeight T F Δ)
    change MvPolynomial.eval₂ _ (fun l => thetaSeries T G (initialHeight T F Δ l)) _ = 0
    rw [this]
    have h0' : MvPolynomial.eval₂ (inclusion T) (initialHeight T F Δ) G₀ = 0 := by
      apply Subtype.ext
      rw [eval_zero_coe]
      exact he
    rw [h0', map_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨(MvPolynomial.totalDegree_add x y).trans (max_le hx.1 hy.1), ?_⟩
    rw [MvPolynomial.eval₂_add, hx.2, hy.2, add_zero]
  | smul c x _ hx =>
    refine ⟨(MvPolynomial.totalDegree_smul_le c x).trans hx.1, ?_⟩
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval₂_mul, hx.2, mul_zero]
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
