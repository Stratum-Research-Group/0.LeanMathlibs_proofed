import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.CoefficientMinors
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.FormSpace
open Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors
universe u
variable {R₀ K K' : Type u} [CommRing R₀] [Field K] [Algebra R₀ K] [Field K'] [Algebra R₀ K']
variable {ξ : Subalgebra R₀ K} {ρ : ξ →ₐ[R₀] K'} {c : ℕ} {y : Fin c → K}

theorem isMinimalGenerators_of_span_eq (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGenerators ξ y) {y' : Fin c → K} (hgen : nonUnits ξ = (Submodule.span ξ (Set.range y') : Set K)) :
    IsMinimalGenerators ξ y' := by
  classical
  refine ⟨hgen, fun w hw hmem => ?_⟩
  have ht : ∀ m, ∃ q : Fin c → ξ, y' m = ∑ l, (q l : K) * y l := fun m => by
    have hf : y' m ∈ nonUnits ξ := by rw [hgen]; exact Submodule.subset_span ⟨m, rfl⟩
    rw [hy.1] at hf
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
    exact ⟨q, by rw [← hq]; rfl⟩
  have hs : ∀ l, ∃ q : Fin c → ξ, y l = ∑ m, (q m : K) * y' m := fun l => by
    have hf := minGen_mem_nonUnits hy l
    rw [hgen] at hf
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
    exact ⟨q, by rw [← hq]; rfl⟩
  choose t ht using ht
  choose s hs using hs
  have hinv := residue_change_matrix_mul_eq_one hρ (y := y') (y' := y) hy s t hs ht
  have hinv' := mul_eq_one_comm.1 hinv
  let W : Fin c → ξ := fun l => ⟨w l, hw l⟩
  have h1 : ∀ m, ρ (∑ l, W l * t l m) = 0 := fun m => by
    have h2 := hy.2 (fun m => ((∑ l, W l * t l m : ξ) : K)) (fun m => (∑ l, W l * t l m : ξ).2) (by
      have : ∑ m, ((∑ l, W l * t l m : ξ) : K) * y m = ∑ l, w l * y' l := by
        simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [ht l, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc]
      rw [this]; exact hmem) m
    exact (hρ.2 _).2 h2.2
  have h3 : Matrix.vecMul (fun l => ρ (W l)) (Matrix.of fun l m => ρ (t l m)) = 0 := by
    funext m
    have := h1 m
    rw [map_sum] at this
    simp only [map_mul] at this
    simpa [Matrix.vecMul, dotProduct] using this
  have h4 : (fun l => ρ (W l)) = 0 := by
    have : Matrix.vecMul (fun l => ρ (W l)) ((Matrix.of fun l m => ρ (t l m)) * (Matrix.of fun l m => ρ (s l m))) = 0 := by
      rw [← Matrix.vecMul_vecMul, h3, Matrix.zero_vecMul]
    rwa [hinv', Matrix.vecMul_one] at this
  intro l
  exact ⟨hw l, (hρ.2 (W l)).1 (congrFun h4 l)⟩

theorem exists_span_minors_eq_span_singleton (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGenerators ξ y) (f : Fin c → K) (hf : ∀ l, f l ∈ nonUnits ξ) (S : Subalgebra R₀ K') :
    ∃ δ₀ : K', Submodule.span S (coefficientMinors ρ y (Set.range f)) = Submodule.span S {δ₀} := by
  classical
  choose α hα using fun l => exists_coef (ρ := ρ) hy (hf l)
  refine ⟨(Matrix.of α).det, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · rintro δ ⟨f', a, hfa, rfl⟩
    choose σ hσ using fun i => (hfa i).1
    have ha : Matrix.of a = (Matrix.of α).submatrix σ id := by
      ext i j
      have := coef_unique hρ hy (hfa i).2 (hσ i ▸ hα (σ i))
      simp [this]
    rw [ha]
    by_cases hinj : Function.Injective σ
    · have hb := Finite.injective_iff_bijective.1 hinj
      have := Matrix.det_permute (Equiv.ofBijective σ hb) (Matrix.of α)
      have e1 : ((Matrix.of α).submatrix σ id).det = (Equiv.Perm.sign (Equiv.ofBijective σ hb) : ℤ) * (Matrix.of α).det := by
        rw [← this]; rfl
      rw [e1]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective σ hb)) with h | h
      · rw [h]; simp only [Units.val_one, Int.cast_one, one_mul]
        exact Submodule.subset_span rfl
      · rw [h]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        exact Submodule.neg_mem _ (Submodule.subset_span rfl)
    · have : ∃ i j, σ i = σ j ∧ i ≠ j := by
        by_contra hcon
        exact hinj fun i j h => by_contra fun hne => hcon ⟨i, j, h, hne⟩
      obtain ⟨i, j, hij, hne⟩ := this
      rw [Matrix.det_zero_of_row_eq (M := (Matrix.of α).submatrix σ id) hne (by funext l; show Matrix.of α (σ i) l = Matrix.of α (σ j) l; rw [hij])]
      exact Submodule.zero_mem _
  · rintro _ rfl
    exact Submodule.subset_span ⟨f, α, fun i => ⟨⟨i, rfl⟩, hα i⟩, rfl⟩

theorem exists_mulInvSpan_singleton_eq_span (S : Subalgebra R₀ K') (δ₀ : K') : ∃ e : K', inverseMulSpan S {δ₀} = (Submodule.span S {e} : Set K') := by
  by_cases h0 : δ₀ = 0
  · refine ⟨0, ?_⟩
    show ((Submodule.span S _ : Submodule S K') : Set K') = _
    congr 1
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨δ, hδ, z, -, rfl⟩
      rw [Set.mem_singleton_iff.1 hδ, h0, mul_zero]; exact Submodule.zero_mem _
    · rintro _ rfl; exact Submodule.zero_mem _
  · refine ⟨1, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
    · have hxS := invProd_subset S _ hx
      have := Submodule.smul_mem (Submodule.span S {(1 : K')}) (⟨x, hxS⟩ : S) (Submodule.subset_span rfl)
      rwa [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
    · refine (Submodule.span_le.2 ?_ : Submodule.span S {(1 : K')} ≤ Submodule.span S _)
      rintro _ rfl
      refine Submodule.subset_span ⟨δ₀, rfl, δ₀⁻¹, ?_, (inv_mul_cancel₀ h0).symm⟩
      rintro _ rfl
      rw [inv_mul_cancel₀ h0]; exact S.one_mem

theorem exists_finite_subset_span_eq_of_isNoetherianRing {A : Subalgebra R₀ K} (hA : IsNoetherianRing A) {S : Set K} (hS : S ⊆ A) :
    ∃ T ⊆ S, T.Finite ∧ Submodule.span A T = Submodule.span A S := by
  have hle : Submodule.span A S ≤ Submodule.span A {(1 : K)} := Submodule.span_le.2 fun x hx => by
    have := Submodule.smul_mem (Submodule.span A {(1 : K)}) (⟨x, hS hx⟩ : A) (Submodule.subset_span rfl)
    rwa [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
  have hN : IsNoetherian A (Submodule.span A {(1 : K)}) := isNoetherian_span_of_finite A (Set.finite_singleton 1)
  have hfg := (isNoetherian_submodule.1 hN) _ hle
  obtain ⟨T, hT, hTs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 hfg
  exact ⟨T, hT, T.finite_toSet, hTs.symm⟩

end Desingularization.SemistableReduction.LevelIdeals.FormSpace
