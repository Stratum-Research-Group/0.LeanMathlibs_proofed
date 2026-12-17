import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {K : Type u} [Field K]

lemma coeff_mul_map_intCast_mem {n : ℕ} (M : AddSubgroup K) {F : MvPowerSeries (Fin n) K} (hF : ∀ d, coeff d F ∈ M)
    (Q : MvPowerSeries (Fin n) ℤ) : ∀ d, coeff d (F * map (Int.castRingHom K) Q) ∈ M := by
  classical
  intro d
  rw [coeff_mul]
  refine AddSubgroup.sum_mem _ fun x _ => ?_
  rw [coeff_map, eq_intCast, mul_comm, ← zsmul_eq_mul]
  exact AddSubgroup.zsmul_mem _ (hF _) _

lemma coeff_aeval_X_sub_one_mem {n : ℕ} (M : AddSubgroup K) (Q : MvPolynomial (Fin n) K)
    (hQ : ∀ d, Q.coeff d ∈ M) :
    ∀ d, (MvPolynomial.aeval (fun i => (MvPolynomial.X i - 1 : MvPolynomial (Fin n) K)) Q).coeff d ∈ M := by
  classical
  intro d
  rw [Q.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine AddSubgroup.sum_mem _ fun v _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
  have e : (v.prod fun i k => ((MvPolynomial.X i - 1 : MvPolynomial (Fin n) K)) ^ k) =
      MvPolynomial.map (Int.castRingHom K) (v.prod fun i k => ((MvPolynomial.X i - 1 : MvPolynomial (Fin n) ℤ)) ^ k) := by
    simp [Finsupp.prod, map_prod]
  rw [e, MvPolynomial.coeff_map, eq_intCast, mul_comm, ← zsmul_eq_mul]
  exact AddSubgroup.zsmul_mem _ (hQ _) _

lemma aeval_X_sub_one_prod_one_add_X_pow {n : ℕ} (e : Fin n → ℕ) :
    MvPolynomial.aeval (fun i => (MvPolynomial.X i - 1 : MvPolynomial (Fin n) K))
      (∏ i, (1 + MvPolynomial.X i) ^ e i : MvPolynomial (Fin n) K) = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [MvPolynomial.monomial_eq]
  simp [map_prod, Finsupp.prod_fintype]

lemma coe_prod_one_add_X_pow {n : ℕ} (e : Fin n → ℕ) :
    ((∏ i, (1 + MvPolynomial.X i) ^ e i : MvPolynomial (Fin n) K) : MvPowerSeries (Fin n) K) = prodOneAddXPow K e := by
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
  simp [prodOneAddXPow]

lemma mem_of_coeff_sum_C_mul_character_mem {n : ℕ} {ι : Type*} (M : AddSubgroup K) (s : Finset ι) (c : ι → K) (w : ι → Fin n → ℤ)
    (hw : Set.InjOn w s) (h : ∀ d, coeff d (∑ l ∈ s, C (c l) * character K (w l)) ∈ M) : ∀ l ∈ s, c l ∈ M := by
  classical
  set Mv : Fin n → ℕ := fun i => ∑ l ∈ s, (-(w l i)).toNat with hMv
  have hle : ∀ l ∈ s, ∀ i, (-(w l i)).toNat ≤ Mv i := fun l hl i =>
    Finset.single_le_sum (f := fun l => (-(w l i)).toNat) (fun _ _ => Nat.zero_le _) hl
  set e : ι → Fin n → ℕ := fun l i => (w l i + Mv i).toNat with he
  have hP : ∀ l ∈ s, character K (w l) * prodOneAddXPow K Mv = prodOneAddXPow K (e l) := by
    intro l hl
    have h1 : Mv = (fun i => (-(w l i)).toNat) + (fun i => Mv i - (-(w l i)).toNat) := by
      funext i; have := hle l hl i; simp only [Pi.add_apply]; omega
    have h2 : (fun i => (w l i).toNat) + (fun i => Mv i - (-(w l i)).toNat) = e l := by
      funext i; have := hle l hl i; simp only [Pi.add_apply, he]; omega
    rw [h1, prodOneAddXPow_add, ← mul_assoc, character_mul_prodOneAddXPow, ← prodOneAddXPow_add, h2]
  have hF : ∀ d, coeff d (∑ l ∈ s, C (c l) * prodOneAddXPow K (e l)) ∈ M := by
    have := coeff_mul_map_intCast_mem M h (prodOneAddXPow ℤ Mv)
    rwa [map_prodOneAddXPow, Finset.sum_mul, Finset.sum_congr rfl (fun l hl => by rw [mul_assoc, hP l hl])] at this
  set Q : MvPolynomial (Fin n) K := ∑ l ∈ s, MvPolynomial.C (c l) * ∏ i, (1 + MvPolynomial.X i) ^ e l i
    with hQdef
  have hQ : (Q : MvPowerSeries (Fin n) K) = ∑ l ∈ s, C (c l) * prodOneAddXPow K (e l) := by
    rw [hQdef, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      coe_prod_one_add_X_pow, MvPolynomial.coe_C]
  have hQc : ∀ d, Q.coeff d ∈ M := fun d => by rw [← MvPolynomial.coeff_coe, hQ]; exact hF d
  have h2 := coeff_aeval_X_sub_one_mem M Q hQc
  have einj : ∀ l ∈ s, ∀ l' ∈ s, e l = e l' → l = l' := by
    intro l hl l' hl' hll
    apply hw hl hl'
    funext i
    have := congrFun hll i
    have a1 := hle l hl i
    have a2 := hle l' hl' i
    simp only [he] at this
    omega
  intro l hl
  have h3 := h2 (Finsupp.equivFunOnFinite.symm (e l))
  rw [hQdef, map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single l] at h3
  · rwa [map_mul, MvPolynomial.aeval_C, aeval_X_sub_one_prod_one_add_X_pow, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial, if_pos rfl, mul_one] at h3
  · intro l' hl' hne
    rw [map_mul, MvPolynomial.aeval_C, aeval_X_sub_one_prod_one_add_X_pow, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial, if_neg, mul_zero]
    intro hh
    exact hne (einj l' hl' l hl (Finsupp.equivFunOnFinite.symm.injective hh))
  · intro hl'; exact absurd hl hl'

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ}

theorem eq_span_isHomogeneous_of_mapsCoeffsInto (hG : CommutativeAlgebra.GradedSubalgebraProperties vk) {G : TorusGrading vk K j} {p : LocalPresentation vk K} {A : Subalgebra vk.integer K}
    {I : Set K} (hp : IsTorusPresentation G p) (hA : G.IsHomogeneousSubalgebra A) (hIA : I ⊆ A) (hI : span A I = I)
    (hK : MapsCoeffsInto p.τ I) : I = span A {f ∈ I | Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f} := by
  obtain ⟨h, hτ⟩ := expansion_eq_C_mul_character_of_isTorusPresentation hp
  have hIs : ((Submodule.span A I : Submodule A K) : Set K) = I := hI
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨s, c, hc, rfl⟩ := hG.decomp hA (hIA hf)
    have hinj : Set.InjOn (fun (l : Fin j → ℤ) (i : Fin p.N) => l (Fin.cast h i)) s := by
      intro l _ l' _ e
      funext x
      have := congrFun e (Fin.cast h.symm x)
      simpa using this
    have hmem : ∀ l ∈ s, c l ∈ (Submodule.span A I).toAddSubgroup := by
      refine mem_of_coeff_sum_C_mul_character_mem _ s c _ hinj (fun d => ?_)
      have := hK _ hf d
      rw [map_sum, Finset.sum_congr rfl (fun l _ => hτ l _ (hc l).1)] at this
      rw [Submodule.mem_toAddSubgroup, ← SetLike.mem_coe, hIs]
      exact this
    show _ ∈ ((Submodule.span A {f ∈ I | Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f} : Submodule A K) : Set K)
    refine (Submodule.span A _).sum_mem fun l hl => Submodule.subset_span ⟨?_, l, (hc l).1⟩
    have := hmem l hl
    rwa [Submodule.mem_toAddSubgroup, ← SetLike.mem_coe, hIs] at this
  · calc span A {f ∈ I | Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f} ⊆ span A I := Submodule.span_mono (fun x hx => hx.1)
      _ = I := hI

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties
