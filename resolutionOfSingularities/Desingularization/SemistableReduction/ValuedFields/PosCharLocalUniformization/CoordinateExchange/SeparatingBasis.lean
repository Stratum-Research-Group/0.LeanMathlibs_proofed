import Mathlib
open IntermediateField Polynomial
open scoped NNReal KaehlerDifferential

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
namespace SeparatingBasis

theorem derivation_aeval {E L M σ : Type*} [Field E] [Field L] [Algebra E L] [AddCommGroup M] [Module L M]
    [Module E M] [IsScalarTower E L M] (D : Derivation E L M) (z : σ → L) [Fintype σ]
    (P : MvPolynomial σ E) :
    D (MvPolynomial.aeval z P) =
      ∑ j, MvPolynomial.aeval z (MvPolynomial.pderiv j P) • D (z j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h : ∀ j, MvPolynomial.aeval z (MvPolynomial.pderiv j (p * MvPolynomial.X i)) =
        z i * MvPolynomial.aeval z (MvPolynomial.pderiv j p) +
          MvPolynomial.aeval z p * (if j = i then 1 else 0) := by
      intro j
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases hji : j = i
      · subst hji; simp; ring
      · have : i ≠ j := fun h => hji h.symm
        simp [hji, this, mul_comm]
    simp_rw [h, add_smul, Finset.sum_add_distrib, mul_smul]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, add_comm, Finset.smul_sum]
    simp [ite_smul]

theorem derivation_eq_zero {E Ω M : Type*} [Field E] [Field Ω] [Algebra E Ω] (s : Set Ω)
    [AddCommGroup M] [Module (adjoin E s) M] [Module E M] [IsScalarTower E (adjoin E s) M]
    (D : Derivation E (adjoin E s) M) (h : ∀ x (hx : x ∈ s), D ⟨x, subset_adjoin _ _ hx⟩ = 0)
    (x : adjoin E s) : D x = 0 := by
  obtain ⟨x, hx⟩ := x
  induction hx using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y hx hy h1 h2 =>
    have : (⟨x + y, add_mem hx hy⟩ : adjoin E s) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, map_add, h1, h2, add_zero]
  | inv x hx h1 =>
    have : (⟨x⁻¹, inv_mem hx⟩ : adjoin E s) = (⟨x, hx⟩ : adjoin E s)⁻¹ := rfl
    rw [this, Derivation.leibniz_inv, h1, smul_zero]
  | mul x y hx hy h1 h2 =>
    have : (⟨x * y, mul_mem hx hy⟩ : adjoin E s) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero]

theorem vector_eq_zero {L M ι : Type*} [Field L] [AddCommGroup M] [Module L M] [Fintype ι] [DecidableEq ι]
    (a : Matrix ι ι L) (hdet : a.det ≠ 0) (m : ι → M) (h : ∀ i, ∑ l, a i l • m l = 0) (j : ι) :
    m j = 0 := by
  have h1 : ∑ i, a.adjugate j i • ∑ l, a i l • m l = a.det • m j := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have h2 : ∀ l, ∑ i, a.adjugate j i * a i l = (a.adjugate * a) j l := fun l => rfl
    simp_rw [h2, Matrix.adjugate_mul]
    simp [Matrix.one_apply, ite_smul]
  have h3 : a.det • m j = 0 := by
    rw [← h1]; simp [h]
  exact (smul_eq_zero.1 h3).resolve_left hdet

theorem exists_separating_basis {E Ω : Type u} [Field E] [Field Ω] [Algebra E Ω] {n : ℕ} (P : Fin n → MvPolynomial (Fin n) E)
    (z : Fin n → Ω) (h0 : ∀ i, MvPolynomial.aeval z (P i) = 0)
    (hdet : Matrix.det (Matrix.of fun i j =>
      MvPolynomial.aeval z (MvPolynomial.pderiv j (P i))) ≠ 0) (j : Fin n) :
    IsSeparable E (z j) := by
  let L : IntermediateField E Ω := adjoin E (Set.range z)
  let zL : Fin n → L := fun i => ⟨z i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hval : ∀ Q : MvPolynomial (Fin n) E, L.val (MvPolynomial.aeval zL Q) =
      MvPolynomial.aeval z Q := by
    intro Q
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  let a : Matrix (Fin n) (Fin n) L := Matrix.of fun i j =>
    MvPolynomial.aeval zL (MvPolynomial.pderiv j (P i))
  have hdetL : a.det ≠ 0 := by
    intro h
    apply hdet
    have h1 := RingHom.map_det (L.val : L →+* Ω) a
    rw [h, map_zero] at h1
    rw [h1]
    congr 1
    ext i l
    exact (hval _).symm
  have hz : ∀ i, KaehlerDifferential.D E L (zL i) = 0 := by
    refine vector_eq_zero a hdetL _ fun i => ?_
    have h1 := derivation_aeval (KaehlerDifferential.D E L) zL (P i)
    have h2 : MvPolynomial.aeval zL (P i) = 0 := by
      apply Subtype.ext
      exact (hval _).trans (h0 i)
    rw [h2, map_zero] at h1
    exact h1.symm
  have htop : (⊤ : Submodule L Ω[L⁄E]) = ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    refine derivation_eq_zero (Set.range z) _ ?_ x
    rintro _ ⟨i, rfl⟩
    exact hz i
  have hsub : Subsingleton Ω[L⁄E] := by
    rw [← Submodule.subsingleton_iff L]
    exact subsingleton_of_bot_eq_top htop.symm
  have hU : Algebra.FormallyUnramified E L := ⟨hsub⟩
  have hF : Algebra.EssFiniteType E L := essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_range z))
  have hS : Algebra.IsSeparable E L := (Algebra.FormallyUnramified.iff_isSeparable E L).1 hU
  exact isSeparable_of_mem_isSeparable E Ω (L := L) (subset_adjoin _ _ ⟨j, rfl⟩)

theorem exists_algHom {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {σ : Type*} (F : IntermediateField k Ω)
    (P : MvPolynomial σ Ω) (hP : ∀ d, P.coeff d ∈ F) :
    ∃ P' : MvPolynomial σ F, MvPolynomial.map (algebraMap F Ω) P' = P := by
  have h : P ∈ Set.range (MvPolynomial.map (σ := σ) (algebraMap F Ω)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, hP d⟩, rfl⟩
  exact h

end SeparatingBasis

theorem jacobian_ne_zero_of_separable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (F : IntermediateField k Ω) {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) Ω) (z : Fin n → Ω) (hc : ∀ i d, (P i).coeff d ∈ F)
    (h0 : ∀ i, MvPolynomial.eval z (P i) = 0)
    (hdet : Matrix.det (Matrix.of fun i j => MvPolynomial.eval z (MvPolynomial.pderiv j (P i))) ≠ 0) (j : Fin n) :
    IsSeparable F (z j) := by
  choose P' hP' using fun i => SeparatingBasis.exists_algHom F (P i) (hc i)
  have hev : ∀ Q : MvPolynomial (Fin n) F,
      MvPolynomial.eval z (MvPolynomial.map (algebraMap F Ω) Q) = MvPolynomial.aeval z Q := by
    intro Q
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  refine SeparatingBasis.exists_separating_basis P' z (fun i => ?_) ?_ j
  · rw [← hev, hP']; exact h0 i
  · have hm : (Matrix.of fun i j => MvPolynomial.aeval z (MvPolynomial.pderiv j (P' i))) =
        Matrix.of fun i j => MvPolynomial.eval z (MvPolynomial.pderiv j (P i)) := by
      ext i l
      show MvPolynomial.aeval z (MvPolynomial.pderiv l (P' i)) =
        MvPolynomial.eval z (MvPolynomial.pderiv l (P i))
      rw [← hP' i, MvPolynomial.pderiv_map, hev]
    rw [hm]
    exact hdet

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
