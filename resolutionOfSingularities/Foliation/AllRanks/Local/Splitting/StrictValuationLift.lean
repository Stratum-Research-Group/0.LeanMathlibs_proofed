import Foliation.AllRanks.Local.Splitting.AdjointBracketMatrix
import Foliation.AllRanks.Local.Splitting.TraceLatticeChange

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus Splitting Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem entrywiseDeriv_one (D : Derivation k Ω Ω) {q : ℕ} : Statement.entrywiseDeriv D (1 : Matrix (Fin q) (Fin q) Ω) = 0 := by
  ext i j
  simp only [Statement.entrywiseDeriv, Matrix.one_apply, Matrix.zero_apply]
  split_ifs <;> simp

theorem gauge_one (D : Derivation k Ω Ω) {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω) : Statement.gaugeTransform D B 1 = B := by
  simp [Statement.gaugeTransform, entrywiseDeriv_one]

theorem nu_add_lt_nu_derivation (D : Derivation k Ω Ω) (s : ℝ)
    (hstrict : ∀ h : Ω, h ≠ 0 → ‖D h‖ < Real.exp (-s) * ‖h‖) :
    ∀ h : Ω, h ≠ 0 → addVal h + ((s : ℝ) : EReal) < addVal (D h) := by
  intro h h0
  have hp : 0 < ‖h‖ := norm_pos_iff.2 h0
  rw [nu_of_ne h0, ← EReal.coe_add, lt_nu_iff]
  have := hstrict h h0
  calc ‖D h‖ < Real.exp (-s) * ‖h‖ := this
    _ = Real.exp (-(addValReal h + s)) := by
      rw [addValReal, neg_add, neg_neg, Real.exp_add, Real.exp_log hp]; ring

theorem mgt_of_norm_lt {m n : Type} {c : Matrix m n Ω} {s : ℝ} (h : ∀ i j, ‖c i j‖ < Real.exp (-s)) :
    EntriesValueGt c ((s : ℝ) : EReal) := fun i j => (lt_nu_iff _ _).2 (h i j)

theorem norm_lt_of_mgt {m n : Type} {c : Matrix m n Ω} {s : ℝ} (h : EntriesValueGt c ((s : ℝ) : EReal)) :
    ∀ i j, ‖c i j‖ < Real.exp (-s) := fun i j => (lt_nu_iff _ _).1 (h i j)

theorem exists_basis_adjoint_matrix_mgt (D : Derivation k Ω Ω) (s : ℝ) (h6 : LatticeInterSubspaceSummand Ω) (h7 : ConnMatrixValueGtOfLattice k Ω)
    (hstrict : ∀ h : Ω, h ≠ 0 → ‖D h‖ < Real.exp (-s) * ‖h‖)
    (hbig : ∀ r : ℝ, ∃ lam : Ω, r < ‖lam‖)
    {ρ m n0 : ℕ} (ad : (Fin ρ → Ω) → (Fin ρ → Ω))
    (had : ∀ (c : Ω) (Y : Fin ρ → Ω), ad (c • Y) = D c • Y + c • ad Y)
    (π : (Fin ρ → Ω) →ₗ[Ω] (Fin m → Ω)) (Bw : Matrix (Fin m) (Fin m) Ω)
    (hBw : EntriesValueGt Bw ((s : ℝ) : EReal))
    (hπ : ∀ Y, π (ad Y) = nablaVec D Bw (π Y))
    (Y' : Fin n0 → Fin ρ → Ω) (hY'li : LinearIndependent Ω Y')
    (hker : LinearMap.ker π = Submodule.span Ω (Set.range Y')) (hY'ad : ∀ i, ad (Y' i) = 0) :
    ∃ Y c : Matrix (Fin ρ) (Fin ρ) Ω, IsUnit Y.det ∧ (∀ j, ad (Y j) = ∑ l, c j l • Y l) ∧
      EntriesValueGt c ((s : ℝ) : EReal) := by
  classical
  set M' := LinearMap.range π with hM'
  obtain ⟨E, hE, -, -⟩ := h6 inferInstance m 1 (by simp) M'
  have hEli : LinearIndependent Ω E := hE.2.1
  have hEmem : ∀ i, E i ∈ M' := hE.1
  have hM'stab : ∀ w ∈ M', nablaVec D Bw w ∈ M' := by
    rintro _ ⟨Y, rfl⟩
    exact ⟨ad Y, hπ Y⟩
  have hspan : Submodule.span Ω (Set.range E) = M' := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hEmem i)
    · rw [finrank_span_eq_card hEli, Fintype.card_fin]
  have hA : ∀ i, ∃ a : Fin (Module.finrank Ω M') → Ω, ∑ j, a j • E j = nablaVec D Bw (E i) := fun i => by
    have := hM'stab _ (hEmem i)
    rw [← hspan] at this
    exact (Submodule.mem_span_range_iff_exists_fun Ω).mp this
  choose Am0 hAm using hA
  let Am : Matrix (Fin (Module.finrank Ω M')) (Fin (Module.finrank Ω M')) Ω := Matrix.of Am0
  have hAmE : Statement.entrywiseDeriv D E + E * Bw = Am * E := by
    ext i j
    have := congrFun (hAm i) j
    simp only [nablaVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul,
      dotProduct] at this
    simp only [Matrix.add_apply, Statement.entrywiseDeriv, Matrix.mul_apply, Am, Matrix.of_apply]
    exact this.symm
  have hAmgt : EntriesValueGt Am ((s : ℝ) : EReal) :=
    (h7 inferInstance D s (nu_add_lt_nu_derivation D s hstrict) m Bw 1 (by simp) (by rwa [gauge_one])).2 M' _ E Am hE hAmE

  have hlift : ∀ i, ∃ Z, π Z = E i := fun i => hEmem i
  choose Z hZ using hlift
  have hY'ker : ∀ k, π (Y' k) = 0 := fun k => by
    have : Y' k ∈ LinearMap.ker π := by rw [hker]; exact Submodule.subset_span ⟨k, rfl⟩
    exact this
  have hdd : ∀ i, ∃ b : Fin n0 → Ω, ∑ k, b k • Y' k = ad (Z i) - ∑ j, Am i j • Z j := fun i => by
    have hmem : ad (Z i) - ∑ j, Am i j • Z j ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, _root_.map_sub, map_sum, hπ, hZ]
      simp only [_root_.map_smul, hZ, Am, Matrix.of_apply]
      rw [hAm i, sub_self]
    rw [hker] at hmem
    exact (Submodule.mem_span_range_iff_exists_fun Ω).mp hmem
  choose dd hdd using hdd

  set S := ∑ i, ∑ k, ‖dd i k‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => norm_nonneg _
  obtain ⟨lam, hlam⟩ := hbig (S * Real.exp s + 1)
  have hlampos : 0 < ‖lam‖ := by
    have : 0 ≤ S * Real.exp s := mul_nonneg hS0 (Real.exp_pos _).le
    linarith
  have hlam0 : lam ≠ 0 := norm_pos_iff.1 hlampos
  have hddle : ∀ i k, ‖dd i k‖ ≤ S := fun i k => by
    calc ‖dd i k‖ ≤ ∑ k', ‖dd i k'‖ :=
          Finset.single_le_sum (f := fun k' => ‖dd i k'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
      _ ≤ S := Finset.single_le_sum (f := fun i' => ∑ k', ‖dd i' k'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hddsmall : ∀ i k, ‖dd i k / lam‖ < Real.exp (-s) := fun i k => by
    rw [norm_div, div_lt_iff₀ hlampos]
    have h1 : S * Real.exp s < ‖lam‖ := by linarith
    have h2 : S < Real.exp (-s) * ‖lam‖ := by
      have := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-s))
      rwa [← _root_.mul_assoc, mul_comm (Real.exp (-s)) S, _root_.mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, _root_.mul_one] at this
    linarith [hddle i k]
  have hdiag : ‖D lam / lam‖ < Real.exp (-s) := by
    rw [norm_div, div_lt_iff₀ hlampos]
    exact hstrict lam hlam0

  have hrank : Module.finrank Ω M' + n0 = ρ := by
    have := LinearMap.finrank_range_add_finrank_ker π
    rw [hker, finrank_span_eq_card hY'li, Fintype.card_fin, Module.finrank_fin_fun] at this
    exact this

  let R : Fin (Module.finrank Ω M') ⊕ Fin n0 → Fin ρ → Ω := Sum.elim Z (fun k => lam • Y' k)
  let c' : Matrix (Fin (Module.finrank Ω M') ⊕ Fin n0) (Fin (Module.finrank Ω M') ⊕ Fin n0) Ω :=
    Matrix.fromBlocks Am (Matrix.of fun i k => dd i k / lam) 0 (Matrix.diagonal fun _ => D lam / lam)
  have hrel : ∀ r, ad (R r) = ∑ r', c' r r' • R r' := by
    rintro (i | k)
    · simp only [R, c', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply, smul_smul, div_mul_cancel₀ _ hlam0]
      rw [← sub_eq_iff_eq_add', ← hdd i]
    · simp only [R, c', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
        Matrix.diagonal_apply, ite_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_smul,
        div_mul_cancel₀ _ hlam0, had, hY'ad, smul_zero, add_zero]
      simp only [ite_mul, MulZeroClass.zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        div_mul_cancel₀ _ hlam0]
  have hRli : LinearIndependent Ω R := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [R, Sum.elim_inl, Sum.elim_inr] at hg
    have h1 : ∀ i, g (Sum.inl i) = 0 := by
      have := congrArg π hg
      rw [_root_.map_add, map_sum, map_sum, _root_.map_zero] at this
      simp only [_root_.map_smul, hZ, hY'ker, smul_zero, Finset.sum_const_zero, add_zero] at this
      exact Fintype.linearIndependent_iff.mp hEli _ this
    simp only [h1, zero_smul, Finset.sum_const_zero, zero_add, smul_smul] at hg
    have h2 := Fintype.linearIndependent_iff.mp hY'li _ hg
    rintro (i | k)
    · exact h1 i
    · exact (mul_eq_zero.mp (h2 k)).resolve_right hlam0
  have hc'gt : ∀ r r', ‖c' r r'‖ < Real.exp (-s) := by
    rintro (i | k) (j | l)
    · exact norm_lt_of_mgt hAmgt i j
    · simpa [c'] using hddsmall i l
    · simp [c', Real.exp_pos]
    · simp only [c', Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
      split_ifs
      · exact hdiag
      · simp [Real.exp_pos]

  let e : Fin (Module.finrank Ω M') ⊕ Fin n0 ≃ Fin ρ := finSumFinEquiv.trans (finCongr hrank)
  refine ⟨Matrix.of fun r => R (e.symm r), Matrix.of fun r r' => c' (e.symm r) (e.symm r'), ?_, ?_, ?_⟩
  · have hli : LinearIndependent Ω (fun r => (Matrix.of fun r => R (e.symm r)) r) :=
      hRli.comp e.symm e.symm.injective
    exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hli)
  · intro j
    change ad (R (e.symm j)) = ∑ l, c' (e.symm j) (e.symm l) • R (e.symm l)
    rw [hrel]
    exact (Equiv.sum_comp e.symm (fun r' => c' (e.symm j) r' • R r')).symm
  · exact mgt_of_norm_lt fun r r' => hc'gt _ _

end Foliation.AllRanks.Local.Splitting
