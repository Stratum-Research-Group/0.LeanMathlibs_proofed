import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.OmegaBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.UntiltNorms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.ThetaBound
open AlgebraicGeometry CategoryTheory Matrix

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_eq_mul_updateCol_zero {R : Type*} [CommRing R] {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (c1 : R)
    (u : Fin (m + 1) → R) (h : ∀ a, M a 0 = c1 * u a) : M.det = c1 * (updateCol M 0 u).det := by
  have hM : M = updateCol M 0 (c1 • u) := by
    ext a k
    by_cases hk : k = 0
    · subst hk; simp [h]
    · simp [hk]
  have h2 : M.det = (updateCol M 0 (c1 • u)).det := congrArg det hM
  rw [h2, det_updateCol_smul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_sub_mem_of_col_zero {R : Type*} [CommRing R] {m : ℕ} (I : Ideal R) (P Q : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (c1 : R) (u u' : Fin (m + 1) → R) (hP : ∀ a, P a 0 = c1 * u a) (hQ : ∀ a, Q a 0 = c1 * u' a)
    (hu : ∀ a, u a - u' a ∈ I) (hs : ∀ a (k : Fin m), P a k.succ - Q a k.succ ∈ I) :
    ∃ z ∈ I, P.det - Q.det = c1 * z := by
  refine ⟨(updateCol P 0 u).det - (updateCol Q 0 u').det, ?_, ?_⟩
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_sub_mem
    intro a k
    refine Fin.cases ?_ (fun k' => ?_) k
    · simpa [updateCol_apply] using hu a
    · simpa [updateCol_apply, Fin.succ_ne_zero] using hs a k'
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_eq_mul_updateCol_zero P c1 u hP, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_eq_mul_updateCol_zero Q c1 u' hQ]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.exists_strictMono_succ_of_zero {m n : ℕ} (F : Fin (m + 1) → Fin (n + 1)) (hF : StrictMono F) (h0 : F 0 = 0) :
    ∃ f' : Fin m → Fin n, StrictMono f' ∧ ∀ k' : Fin m, F k'.succ = (f' k').succ := by
  have hne : ∀ k' : Fin m, F k'.succ ≠ 0 := by
    intro k' h
    have := hF (Fin.succ_pos k')
    rw [h0, h] at this; exact lt_irrefl _ this
  refine ⟨fun k' => (F k'.succ).pred (hne k'), ?_, fun k' => by simp⟩
  intro a b hab
  rw [Fin.pred_lt_pred_iff]
  exact hF (Fin.succ_lt_succ_iff.mpr hab)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.exists_strictMono_succ_of_ne_zero {c n : ℕ} (F : Fin c → Fin (n + 1)) (hF : StrictMono F) (h : ∀ k, F k ≠ 0) :
    ∃ f : Fin c → Fin n, StrictMono f ∧ ∀ k, F k = (f k).succ := by
  refine ⟨fun k => (F k).pred (h k), ?_, fun k => by simp⟩
  intro a b hab
  rw [Fin.pred_lt_pred_iff]
  exact hF hab

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (hD' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ')

include hD hD' in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.theta_bound {m n : ℕ} (t0 Gom Gth : NNReal) (𝔞 : Ideal (WittVector p O)) (h𝔞 : ∀ x ∈ 𝔞, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x ≤ t0)
    (htr : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x) t0) (X X' : Matrix (Fin (m + 1)) (Fin n) (WittVector p O))
    (B : Matrix (Fin n) (Fin n) (WittVector p O)) (hΔ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' B.det = 1)
    (hX : ∀ a k, X a k - (X' * B) a k ∈ 𝔞)
    (hG : ∀ F : Fin (m + 1) → Fin n, StrictMono F → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (X.submatrix id F).det ≤ Gom)
    (θ1 : O) (e c0 : WittVector p O) (hc0 : c0 = WittVector.teichmuller p θ1 * e) (hc0a : c0 ∈ 𝔞)
    (col col' ρ ρ' q0 : Fin (m + 1) → WittVector p O) (aa : Fin n → WittVector p O)
    (hcol : ∀ a, col a = WittVector.teichmuller p θ1 * ρ a) (hcol' : ∀ a, col' a = WittVector.teichmuller p θ1 * ρ' a)
    (hρ : ∀ a, ρ a = ρ' a + e * (∑ i, X' a i * aa i + c0 * q0 a))
    (hGth : ∀ f' : Fin m → Fin n, StrictMono f' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (Matrix.det (Matrix.of fun a (k : Fin (m + 1)) =>
      Fin.cases (motive := fun _ => WittVector p O) (col a) (fun k' => X a (f' k')) k)) ≤ Gth)
    (f' : Fin m → Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' (Matrix.det (Matrix.of fun a (k : Fin (m + 1)) =>
      Fin.cases (motive := fun _ => WittVector p O) (col' a) (fun k' => X' a (f' k')) k)) ≤
      max Gth (max (Vp.v θ1 * t0) (t0 * max Gom t0)) := by
  set Bd := max Gth (max (Vp.v θ1 * t0) (t0 * max Gom t0))
  set Δ := B.det
  set adj := B.adjugate
  set Wm : Matrix (Fin (m + 1)) (Fin (n + 1)) (WittVector p O) :=
    Matrix.of fun a l => Fin.cases (motive := fun _ => WittVector p O) (col a) (fun i => X a i) l with hWm
  set Cm : Matrix (Fin (n + 1)) (Fin (m + 1)) (WittVector p O) :=
    Matrix.of fun l k => Fin.cases (motive := fun _ => WittVector p O)
      (Fin.cases (motive := fun _ => WittVector p O) Δ (fun _ => 0) k)
      (fun i => Fin.cases (motive := fun _ => WittVector p O) (-(c0 * (adj *ᵥ aa) i)) (fun k' => adj i (f' k')) k) l
    with hCm
  set T' : Matrix (Fin (m + 1)) (Fin (m + 1)) (WittVector p O) :=
    Matrix.of fun a k => Fin.cases (motive := fun _ => WittVector p O) (col' a) (fun k' => X' a (f' k')) k with hT'
  set Q := Wm * Cm
  have hQ0 : ∀ a, Q a 0 = WittVector.teichmuller p θ1 * (ρ a * Δ - e * ∑ i, X a i * (adj *ᵥ aa) i) := by
    intro a
    simp only [Q, Matrix.mul_apply, Fin.sum_univ_succ, hWm, hCm, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    rw [hcol, hc0, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => by ring
  have hQs : ∀ a (k' : Fin m), Q a k'.succ = (X * adj) a (f' k') := by
    intro a k'
    simp [Q, Matrix.mul_apply, Fin.sum_univ_succ, hWm, hCm]
  have hPQ : ∃ z ∈ 𝔞, (Δ • T').det - Q.det = WittVector.teichmuller p θ1 * z := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_sub_mem_of_col_zero 𝔞 (Δ • T') Q _ (fun a => Δ * ρ' a) _ _ hQ0
    · intro a
      have hmv : ∑ i, X a i * (adj *ᵥ aa) i = ∑ l, (X * adj) a l * aa l := by
        have := congrFun (Matrix.mulVec_mulVec aa X adj) a
        simpa [Matrix.mulVec, dotProduct] using this
      have : Δ * ρ' a - (ρ a * Δ - e * ∑ i, X a i * (adj *ᵥ aa) i) =
          e * ∑ l, ((X * adj) a l - Δ * X' a l) * aa l - e * Δ * c0 * q0 a := by
        rw [hρ a, hmv]
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        ring_nf
        simp only [Finset.mul_sum]
        ring_nf
      rw [this]
      refine sub_mem (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun l _ =>
        Ideal.mul_mem_right _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.mul_adjugate_sub_mem 𝔞 X X' B hX a l))) ?_
      rw [mul_comm (e * Δ) c0, mul_assoc]
      exact Ideal.mul_mem_right _ _ hc0a
    · intro a k'
      rw [hQs]
      simp only [Matrix.smul_apply, smul_eq_mul, hT', Matrix.of_apply, Fin.cases_succ]
      rw [← neg_sub]; exact neg_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.mul_adjugate_sub_mem 𝔞 X X' B hX a (f' k'))
    · intro a
      simp only [Matrix.smul_apply, smul_eq_mul, hT', Matrix.of_apply, Fin.cases_zero, hcol']; ring
  obtain ⟨z, hz, hdiff⟩ := hPQ
  have hP : (Δ • T').det = Δ ^ (m + 1) * T'.det := by rw [det_smul, Fintype.card_fin]
  have hQb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' Q.det ≤ Bd := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_det_mul_le Vp hD' Wm Cm Bd
    intro σ hσ
    obtain ⟨F, π, hF, hσF⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.exists_sorted_of_injective σ hσ
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_submatrix_sort Wm σ F π hσF, mul_left_comm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_sign_mul Vp hD']
    by_cases hA : ∃ k, k ≠ 0 ∧ σ k = 0
    · obtain ⟨k, hk, hσk⟩ := hA
      obtain ⟨k'', rfl⟩ := Fin.exists_succ_eq.mpr hk
      rw [Finset.prod_eq_zero (Finset.mem_univ k''.succ) (by simp [hCm, hσk]), zero_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_zero Vp hD']
      exact zero_le
    · simp only [not_exists, not_and] at hA
      by_cases hB : σ 0 = 0
      · have h0 : F 0 = 0 := by
          have h1 : F (π 0) = 0 := by rw [← hσF]; exact hB
          exact le_antisymm (h1 ▸ hF.monotone (Fin.zero_le _)) (Fin.zero_le _)
        obtain ⟨f'', hf'', hFs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.exists_strictMono_succ_of_zero F hF h0
        have hW : Wm.submatrix id F = Matrix.of fun a k =>
            Fin.cases (motive := fun _ => WittVector p O) (col a) (fun k' => X a (f'' k')) k := by
          ext a k; refine Fin.cases ?_ (fun k' => ?_) k
          · simp [hWm, h0]
          · simp [hWm, hFs]
        have hfac := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_eq_mul_updateCol_zero (Matrix.of fun a k =>
            Fin.cases (motive := fun _ => WittVector p O) (col a) (fun k' => X a (f'' k')) k)
          (WittVector.teichmuller p θ1) ρ (fun a => by simp [hcol])
        have hth := hGth f'' hf''
        rw [hfac, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_mul Vp hD, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_teichmuller Vp hD] at hth
        rw [hW, hfac, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_mul Vp hD', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_mul Vp hD', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_teichmuller Vp hD']
        calc _ ≤ 1 * (Vp.v θ1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' _) := mul_le_mul_of_nonneg_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_prod_le_one Vp hD' _ _) zero_le
          _ = Vp.v θ1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' _ := one_mul _
          _ ≤ Vp.v θ1 * max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ _) t0 := mul_le_mul_of_nonneg_left (htr _) zero_le
          _ = max (Vp.v θ1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ _) (Vp.v θ1 * t0) := mul_max_of_nonneg _ _ zero_le
          _ ≤ Bd := max_le (hth.trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
      · have hall : ∀ k, F k ≠ 0 := by
          intro k hk
          have h1 : σ (π.symm k) = 0 := by rw [hσF, Equiv.apply_symm_apply]; exact hk
          by_cases hk0 : π.symm k = 0
          · rw [hk0] at h1; exact hB h1
          · exact hA _ hk0 h1
        obtain ⟨f, hf, hFk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.exists_strictMono_succ_of_ne_zero F hF hall
        have hW : Wm.submatrix id F = X.submatrix id f := by ext a k; simp [hWm, hFk]
        rw [hW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_mul Vp hD']
        obtain ⟨i0, hi0⟩ := Fin.exists_succ_eq.mpr hB
        have hprod : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' (∏ k, Cm (σ k) k) ≤ t0 := by
          rw [Fin.prod_univ_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_mul Vp hD']
          have h1 : Cm (σ 0) 0 ∈ 𝔞 := by
            rw [← hi0]; simp only [hCm, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
            exact neg_mem (Ideal.mul_mem_right _ _ hc0a)
          exact (mul_le_of_le_one_right zero_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_prod_le_one Vp hD' _ _)).trans (h𝔞 _ h1)
        calc _ ≤ t0 * max Gom t0 := mul_le_mul' hprod ((htr _).trans (max_le_max (hG f hf) le_rfl))
          _ ≤ Bd := (le_max_right _ _).trans (le_max_right _ _)
  have hfin : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' (Δ • T').det ≤ Bd := by
    have : (Δ • T').det = Q.det + ((Δ • T').det - Q.det) := by ring
    rw [this, hdiff]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_add_le Vp hD' _ _).trans (max_le hQb ?_)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_mul Vp hD', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_teichmuller Vp hD']
    exact (mul_le_mul_of_nonneg_left (h𝔞 z hz) zero_le).trans ((le_max_left _ _).trans (le_max_right _ _))
  rwa [hP, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_pow_mul_of_eq_one Vp hD' hΔ] at hfin

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.ThetaBound
