import Desingularization.SemistableReduction.InitialFrames.OrthonormalOver
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

theorem sum_smul_sum_smul_eq_sum_sum_mul_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {N T : ℕ}
    (y : Fin N → R) (a : Fin N → Fin T → R) (X : Fin T → M) :
    ∑ b, y b • ∑ l, a b l • X l = ∑ l, (∑ b, y b * a b l) • X l := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm

theorem sum_dite_lt_smul_eq_sum_castLE {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {N T : ℕ} (hNR : N ≤ T)
    (d : Fin N → R) (X : Fin T → M) :
    ∑ i : Fin T, (if h : (i : ℕ) < N then d ⟨i, h⟩ else 0) • X i = ∑ b, d b • X (Fin.castLE hNR b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNR
  rw [Fin.sum_univ_add]
  have h0 : ∑ i : Fin k, (if h : ((Fin.natAdd N i : Fin (N + k)) : ℕ) < N then d ⟨_, h⟩ else 0) •
      X (Fin.natAdd N i) = 0 := Finset.sum_eq_zero fun i _ => by simp
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun b _ => by simp; rfl

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem baseField_le_subtowerField (L : FieldTower S₀ hj w₀ E) : L.K' ≤ L.Kj := by rw [L.Kj_eq]; exact le_sup_left

theorem exists_mem_subtowerField_norm_eq (L : FieldTower S₀ hj w₀ E) (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ L.K', ‖c‖ = s) :
    ∀ s : ℝ, 0 < s → ∃ c ∈ L.Kj, ‖c‖ = s :=
  fun s hs => let ⟨c, hc, h⟩ := hv s hs; ⟨c, baseField_le_subtowerField L hc, h⟩

theorem substTaylor_eq_sum_smul_expansion (Z : Y.FullHull) {m : ℕ} (c : Fin m → E.Q) (hc : ∀ l, c l ∈ L.Kj) (g : Fin m → K)
    (x : L.KK) (hx : (x : E.Q) = ∑ l, c l * L.η (g l)) :
    substTaylor Z x = ∑ l, c l • Z.H.ex ⟨g l, trivial⟩ := by
  have e : x = ∑ l, (⟨c l, subtowerField_le_completedField (hc l)⟩ : L.KK) * ⟨L.η (g l), Y.L_le (g l)⟩ := by
    apply Subtype.ext; rw [hx]; simp
  rw [e, ← substTaylorRingHom_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, substTaylorRingHom_apply, substTaylorRingHom_apply, substTaylor_subtowerField Z _ (hc l), substTaylor_point, smul_eq_C_mul]

theorem exists_subtowerField_orthonormal_basis_span_point (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ L.K', ‖c‖ = s) {T : ℕ} (g : Fin T → Y.S.M) :
    ∃ (N : ℕ) (A : Fin N → Fin T → E.Q), (∀ b l, A b l ∈ L.Kj) ∧
      (∀ y : Fin N → E.Q, (∀ b, y b ∈ L.Kj) → ∀ a, ‖y a‖ ≤ ‖∑ b, y b * ∑ l, A b l * L.η (g l)‖) ∧
      (∀ b, ‖∑ l, A b l * L.η (g l)‖ = 1) ∧
      ∃ B : Fin T → Fin N → E.Q, (∀ l b, B l b ∈ L.Kj) ∧
        ∀ l, L.η (g l) = ∑ b, B l b * ∑ l', A b l' * L.η (g l') := by
  obtain ⟨R, w, A, B, hw, hn, hA, hB⟩ := exists_isOrthonormalOver_norm_one_basis_span L.Kj L.Kj_sph (exists_mem_subtowerField_norm_eq L hv) (fun l => L.η (g l))
  have hA' : ∀ b, ∑ l, (A b l : E.Q) * L.η (g l) = w b := fun b => (hA b).symm
  refine ⟨R, fun b l => A b l, fun b l => (A b l).2, fun y hy a => ?_, fun b => ?_,
    fun l b => B l b, fun l b => (B l b).2, fun l => ?_⟩
  · simp only [hA']; exact hw y hy a
  · simp only [hA']; exact hn b
  · simp only [hA']; exact hB l
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
