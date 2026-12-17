import Desingularization.SemistableReduction.InitialFrames.SubtowerOrthonormalBasis
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem norm_le_supN_sum_fullHull_expansion_of_orthonormal [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.FullHull)
    (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ L.K', ‖c‖ = s) {N r : ℕ} (h : Fin r → Y.S.M)
    (A : Fin N → Fin r → E.Q) (hA : ∀ b l, A b l ∈ L.Kj)
    (hON : ∀ y : Fin N → E.Q, (∀ b, y b ∈ L.Kj) → ∀ a,
      ‖y a‖ ≤ ‖∑ b, y b * ∑ l, A b l * L.η (h l)‖) :
    ∀ (d : Fin N → E.Q) a, ‖d a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, d b • ∑ l, A b l • Z.H.ex ⟨(h l : K), trivial⟩) := by
  intro d a
  classical
  have hvV : ∀ b, (∑ l, A b l * L.η (h l)) ∈ Submodule.span L.Kj (Set.range fun l => L.η (h l)) :=
    fun b => sum_coe_mul_mem_of_forall_mem L.Kj (fun l => ⟨A b l, hA b l⟩) (fun l => L.η (h l)) _
      fun l => Submodule.subset_span ⟨l, rfl⟩
  obtain ⟨R, hNR, a', w, A', hw, hwA, hwv⟩ := exists_isOrthonormalOver_extend_in_span L.Kj L.Kj_sph (exists_mem_subtowerField_norm_eq L hv) (fun l => L.η (h l))
    (fun b => ∑ l, A b l * L.η (h l)) hON hvV
  have hcart := hJ.hull_norm_le_supN R (fun l => h (a' l)) (Matrix.of fun b l => A' b l) (fun y a => by
    have h1 := hw (fun b => (y b : E.Q)) (fun b => (y b).2) a
    simp only [hwA] at h1; exact h1)
  have h1 := hcart (fun i => if hi : (i : ℕ) < N then d ⟨i, hi⟩ else 0) (Fin.castLE hNR a)
  have hya : (if hi : ((Fin.castLE hNR a : Fin R) : ℕ) < N then d ⟨_, hi⟩ else 0) = d a := by simp
  rw [hya] at h1
  refine h1.trans ?_
  simp only [Matrix.of_apply]
  rw [sum_smul_sum_smul_eq_sum_sum_mul_smul]
  refine (supN_sum_smul_smoothModelHull_le_fullHull hJ Z _ (fun l => h (a' l))).trans (le_of_eq ?_)
  rw [← sum_smul_sum_smul_eq_sum_sum_mul_smul, sum_dite_lt_smul_eq_sum_castLE hNR]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  have hmem : (∑ l, A b l * L.η (h l)) ∈ L.KK :=
    L.KK.sum_mem fun l _ => L.KK.mul_mem (subtowerField_le_completedField (hA b l)) (Y.L_le _)
  rw [← substTaylor_eq_sum_smul_expansion Z (fun l => (A' (Fin.castLE hNR b) l : E.Q)) (fun l => (A' _ l).2)
      (fun l => (h (a' l) : K)) ⟨_, hmem⟩ ((hwv b).symm.trans (hwA _)),
    substTaylor_eq_sum_smul_expansion Z (A b) (hA b) (fun l => (h l : K)) ⟨_, hmem⟩ rfl]
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
