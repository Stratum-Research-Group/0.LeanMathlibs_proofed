import Desingularization.SemistableReduction.StableCharts.CenterSubalgebraLocalization
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
open MvPolynomial

variable (k : Type u) [Field k] (r : ℕ) (κ : Type)

noncomputable def evalZeroFirst : MvPolynomial (Fin r ⊕ κ) k →ₐ[k] MvPolynomial κ k :=
  aeval (Sum.elim (fun _ => 0) X)

noncomputable def zeroFirstVars (j : ℕ) : MvPolynomial (Fin r ⊕ κ) k →ₐ[k] MvPolynomial (Fin r ⊕ κ) k :=
  aeval (Sum.elim (fun a : Fin r => if (a : ℕ) < j then 0 else X (Sum.inl a)) (fun l => X (Sum.inr l)))

variable {k r κ}

theorem evalZeroFirst_rename_inr (F : MvPolynomial κ k) : evalZeroFirst k r κ (rename Sum.inr F) = F := by
  rw [evalZeroFirst, aeval_rename]
  have : (Sum.elim (fun _ : Fin r => (0 : MvPolynomial κ k)) X ∘ Sum.inr : κ → MvPolynomial κ k) = X := rfl
  rw [this, aeval_X_left_apply]

theorem zeroFirstVars_zeroFirstVars_of_le {j j' : ℕ} (h : j ≤ j') (F : MvPolynomial (Fin r ⊕ κ) k) :
    zeroFirstVars k r κ j' (zeroFirstVars k r κ j F) = zeroFirstVars k r κ j' F := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  rintro (a | l)
  · by_cases h1 : (a : ℕ) < j
    · simp [zeroFirstVars, h1, lt_of_lt_of_le h1 h]
    · simp [zeroFirstVars, h1]
  · simp [zeroFirstVars]

theorem zeroFirstVars_self_eq_rename_evalZeroFirst (F : MvPolynomial (Fin r ⊕ κ) k) : zeroFirstVars k r κ r F = rename Sum.inr (evalZeroFirst k r κ F) := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  rintro (a | l)
  · simp [zeroFirstVars, evalZeroFirst]
  · simp [zeroFirstVars, evalZeroFirst]

theorem ker_zeroFirstVars_mono {j j' : ℕ} (h : j ≤ j') : RingHom.ker (zeroFirstVars k r κ j) ≤ RingHom.ker (zeroFirstVars k r κ j') := by
  intro F hF
  rw [RingHom.mem_ker] at hF ⊢
  have hF' : zeroFirstVars k r κ j F = 0 := hF
  show zeroFirstVars k r κ j' F = 0
  rw [← zeroFirstVars_zeroFirstVars_of_le h, hF', map_zero]

theorem ker_zeroFirstVars_lt_succ {j : ℕ} (hj : j < r) :
    RingHom.ker (zeroFirstVars k r κ j) < RingHom.ker (zeroFirstVars k r κ (j + 1)) := by
  refine lt_of_le_of_ne (ker_zeroFirstVars_mono (Nat.le_succ j)) fun he => ?_
  have h1 : (X (Sum.inl ⟨j, hj⟩) : MvPolynomial (Fin r ⊕ κ) k) ∈ RingHom.ker (zeroFirstVars k r κ (j + 1)) := by
    rw [RingHom.mem_ker]; simp [zeroFirstVars]
  rw [← he, RingHom.mem_ker] at h1
  simp [zeroFirstVars] at h1

theorem ker_zeroFirstVars_le_comap_evalZeroFirst (Q : Ideal (MvPolynomial κ k)) :
    RingHom.ker (zeroFirstVars k r κ r) ≤ Q.comap (evalZeroFirst k r κ) := by
  intro F hF
  rw [RingHom.mem_ker] at hF
  have hF' : zeroFirstVars k r κ r F = 0 := hF
  rw [zeroFirstVars_self_eq_rename_evalZeroFirst, ← map_zero (rename (R := k) (Sum.inr : κ → Fin r ⊕ κ))] at hF'
  have := rename_injective (R := k) (Sum.inr : κ → Fin r ⊕ κ) Sum.inr_injective hF'
  rw [Ideal.mem_comap, this]; exact Q.zero_mem

theorem comap_evalZeroFirst_lt {Q Q' : Ideal (MvPolynomial κ k)} (h : Q < Q') :
    Q.comap (evalZeroFirst k r κ) < Q'.comap (evalZeroFirst k r κ) := by
  refine lt_of_le_of_ne (Ideal.comap_mono h.le) fun he => ?_
  obtain ⟨y, hy', hy⟩ := SetLike.exists_of_lt h
  have : rename Sum.inr y ∈ Q'.comap (evalZeroFirst k r κ) := by rw [Ideal.mem_comap, evalZeroFirst_rename_inr]; exact hy'
  rw [← he, Ideal.mem_comap, evalZeroFirst_rename_inr] at this
  exact hy this

theorem height_add_le_height_comap_evalZeroFirst [Finite κ] (P' : Ideal (MvPolynomial κ k)) [P'.IsPrime] :
    P'.height + r ≤ (P'.comap (evalZeroFirst k r κ)).height := by
  obtain ⟨lp, hlast, hlen⟩ := P'.exists_ltSeries_length_eq_height
  let J : ℕ → Ideal (MvPolynomial κ k) := fun i =>
    if hi : i ≤ lp.length then (lp ⟨i, by omega⟩).asIdeal else P'
  have hJlt : ∀ i, i < lp.length → J i < J (i + 1) := by
    intro i hi
    simp only [J, dif_pos hi.le, dif_pos (show i + 1 ≤ lp.length by omega)]
    exact lp.step ⟨i, hi⟩
  have hJh : J lp.length = P' := by
    simp only [J, dif_pos le_rfl]
    have : lp ⟨lp.length, by omega⟩ = lp.last := rfl
    rw [this, hlast]
  have hJp : ∀ i, (J i).IsPrime := by
    intro i; simp only [J]; split_ifs
    · exact (lp _).isPrime
    · infer_instance
  let I : Fin (r + lp.length + 1) → Ideal (MvPolynomial (Fin r ⊕ κ) k) := fun j =>
    if (j : ℕ) ≤ r then RingHom.ker (zeroFirstVars k r κ j) else (J ((j : ℕ) - r)).comap (evalZeroFirst k r κ)
  have hp : ∀ j, (I j).IsPrime := by
    intro j; simp only [I]; split_ifs
    · exact RingHom.ker_isPrime _
    · exact Ideal.comap_isPrime _ _
  have hs : ∀ j : Fin (r + lp.length), I j.castSucc < I j.succ := by
    intro j
    simp only [I, Fin.coe_castSucc, Fin.val_succ]
    have hjl := j.2
    rcases lt_trichotomy (j : ℕ) r with hj | hj | hj
    · rw [if_pos hj.le, if_pos (by omega : (j:ℕ) + 1 ≤ r)]; exact ker_zeroFirstVars_lt_succ hj
    · rw [if_pos hj.le, if_neg (by omega : ¬ (j:ℕ) + 1 ≤ r), hj]
      rw [show r + 1 - r = 0 + 1 by omega]
      exact lt_of_le_of_lt (ker_zeroFirstVars_le_comap_evalZeroFirst _) (comap_evalZeroFirst_lt (hJlt 0 (by omega)))
    · rw [if_neg (by omega : ¬ (j:ℕ) ≤ r), if_neg (by omega : ¬ (j:ℕ) + 1 ≤ r)]
      rw [show (j:ℕ) + 1 - r = ((j:ℕ) - r) + 1 by omega]
      exact comap_evalZeroFirst_lt (hJlt _ (by omega))
  have hlastI : I (Fin.last _) ≤ P'.comap (evalZeroFirst k r κ) := by
    simp only [I, Fin.val_last]
    split_ifs with h0
    · have e : r + lp.length = r := by omega
      rw [e]; exact ker_zeroFirstVars_le_comap_evalZeroFirst _
    · rw [show r + lp.length - r = lp.length by omega, hJh]
  have := Desingularization.SemistableReduction.Charts.RegularChartDimension.le_height_of_chain (r + lp.length) I hp hs _ hlastI
  rw [← hlen]; push_cast at this ⊢; rwa [add_comm]

end Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
