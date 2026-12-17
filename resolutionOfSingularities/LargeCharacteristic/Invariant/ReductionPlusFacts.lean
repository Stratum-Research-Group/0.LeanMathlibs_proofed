import LargeCharacteristic.Invariant.ReductionStepsDefs
import LargeCharacteristic.Invariant.ReductionLifts
import LargeCharacteristic.LimitLemma.TailSetting

noncomputable section

namespace LargeCharacteristic

open LimitLemma Polynomial
open scoped ENNReal NNReal

variable {p m : ℕ} [Fact p.Prime] {ι : Type*}

theorem reductionPlus_facts (S : Setting p (m + 1)) (F : MonicSystem S.Lam ι) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι)
    (hint : IsIntegral (PowerSeries S.k) (MvPowerSeries.constantCoeff (c i)))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y →
      MvPowerSeries.constantCoeff (c i) * y ≠ 1) :
    (MonicSystem.plusSetting S (c i) hint hnu).maxWeight = 1 ∧
      (F.deg : ℝ≥0∞) ≤ (MonicSystem.plusSetting S (c i) hint hnu).nuK
        (Polynomial.eval₂ (tailEmb (PowerSeries S.k) (m + 1)).toRingHom (MvPowerSeries.X 0)
          (F.f i)) ∧
      (∀ h : S.Ser, S.ubar h ≤ (MonicSystem.plusSetting S (c i) hint hnu).ubar
        (tailEmb S.k (m + 1) h)) ∧
      ∀ (gl : S.Lam) (a : ℝ), gl ∈ S.idealL a ↔
        tailEmb (PowerSeries S.k) (m + 1) gl ∈ (MonicSystem.plusSetting S (c i) hint hnu).idealL a := by
  set P := MonicSystem.plusSetting S (c i) hint hnu with hP
  have hcentre : ∀ (g : S.BB) (a : ℝ), g ∈ S.centre.ideal a ↔
      tailEmb S.K' (m + 1) g ∈ P.centre.ideal a := fun g a =>
    ⟨fun hg => tailEmb_map_ideal_le S.centre P.centre (fun _ => rfl) (fun _ => rfl) a
        (Ideal.mem_map_of_mem _ hg),
      fun hg => mem_ideal_of_tailEmb_mem S.centre P.centre
        (c := c i - MvPowerSeries.C (MvPowerSeries.constantCoeff (c i))) (by simp) rfl
        (fun _ => rfl) a hg⟩
  have h4 : ∀ (gl : S.Lam) (a : ℝ), gl ∈ S.idealL a ↔
      tailEmb (PowerSeries S.k) (m + 1) gl ∈ P.idealL a := fun gl a => by
    show S.io gl ∈ S.centre.ideal a ↔
      P.io (tailEmb (PowerSeries S.k) (m + 1) gl) ∈ P.centre.ideal a
    have e := MonicSystem.reductionLifts_io_tailEmb S (c i) hint hnu gl
    exact (hcentre (S.io gl) a).trans (iff_of_eq (congrArg (· ∈ P.centre.ideal a) e.symm))
  refine ⟨?_, ?_, ?_, h4⟩
  · unfold Setting.maxWeight
    apply le_antisymm
    · exact ciSup_le fun j => Fin.cases (by simp [MonicSystem.plusSetting])
        (fun s => by simpa [MonicSystem.plusSetting] using hadm.1 s) j
    · exact le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [MonicSystem.plusSetting])
  ·
    set c₀ := MvPowerSeries.constantCoeff (c i)
    set tB : S.BB →+* P.BB := (tailEmb S.K' (m + 1)).toRingHom
    set Y₀ : P.BB := P.centre.Y 0
    have hY₀ : Y₀ = MvPowerSeries.X 0 - tB (c i - MvPowerSeries.C c₀) := rfl
    have hYmem : ∀ n : ℕ, Y₀ ^ n ∈ P.centre.ideal n := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, Nat.cast_zero, P.centre.ideal_of_nonpos le_rfl]
        exact Submodule.mem_top
      | succ n ih =>
        have h1 : Y₀ ∈ P.centre.ideal 1 := P.centre.Y_mem_ideal 0
        have := P.centre.ideal_mul_le n 1 (Ideal.mul_mem_mul ih h1)
        rw [pow_succ]
        exact_mod_cast this
    have hio : P.io (Polynomial.eval₂ (tailEmb (PowerSeries S.k) (m + 1)).toRingHom
        (MvPowerSeries.X 0) (F.f i)) =
        Polynomial.eval₂ tB Y₀ (Polynomial.taylor (c i) ((F.f i).map S.io)) := by
      let tΛ : S.Lam →+* P.Lam := (tailEmb (PowerSeries S.k) (m + 1)).toRingHom
      change P.io (Polynomial.eval₂ tΛ (MvPowerSeries.X 0) (F.f i)) = _
      rw [Polynomial.hom_eval₂]
      have hcomp : P.io.comp tΛ = tB.comp S.io :=
        RingHom.ext fun g => MonicSystem.reductionLifts_io_tailEmb S (c i) hint hnu g
      have hX : P.io (MvPowerSeries.X 0) = MvPowerSeries.C c₀ + MvPowerSeries.X 0 := by
        have := P.io_isExpansion.apply_X 0
        simp only [P, MonicSystem.plusSetting, Fin.cons_zero] at this
        exact this
      rw [hcomp, hX, ← eval₂_map]
      have hF : (F.f i).map S.io = (Polynomial.taylor (c i) ((F.f i).map S.io)).comp
          (X - Polynomial.C (c i)) := by
        rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
      conv_lhs => rw [hF]
      rw [eval₂_comp]
      congr 1
      rw [hY₀]
      show Polynomial.eval₂ tB (MvPowerSeries.C c₀ + MvPowerSeries.X 0) (X - Polynomial.C (c i)) =
        MvPowerSeries.X 0 - tB (c i - MvPowerSeries.C c₀)
      have hC : tB (MvPowerSeries.C c₀) = MvPowerSeries.C c₀ := (tailEmb S.K' (m + 1)).commutes c₀
      rw [eval₂_sub, eval₂_X, eval₂_C, map_sub, hC]
      have key : ∀ a x b : P.BB, a + x - b = x - (b - a) := fun a x b => by ring
      exact key _ _ _
    have hmem : P.io (Polynomial.eval₂ (tailEmb (PowerSeries S.k) (m + 1)).toRingHom
        (MvPowerSeries.X 0) (F.f i)) ∈ P.centre.ideal F.deg := by
      rw [hio, eval₂_eq_sum_range]
      have hdeg : (Polynomial.taylor (c i) ((F.f i).map S.io)).natDegree = F.deg := by
        rw [natDegree_taylor]
        exact (F.map S.io).natDegree_eq i
      rw [hdeg]
      refine Ideal.sum_mem _ fun n hn => ?_
      have hn' : n ≤ F.deg := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      by_cases hnμ : n = F.deg
      · have h1 : (Polynomial.taylor (c i) ((F.f i).map S.io)).coeff n = 1 := by
          rw [hnμ, ← hdeg]
          show (taylor (c i) _).leadingCoeff = 1
          rw [leadingCoeff_taylor]
          exact (F.map S.io).monic i
        rw [h1, map_one, one_mul, ← hnμ]
        exact hYmem n
      · have hc := hadm.2 i (F.deg - n) (by omega) (by rw [MonicSystem.map_deg]; omega)
        simp only [MonicSystem.map_f, MonicSystem.map_deg, show F.deg - (F.deg - n) = n by omega]
          at hc
        have hc' := (hcentre _ _).1 hc
        have := P.centre.ideal_mul_le _ _ (Ideal.mul_mem_mul hc' (hYmem n))
        have hcast : ((F.deg - n : ℕ) : ℝ) + (n : ℝ) = (F.deg : ℝ) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hn']
        rw [hcast] at this
        exact this
    have := P.centre.le_value (a := (F.deg : ℝ≥0)) (by exact_mod_cast hmem)
    unfold Setting.nuK
    exact_mod_cast this
  · have key : ∀ t, Ideal.map (tailEmb S.k (m + 1)).toRingHom (S.Fbar t) ≤ P.Fbar t := by
      intro t
      refine Ideal.map_le_of_le_comap (Ideal.map_le_of_le_comap fun gl hgl => ?_)
      show (tailEmb S.k (m + 1)).toRingHom (S.red gl) ∈ P.Fbar t
      have hc : (tailEmb S.k (m + 1)).toRingHom (S.red gl) =
          P.red (tailEmb (PowerSeries S.k) (m + 1) gl) := MvPowerSeries.rename_map _ _ gl
      rw [hc]
      exact Ideal.mem_map_of_mem _ ((h4 gl t).1 hgl)
    intro h
    unfold Setting.ubar
    exact iSup₂_le fun t ht => le_iSup₂_of_le t (key t (Ideal.mem_map_of_mem _ ht)) le_rfl

end LargeCharacteristic

end
