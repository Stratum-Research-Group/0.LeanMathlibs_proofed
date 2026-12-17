import LargeCharacteristic.LimitLemma.ProjectedData
import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.LimitLemma.ExpansionMap

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

theorem tailEmb_map_ideal_le {R : Type*} [Field R] {m : ℕ}
    (Ct : Centre (Fin m) R) (C' : Centre (Fin (m + 1)) R)
    (hY : ∀ i, C'.Y i.succ = tailEmb R m (Ct.Y i)) (hw : ∀ i, C'.w i.succ = Ct.w i) (a : ℝ) :
    Ideal.map (tailEmb R m).toRingHom (Ct.ideal a) ≤ C'.ideal a := by
  rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨Finsupp.cons 0 e, ?_, ?_⟩
  · simpa [exponentWeight, Fin.sum_univ_succ, hw] using he
  · simp [familyMonomial, Fin.prod_univ_succ, hY, map_prod, map_pow]

namespace Setting

variable {p n : ℕ}

theorem io_tailEmb (S : Setting.{u} p (n + 2)) (a : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) S.K')
    (ha : IsParameters a) (g : (S.tailSetting a ha).Lam) :
    S.io (tailEmb (PowerSeries S.k) (n + 1) g) = tailEmb S.K' (n + 1) ((S.tailSetting a ha).io g) := by
  have h := S.expansion_ringHom_eq_of_isIntegral_coeff (fun i : Fin (n + 1) => S.xi i.succ)
    (fun i => S.xi_isIntegral i.succ) (fun i => S.xi_nonunit i.succ)
    (S.io.comp (tailEmb (PowerSeries S.k) (n + 1)).toRingHom)
    ((tailEmb S.K' (n + 1)).toRingHom.comp (S.tailSetting a ha).io) ?_ ?_ ?_ ?_ ?_
  · exact congrArg (fun F => F g) h
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tailEmb,
      MvPowerSeries.rename_C]
    rw [S.io_isExpansion.apply_C, (S.tailSetting a ha).io_isExpansion.apply_C,
      MvPowerSeries.rename_C]
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tailEmb,
      MvPowerSeries.rename_X]
    rw [S.io_isExpansion.apply_X, (S.tailSetting a ha).io_isExpansion.apply_X, map_add,
      MvPowerSeries.rename_C, MvPowerSeries.rename_X]
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tailEmb,
      MvPowerSeries.rename_X]
    rw [S.io_isExpansion.apply_X]
    simp
  · intro f e
    exact S.io_isExpansion.isIntegral_coeff _ e
  · intro f e
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tailEmb]
    rw [MvPowerSeries.coeff_rename]
    exact IsIntegral.sum _ fun x _ => (S.tailSetting a ha).io_isExpansion.isIntegral_coeff _ x

theorem ubar_tailSetting_le (S : Setting.{u} p (n + 2)) (ctilde : MvPowerSeries (Fin (n + 1)) S.K')
    (a : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) S.K') (ha : IsParameters a)
    (hC : ∃ C' : Centre (Fin (n + 2)) S.K',
      C'.Y = Fin.cons (C (S.xi 0) + X 0 - tailEmb S.K' (n + 1) ctilde)
        (fun i => tailEmb S.K' (n + 1) (a i)) ∧ C'.w = S.centre.w ∧ S.centre.Equiv C')
    (h : MvPowerSeries (Fin (n + 1)) S.k) : (S.tailSetting a ha).ubar h ≤ S.ubar (S.embA h) := by
  obtain ⟨C', hC'Y, hC'w, hE⟩ := hC
  have hL : ∀ t, Ideal.map (tailEmb (PowerSeries S.k) (n + 1)).toRingHom
      ((S.tailSetting a ha).idealL t) ≤ S.idealL t := by
    intro t
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, Setting.idealL, Ideal.mem_comap]
    show S.io (tailEmb (PowerSeries S.k) (n + 1) g) ∈ S.centre.ideal t
    rw [S.io_tailEmb a ha, hE t]
    have hg' : (S.tailSetting a ha).io g ∈ (S.tailSetting a ha).centre.ideal t := hg
    refine tailEmb_map_ideal_le (S.tailSetting a ha).centre C' (fun i => ?_) (fun i => ?_) t
      (Ideal.mem_map_of_mem _ hg')
    · rw [hC'Y, Fin.cons_succ]
    · rw [hC'w]
  have hred : S.embA.toRingHom.comp (S.tailSetting a ha).red =
      S.red.comp (tailEmb (PowerSeries S.k) (n + 1)).toRingHom := by
    refine RingHom.ext fun g => ?_
    exact MvPowerSeries.rename_map _ _ g
  have key : ∀ t, Ideal.map S.embA.toRingHom ((S.tailSetting a ha).Fbar t) ≤ S.Fbar t := by
    intro t
    unfold Setting.Fbar
    rw [Ideal.map_map, hred, ← Ideal.map_map]
    exact Ideal.map_mono (hL t)
  unfold Setting.ubar
  exact iSup₂_le fun t ht => le_iSup₂_of_le t (key t (Ideal.mem_map_of_mem _ ht)) le_rfl

end Setting

end LimitLemma

end LargeCharacteristic

end
