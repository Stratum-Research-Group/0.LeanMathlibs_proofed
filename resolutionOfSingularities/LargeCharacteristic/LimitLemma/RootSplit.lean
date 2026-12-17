import LargeCharacteristic.LimitLemma.ProjectedData
import LargeCharacteristic.LimitLemma.CentreValuation
import LargeCharacteristic.Foundations.CentreIdeals
import LargeCharacteristic.Foundations.Hasse

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

variable {K : Type*} [Field K] {m : ℕ}

theorem rootSplit_constantCoeff_tailEmb (u : MvPowerSeries (Fin m) K) :
    constantCoeff (tailEmb K m u) = constantCoeff u := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  have h := coeff_embDomain_rename (Fin.succEmb m) u 0
  rw [Finsupp.embDomain_zero] at h
  exact h

def rootShiftFamily (d : MvPowerSeries (Fin m) K) : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) K :=
  Fin.cons (X 0 + tailEmb K m (d - C (constantCoeff d))) fun i => X i.succ

theorem rootShiftFamily_hasSubst (d : MvPowerSeries (Fin m) K) :
    HasSubst (rootShiftFamily d) := by
  refine hasSubst_of_constantCoeff_zero fun s => ?_
  refine Fin.cases ?_ (fun i => ?_) s
  · simp [rootShiftFamily, rootSplit_constantCoeff_tailEmb]
  · simp [rootShiftFamily]

theorem rootSplit_subst_tailEmb (d u : MvPowerSeries (Fin m) K) :
    (tailEmb K m u).subst (rootShiftFamily d) = tailEmb K m u := by
  have hX : HasSubst (X ∘ Fin.succ : Fin m → MvPowerSeries (Fin (m + 1)) K) := HasSubst.X_comp _
  show (rename Fin.succ u).subst (rootShiftFamily d) = rename Fin.succ u
  rw [rename_eq_subst, subst_comp_subst_apply hX (rootShiftFamily_hasSubst d)]
  congr 1
  funext i
  rw [Function.comp_apply, subst_X (rootShiftFamily_hasSubst d)]
  simp [rootShiftFamily]

def rootShiftHom (d : MvPowerSeries (Fin m) K) :
    MvPowerSeries (Fin (m + 1)) K →ₐ[K] MvPowerSeries (Fin (m + 1)) K :=
  substAlgHom (rootShiftFamily_hasSubst d)

theorem rootShiftHom_apply (d : MvPowerSeries (Fin m) K) (f : MvPowerSeries (Fin (m + 1)) K) :
    rootShiftHom d f = f.subst (rootShiftFamily d) := by
  simp [rootShiftHom]

private theorem rootSplit_neg_trunc (d : MvPowerSeries (Fin m) K) :
    -d - C (constantCoeff (-d)) = -(d - C (constantCoeff d)) := by
  rw [map_neg, map_neg]
  ring

private theorem rootSplit_comp (d : MvPowerSeries (Fin m) K) (f : MvPowerSeries (Fin (m + 1)) K) :
    rootShiftHom d (rootShiftHom (-d) f) = f := by
  rw [rootShiftHom_apply, rootShiftHom_apply,
    subst_comp_subst_apply (rootShiftFamily_hasSubst _) (rootShiftFamily_hasSubst _)]
  have hfam : (fun s => (rootShiftFamily (-d) s).subst (rootShiftFamily d)) = X := by
    funext s
    refine Fin.cases ?_ (fun i => ?_) s
    · rw [show rootShiftFamily (-d) 0 = X 0 + tailEmb K m (-d - C (constantCoeff (-d))) from rfl,
        subst_add (rootShiftFamily_hasSubst d), subst_X (rootShiftFamily_hasSubst d),
        rootSplit_subst_tailEmb, rootSplit_neg_trunc, map_neg]
      rw [show rootShiftFamily d 0 = X 0 + tailEmb K m (d - C (constantCoeff d)) from rfl]
      ring
    · rw [show rootShiftFamily (-d) i.succ = X i.succ from rfl,
        subst_X (rootShiftFamily_hasSubst d)]
      rfl
  rw [hfam, subst_self]
  rfl

def rootShift (d : MvPowerSeries (Fin m) K) :
    MvPowerSeries (Fin (m + 1)) K ≃ₐ[K] MvPowerSeries (Fin (m + 1)) K :=
  AlgEquiv.ofAlgHom (rootShiftHom d) (rootShiftHom (-d))
    (AlgHom.ext fun f => rootSplit_comp d f)
    (AlgHom.ext fun f => by simpa using rootSplit_comp (-d) f)

theorem rootShift_apply (d : MvPowerSeries (Fin m) K) (f : MvPowerSeries (Fin (m + 1)) K) :
    rootShift d f = f.subst (rootShiftFamily d) :=
  rootShiftHom_apply d f

theorem rootShift_tailEmb (d u : MvPowerSeries (Fin m) K) :
    rootShift d (tailEmb K m u) = tailEmb K m u := by
  rw [rootShift_apply, rootSplit_subst_tailEmb]

theorem rootShift_X_zero (d : MvPowerSeries (Fin m) K) :
    rootShift d (X 0) = X 0 + tailEmb K m (d - C (constantCoeff d)) := by
  rw [rootShift_apply, subst_X (rootShiftFamily_hasSubst d)]
  rfl

theorem rootShift_X_succ (d : MvPowerSeries (Fin m) K) (i : Fin m) :
    rootShift d (X i.succ) = X i.succ := by
  rw [rootShift_apply, subst_X (rootShiftFamily_hasSubst d)]
  rfl

theorem rootShift_X_sub {d : MvPowerSeries (Fin m) K} (hd : constantCoeff d = 0) :
    rootShift d (X 0 - tailEmb K m d) = X 0 := by
  rw [map_sub, rootShift_X_zero, rootShift_tailEmb, hd, map_zero, sub_zero]
  ring

theorem rootSplit_finSuccEquiv_tailEmb (u : MvPowerSeries (Fin m) K) :
    MvPowerSeries.finSuccEquiv K m (tailEmb K m u) = PowerSeries.C u := by
  ext l e
  rw [coeff_coeff_finSuccEquiv, PowerSeries.coeff_C]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [if_pos rfl]
    have : (Finsupp.cons 0 e : Fin (m + 1) →₀ ℕ) = Finsupp.embDomain (Fin.succEmb m) e := by
      ext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Finsupp.cons_zero]
        rw [Finsupp.embDomain_of_notMem_range]
        rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero i hi
      · simp only [Finsupp.cons_succ]
        exact (Finsupp.embDomain_apply_self (Fin.succEmb m) e i).symm
    rw [this]
    exact coeff_embDomain_rename (Fin.succEmb m) u e
  · rw [if_neg hl.ne', map_zero]
    refine coeff_rename_eq_zero _ _ ?_
    rintro ⟨x, hx⟩
    have h := congrArg (fun f : Fin (m + 1) →₀ ℕ => f 0) hx
    simp only [Finsupp.cons_zero] at h
    rw [Finsupp.mapDomain_of_notMem_range] at h
    · exact hl.ne' h.symm
    · rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi

def rootCoeff (d : MvPowerSeries (Fin m) K) (G : MvPowerSeries (Fin (m + 1)) K) (l : ℕ) :
    MvPowerSeries (Fin m) K :=
  PowerSeries.coeff l (MvPowerSeries.finSuccEquiv K m (rootShift d G))

def rootHasse (d : MvPowerSeries (Fin m) K) (i : ℕ) (G : MvPowerSeries (Fin (m + 1)) K) :
    MvPowerSeries (Fin (m + 1)) K :=
  (rootShift d).symm (hasseDeriv (Finsupp.single 0 i) (rootShift d G))

theorem rootSplit_centreValuation_nonneg {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) (a : MvPowerSeries σ k) : 0 ≤ centreValuation C a := by
  rw [centreValuation_apply, ← centreValuation_toWithTop_zero]
  exact centreValuation_toWithTop_monotone (zero_le : (0 : ℝ≥0∞) ≤ _)

theorem rootSplit_le_weight {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k} (hφ : ∀ s, φ (C.Y s) = X s)
    {a : MvPowerSeries σ k} {s : ℝ} (hs : (s : WithTop ℝ) ≤ centreValuation C a)
    {e : σ →₀ ℕ} (he : coeff e (φ a) ≠ 0) : s ≤ exponentWeight C.w e := by
  have hw : 0 ≤ exponentWeight C.w e :=
    Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (C.nonneg t)
  have h1 : C.value a ≤ ENNReal.ofReal (exponentWeight C.w e) := by
    rw [C.value_eq_iInf hφ]
    exact iInf₂_le e he
  have h2 := centreValuation_toWithTop_monotone h1
  rw [centreValuation_apply] at hs
  have h3 := hs.trans h2
  rw [ENNReal.ofReal_eq_coe_nnreal hw, centreValuation_toWithTop_coe] at h3
  exact_mod_cast h3

theorem rootSplit_le_of_weight {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k} (hφ : ∀ s, φ (C.Y s) = X s)
    {a : MvPowerSeries σ k} {u : ℝ} (hu : ∀ e, coeff e (φ a) ≠ 0 → u ≤ exponentWeight C.w e) :
    (u : WithTop ℝ) ≤ centreValuation C a := by
  rcases le_or_gt u 0 with h0 | h0
  · exact (WithTop.coe_le_coe.2 h0).trans (rootSplit_centreValuation_nonneg C a)
  · have hmem : a ∈ C.ideal u := (C.mem_ideal_iff hφ u a).2 hu
    have hv := C.le_value (a := ⟨u, h0.le⟩) hmem
    rw [centreValuation_apply]
    exact centreValuation_toWithTop_monotone hv

theorem rootSplit_exponentWeight_cons (R : ℝ) (w : Fin m → ℝ) (l : ℕ) (e : Fin m →₀ ℕ) :
    exponentWeight (Fin.cons R w : Fin (m + 1) → ℝ) (Finsupp.cons l e) =
      l * R + exponentWeight w e := by
  unfold exponentWeight
  rw [Fin.sum_univ_succ]
  simp [Finsupp.cons_zero, Finsupp.cons_succ, Fin.cons_zero, Fin.cons_succ]

def rootSplitMap (φ : MvPowerSeries (Fin m) K ≃ₐ[K] MvPowerSeries (Fin m) K) :
    PowerSeries (MvPowerSeries (Fin m) K) ≃ₐ[K] PowerSeries (MvPowerSeries (Fin m) K) :=
  AlgEquiv.ofAlgHom (PowerSeries.mapAlgHom φ.toAlgHom) (PowerSeries.mapAlgHom φ.symm.toAlgHom)
    (AlgHom.ext fun f => PowerSeries.ext fun l => by
      simp [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map])
    (AlgHom.ext fun f => PowerSeries.ext fun l => by
      simp [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map])

theorem rootSplitMap_apply_coeff (φ : MvPowerSeries (Fin m) K ≃ₐ[K] MvPowerSeries (Fin m) K)
    (f : PowerSeries (MvPowerSeries (Fin m) K)) (l : ℕ) :
    PowerSeries.coeff l (rootSplitMap φ f) = φ (PowerSeries.coeff l f) := by
  simp [rootSplitMap, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]

theorem rootSplit_le_centreValuation_iff (Ct : Centre (Fin m) K) (C' : Centre (Fin (m + 1)) K)
    {d : MvPowerSeries (Fin m) K} (hd : constantCoeff d = 0) (R : ℝ)
    (hY : C'.Y = Fin.cons (X 0 - tailEmb K m d) fun i => tailEmb K m (Ct.Y i))
    (hw : C'.w = Fin.cons R Ct.w) (G : MvPowerSeries (Fin (m + 1)) K) (t : ℝ) :
    (t : WithTop ℝ) ≤ centreValuation C' G ↔
      ∀ l : ℕ, ((t - l * R : ℝ) : WithTop ℝ) ≤ centreValuation Ct (rootCoeff d G l) := by
  obtain ⟨φt, hφt⟩ := (isParameters_iff_isStraightenable Ct.Y).1 Ct.isParameters
  set F := MvPowerSeries.finSuccEquiv K m with hF
  set Φ : MvPowerSeries (Fin (m + 1)) K ≃ₐ[K] MvPowerSeries (Fin (m + 1)) K :=
    ((rootShift d).trans F).trans ((rootSplitMap φt).trans F.symm) with hΦdef
  have hΦapp : ∀ H, F (Φ H) = rootSplitMap φt (F (rootShift d H)) := fun H => by
    simp [hΦdef]
  have hFsymmC : ∀ u, F.symm (PowerSeries.C u) = tailEmb K m u := fun u => by
    rw [AlgEquiv.symm_apply_eq, hF, rootSplit_finSuccEquiv_tailEmb]
  have hΦ : ∀ s, Φ (C'.Y s) = X s := by
    intro s
    refine Fin.cases ?_ (fun i => ?_) s
    · rw [hY, Fin.cons_zero]
      apply F.injective
      rw [hΦapp, rootShift_X_sub hd, hF, finSuccEquiv_X_zero]
      ext l
      rw [rootSplitMap_apply_coeff, PowerSeries.coeff_X]
      split_ifs <;> simp
    · rw [hY, Fin.cons_succ]
      apply F.injective
      rw [hΦapp, rootShift_tailEmb, hF, rootSplit_finSuccEquiv_tailEmb, finSuccEquiv_X_succ]
      refine PowerSeries.ext fun l => ?_
      rw [rootSplitMap_apply_coeff, PowerSeries.coeff_C, PowerSeries.coeff_C]
      split_ifs
      · exact hφt i
      · exact map_zero φt
  have hcoeff : ∀ (l : ℕ) (e : Fin m →₀ ℕ),
      coeff (Finsupp.cons l e) (Φ G) = coeff e (φt (rootCoeff d G l)) := by
    intro l e
    rw [← coeff_coeff_finSuccEquiv, ← hF, hΦapp, rootSplitMap_apply_coeff]
    rfl
  constructor
  · intro ht l
    refine rootSplit_le_of_weight Ct (φ := φt) hφt fun e he => ?_
    rw [← hcoeff] at he
    have h1 := rootSplit_le_weight C' (φ := Φ) hΦ ht he
    rw [hw, rootSplit_exponentWeight_cons] at h1
    linarith
  · intro H
    refine rootSplit_le_of_weight C' (φ := Φ) hΦ fun E hE => ?_
    rw [← Finsupp.cons_tail E, hcoeff] at hE
    have h1 := rootSplit_le_weight Ct (φ := φt) hφt (H (E 0)) hE
    rw [hw, ← Finsupp.cons_tail E, rootSplit_exponentWeight_cons]
    linarith

end LimitLemma

end LargeCharacteristic
