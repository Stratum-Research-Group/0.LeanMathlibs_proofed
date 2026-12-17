import LargeCharacteristic.Invariant.TayAdmissible

noncomputable section

namespace LargeCharacteristic

def riTaySplitFun {ζ ϑ K : Type*} [CommRing K] (g : MvPowerSeries (ζ ⊕ ϑ) K) :
    MvPowerSeries ζ (MvPowerSeries ϑ K) :=
  fun bz bv => MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (bz, bv)) g

theorem riTaySplitFun_coeff {ζ ϑ K : Type*} [CommRing K] (g : MvPowerSeries (ζ ⊕ ϑ) K)
    (bz : ζ →₀ ℕ) (bv : ϑ →₀ ℕ) :
    MvPowerSeries.coeff bv (MvPowerSeries.coeff bz (riTaySplitFun g)) =
      MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (bz, bv)) g := rfl

def riTaySplit (ζ ϑ K : Type*) [CommRing K] :
    MvPowerSeries (ζ ⊕ ϑ) K →+* MvPowerSeries ζ (MvPowerSeries ϑ K) where
  toFun := riTaySplitFun
  map_one' := by
    classical
    refine MvPowerSeries.ext fun bz => MvPowerSeries.ext fun bv => ?_
    rw [riTaySplitFun_coeff, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    by_cases hz : bz = 0
    · subst hz
      rw [if_pos rfl, MvPowerSeries.coeff_one]
      by_cases hv : bv = 0
      · subst hv
        simp
      · rw [if_neg hv, if_neg]
        intro h
        apply hv
        have := congrArg (fun x => (Finsupp.sumFinsuppAddEquivProdFinsupp x).2) h
        simpa using this
    · rw [if_neg hz, map_zero, if_neg]
      intro h
      apply hz
      have := congrArg (fun x => (Finsupp.sumFinsuppAddEquivProdFinsupp x).1) h
      simpa using this
  map_mul' f g := by
    classical
    refine MvPowerSeries.ext fun bz => MvPowerSeries.ext fun bv => ?_
    rw [riTaySplitFun_coeff, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum]
    simp_rw [MvPowerSeries.coeff_mul, riTaySplitFun_coeff]
    rw [← Finset.sum_product']
    set e := (Finsupp.sumFinsuppAddEquivProdFinsupp : (ζ ⊕ ϑ →₀ ℕ) ≃+ (ζ →₀ ℕ) × (ϑ →₀ ℕ)) with he
    symm
    refine Finset.sum_nbij' (fun x => (e.symm (x.1.1, x.2.1), e.symm (x.1.2, x.2.2)))
      (fun y => (((e y.1).1, (e y.2).1), ((e y.1).2, (e y.2).2))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, c, d⟩ h
      simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
      rw [← map_add, Prod.mk_add_mk, h.1, h.2]
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
      have h' := congrArg e h
      rw [map_add, AddEquiv.apply_symm_apply] at h'
      exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
    · rintro ⟨⟨a, b⟩, c, d⟩ -
      simp
    · rintro ⟨x, y⟩ -
      simp
    · rintro ⟨⟨a, b⟩, c, d⟩ -
      rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem riTaySplit_coeff {ζ ϑ K : Type*} [CommRing K] (g : MvPowerSeries (ζ ⊕ ϑ) K)
    (bz : ζ →₀ ℕ) (bv : ϑ →₀ ℕ) :
    MvPowerSeries.coeff bv (MvPowerSeries.coeff bz (riTaySplit ζ ϑ K g)) =
      MvPowerSeries.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (bz, bv)) g := by
  rw [← riTaySplitFun_coeff]
  rfl

section SplitFacts

variable {ζ ϑ K : Type*} [CommRing K]

theorem riTaySplit_symm_eq_iff (bz : ζ →₀ ℕ) (bv : ϑ →₀ ℕ) (x : ζ ⊕ ϑ →₀ ℕ) :
    Finsupp.sumFinsuppAddEquivProdFinsupp.symm (bz, bv) = x ↔
      bz = Finsupp.comapDomain Sum.inl x Sum.inl_injective.injOn ∧
        bv = Finsupp.comapDomain Sum.inr x Sum.inr_injective.injOn := by
  rw [AddEquiv.symm_apply_eq]
  simp [Finsupp.sumFinsuppAddEquivProdFinsupp, Finsupp.sumFinsuppEquivProdFinsupp, Prod.ext_iff]

theorem riTaySplit_X_inl (z : ζ) :
    riTaySplit ζ ϑ K (MvPowerSeries.X (Sum.inl z)) = MvPowerSeries.X z := by
  classical
  refine MvPowerSeries.ext fun bz => MvPowerSeries.ext fun bv => ?_
  rw [riTaySplit_coeff, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  have hl : Finsupp.comapDomain Sum.inl (Finsupp.single (Sum.inl z : ζ ⊕ ϑ) 1)
      Sum.inl_injective.injOn = Finsupp.single z 1 := by
    ext x
    simp
  have hr : Finsupp.comapDomain Sum.inr (Finsupp.single (Sum.inl z : ζ ⊕ ϑ) 1)
      Sum.inr_injective.injOn = 0 := by
    ext x
    simp [Finsupp.single_apply]
  simp only [riTaySplit_symm_eq_iff, hl, hr]
  by_cases h : bz = Finsupp.single z 1
  · rw [if_pos h, MvPowerSeries.coeff_one]
    simp [h]
  · rw [if_neg h, map_zero]
    simp [h]

theorem riTaySplit_rename_inr (h : MvPowerSeries ϑ K) :
    riTaySplit ζ ϑ K (MvPowerSeries.rename (Function.Embedding.inr : ϑ ↪ ζ ⊕ ϑ) h) =
      MvPowerSeries.C h := by
  classical
  refine MvPowerSeries.ext fun bz => MvPowerSeries.ext fun bv => ?_
  rw [riTaySplit_coeff, MvPowerSeries.coeff_C]
  by_cases hz : bz = 0
  · subst hz
    have he : Finsupp.sumFinsuppAddEquivProdFinsupp.symm ((0 : ζ →₀ ℕ), bv) =
        Finsupp.embDomain (Function.Embedding.inr : ϑ ↪ ζ ⊕ ϑ) bv := by
      rw [riTaySplit_symm_eq_iff]
      constructor
      · ext x
        simp
      · ext x
        rw [Finsupp.comapDomain_apply]
        exact (Finsupp.embDomain_apply_self (Function.Embedding.inr : ϑ ↪ ζ ⊕ ϑ) bv x).symm
    rw [he, MvPowerSeries.coeff_embDomain_rename, if_pos rfl]
  · rw [if_neg hz, map_zero]
    apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨y, hy⟩
    apply hz
    have := (riTaySplit_symm_eq_iff bz bv _).1 hy.symm
    rw [this.1]
    ext x
    simp [Finsupp.comapDomain_apply, Finsupp.mapDomain_of_notMem_range]

theorem riTaySplit_C (a : K) :
    riTaySplit ζ ϑ K (MvPowerSeries.C a) = MvPowerSeries.C (MvPowerSeries.C a) := by
  rw [← riTaySplit_rename_inr (ζ := ζ), MvPowerSeries.rename_C]

theorem riTaySplit_X_inr (v : ϑ) :
    riTaySplit ζ ϑ K (MvPowerSeries.X (Sum.inr v)) = MvPowerSeries.C (MvPowerSeries.X v) := by
  rw [← riTaySplit_rename_inr (ζ := ζ), MvPowerSeries.rename_X]
  rfl

end SplitFacts

end LargeCharacteristic

end
