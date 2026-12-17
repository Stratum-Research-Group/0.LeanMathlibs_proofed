import Mathlib

noncomputable section

universe u

namespace LargeCharacteristic.Mixed

section PowerSeriesSum

variable (σ τ : Type*) (κ : Type u) [CommRing κ]

private def powerSeriesSumFun (P : MvPowerSeries σ (MvPowerSeries τ κ)) : MvPowerSeries (σ ⊕ τ) κ :=
  fun m => MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).2
    (MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).1 P)

private def powerSeriesSumInv (Q : MvPowerSeries (σ ⊕ τ) κ) : MvPowerSeries σ (MvPowerSeries τ κ) :=
  fun x y => MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (x, y)) Q

variable {σ τ κ}

private theorem powerSeriesSum_coeffFun (P : MvPowerSeries σ (MvPowerSeries τ κ)) (m : σ ⊕ τ →₀ ℕ) :
    MvPowerSeries.coeff m (powerSeriesSumFun σ τ κ P) =
      MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).2
        (MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).1 P) := rfl

private theorem powerSeriesSum_coeffInv (Q : MvPowerSeries (σ ⊕ τ) κ) (x : σ →₀ ℕ) (y : τ →₀ ℕ) :
    MvPowerSeries.coeff y (MvPowerSeries.coeff x (powerSeriesSumInv σ τ κ Q)) =
      MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (x, y)) Q := rfl

private theorem powerSeriesSum_mul (P Q : MvPowerSeries σ (MvPowerSeries τ κ)) :
    powerSeriesSumFun σ τ κ (P * Q) = powerSeriesSumFun σ τ κ P * powerSeriesSumFun σ τ κ Q := by
  classical
  ext m
  rw [powerSeriesSum_coeffFun, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum]
  simp only [MvPowerSeries.coeff_mul, powerSeriesSum_coeffFun]
  rw [Finset.sum_sigma']
  set e := (Finsupp.sumFinsuppAddEquivProdFinsupp : (σ ⊕ τ →₀ ℕ) ≃+ _)
  have he : ∀ u : σ ⊕ τ →₀ ℕ, Finsupp.sumFinsuppEquivProdFinsupp u = e u := fun _ => rfl
  refine Finset.sum_bij' (fun z _ => (e.symm (z.1.1, z.2.1), e.symm (z.1.2, z.2.2)))
    (fun z _ => ⟨((e z.1).1, (e z.2).1), ((e z.1).2, (e z.2).2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← map_add, Prod.mk_add_mk, h.1, h.2, he]
    simp
  · rintro ⟨u, v⟩ h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, he, ← h, map_add, Prod.fst_add,
      Prod.snd_add, and_self]
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    simp
  · rintro ⟨u, v⟩ _
    simp
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    simp [he]

variable (σ τ κ)

def powerSeriesSumEquiv : MvPowerSeries σ (MvPowerSeries τ κ) ≃+* MvPowerSeries (σ ⊕ τ) κ where
  toFun := powerSeriesSumFun σ τ κ
  invFun := powerSeriesSumInv σ τ κ
  left_inv P := by
    ext x y
    rw [powerSeriesSum_coeffInv, powerSeriesSum_coeffFun]
    simp
  right_inv Q := by
    ext m
    rw [powerSeriesSum_coeffFun, powerSeriesSum_coeffInv]
    simp
  map_mul' := powerSeriesSum_mul
  map_add' P Q := by
    ext m
    simp [powerSeriesSum_coeffFun]

theorem powerSeriesSum_nonempty (σ τ : Type) [Fintype σ] [Fintype τ] :
    Nonempty (MvPowerSeries σ (MvPowerSeries τ κ) ≃+* MvPowerSeries (σ ⊕ τ) κ) :=
  ⟨powerSeriesSumEquiv σ τ κ⟩

end PowerSeriesSum

end LargeCharacteristic.Mixed

