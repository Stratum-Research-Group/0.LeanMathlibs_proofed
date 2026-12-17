import Mathlib

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries

variable {σ k : Type*} [Field k]

def seriesMaximalIdeal (σ k : Type*) [Field k] : Ideal (MvPowerSeries σ k) :=
  RingHom.ker (constantCoeff : MvPowerSeries σ k →+* k)

theorem mem_seriesMaximalIdeal {g : MvPowerSeries σ k} :
    g ∈ seriesMaximalIdeal σ k ↔ constantCoeff g = 0 :=
  RingHom.mem_ker

theorem seriesMaximalIdeal_eq :
    seriesMaximalIdeal σ k = IsLocalRing.maximalIdeal (MvPowerSeries σ k) := by
  ext g
  rw [mem_seriesMaximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

theorem one_notMem_seriesMaximalIdeal : (1 : MvPowerSeries σ k) ∉ seriesMaximalIdeal σ k := by
  rw [mem_seriesMaximalIdeal, map_one]
  exact one_ne_zero

theorem X_mem_seriesMaximalIdeal (s : σ) : (X s : MvPowerSeries σ k) ∈ seriesMaximalIdeal σ k :=
  mem_seriesMaximalIdeal.2 (constantCoeff_X s)

noncomputable abbrev seriesOrder (g : MvPowerSeries σ k) : ℕ∞ :=
  MvPowerSeries.order g

def linearPart (g : MvPowerSeries σ k) : σ → k :=
  fun t => coeff (Finsupp.single t 1) g

def linearPartMap (σ k : Type*) [Field k] : MvPowerSeries σ k →ₗ[k] (σ → k) where
  toFun := linearPart
  map_add' f g := by
    funext t
    simp [linearPart]
  map_smul' c g := by
    funext t
    simp [linearPart]

@[simp]
theorem linearPartMap_apply (g : MvPowerSeries σ k) : linearPartMap σ k g = linearPart g :=
  rfl

theorem linearPart_X [DecidableEq σ] (s : σ) :
    linearPart (X s : MvPowerSeries σ k) = Pi.single s 1 := by
  funext t
  simp only [linearPart, coeff_X, Pi.single_apply, Finsupp.single_left_inj one_ne_zero]

structure IsParameters (Y : σ → MvPowerSeries σ k) : Prop where
  mem_maximalIdeal : ∀ s, Y s ∈ seriesMaximalIdeal σ k
  linearIndependent : LinearIndependent k (fun s => linearPart (Y s))

theorem isParameters_X [Finite σ] : IsParameters (X : σ → MvPowerSeries σ k) := by
  classical
  refine ⟨X_mem_seriesMaximalIdeal, ?_⟩
  have h : (fun s => linearPart (X s : MvPowerSeries σ k)) = fun s => Pi.basisFun k σ s := by
    funext s
    rw [Pi.basisFun_apply, linearPart_X]
  rw [h]
  exact (Pi.basisFun k σ).linearIndependent

def IsStraightenable (Y : σ → MvPowerSeries σ k) : Prop :=
  ∃ φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k, ∀ s, φ (Y s) = X s

theorem isStraightenable_X : IsStraightenable (X : σ → MvPowerSeries σ k) :=
  ⟨AlgEquiv.refl, fun _ => rfl⟩

end LargeCharacteristic

end
