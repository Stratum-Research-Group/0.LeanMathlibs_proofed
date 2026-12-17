import LargeCharacteristic.LimitLemma.ExpansionRing

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries

universe u

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

abbrev valO : S.Oint →+* S.K' :=
  (integralClosure (PowerSeries S.k) S.K').val.toRingHom

theorem valO_apply (z : S.Oint) : S.valO z = (z : S.K') := rfl

theorem map_valO_injective :
    Function.Injective (MvPowerSeries.map (σ := Fin n) S.valO) := by
  intro f g h
  refine MvPowerSeries.ext fun e => ?_
  apply Subtype.ext
  have := congrArg (coeff e) h
  simpa [coeff_map] using this

theorem negXiO_pow_mem (i : Fin n) : ∃ N : ℕ, (-S.xiO i) ^ N ∈ S.lamIdeal := by
  obtain ⟨N, hN⟩ := S.xiO_pow_mem i
  refine ⟨N, ?_⟩
  rw [neg_pow]
  exact Ideal.mul_mem_left _ _ hN

theorem exists_expansionO :
    ∃ Φ : S.Lam →+* MvPowerSeries (Fin n) S.Oint,
      (∀ r, Φ (C r) = C (algebraMap (PowerSeries S.k) S.Oint r)) ∧
        ∀ i, Φ (X i) = C (S.xiO i) + X i :=
  AdicSubst.exists_ringHom S.lamIdeal (fun i => C (S.xiO i) + X i) fun i => by
    simpa using S.xiO_pow_mem i

def expansionO : S.Lam →+* MvPowerSeries (Fin n) S.Oint :=
  S.exists_expansionO.choose

theorem expansionO_C (r : PowerSeries S.k) :
    S.expansionO (C r) = C (algebraMap (PowerSeries S.k) S.Oint r) :=
  S.exists_expansionO.choose_spec.1 r

theorem expansionO_X (i : Fin n) : S.expansionO (X i) = C (S.xiO i) + X i :=
  S.exists_expansionO.choose_spec.2 i

def expansion : S.Lam →+* S.BB :=
  (MvPowerSeries.map S.valO).comp S.expansionO

theorem expansion_isExpansion : S.IsExpansion S.expansion where
  apply_C r := by
    simp only [expansion, RingHom.comp_apply, expansionO_C, map_C]
    rfl
  apply_X i := by
    simp only [expansion, RingHom.comp_apply, expansionO_X, map_add, map_C, map_X]
    rfl
  isIntegral_coeff g e := by
    simp only [expansion, RingHom.comp_apply, coeff_map]
    exact (coeff e (S.expansionO g)).2

def liftOFun {φ : S.Lam →+* S.BB} (hφ : S.IsExpansion φ) (g : S.Lam) :
    MvPowerSeries (Fin n) S.Oint :=
  fun e => ⟨coeff e (φ g), hφ.isIntegral_coeff g e⟩

theorem map_liftOFun {φ : S.Lam →+* S.BB} (hφ : S.IsExpansion φ) (g : S.Lam) :
    MvPowerSeries.map S.valO (S.liftOFun hφ g) = φ g := by
  ext e
  rw [coeff_map]
  rfl

def liftO {φ : S.Lam →+* S.BB} (hφ : S.IsExpansion φ) : S.Lam →+* MvPowerSeries (Fin n) S.Oint where
  toFun := S.liftOFun hφ
  map_one' := S.map_valO_injective (by rw [map_liftOFun, map_one, map_one])
  map_mul' g h := S.map_valO_injective (by rw [map_liftOFun, map_mul, map_mul, map_liftOFun, map_liftOFun])
  map_zero' := S.map_valO_injective (by rw [map_liftOFun, map_zero, map_zero])
  map_add' g h := S.map_valO_injective (by rw [map_liftOFun, map_add, map_add, map_liftOFun, map_liftOFun])

theorem map_liftO {φ : S.Lam →+* S.BB} (hφ : S.IsExpansion φ) (g : S.Lam) :
    MvPowerSeries.map S.valO (S.liftO hφ g) = φ g :=
  S.map_liftOFun hφ g

theorem eq_expansion {φ : S.Lam →+* S.BB} (hφ : S.IsExpansion φ) : φ = S.expansion := by
  have hlift : S.liftO hφ = S.expansionO := by
    refine AdicSubst.ringHom_eq_of_isHausdorff S.lamIdeal _ _ (fun r => ?_) (fun i => ?_)
      (fun i => ?_)
    · apply S.map_valO_injective
      rw [map_liftO, hφ.apply_C, expansionO_C, map_C]
      rfl
    · apply S.map_valO_injective
      rw [map_liftO, hφ.apply_X, expansionO_X, map_add, map_C, map_X]
      rfl
    · have : S.liftO hφ (X i) = C (S.xiO i) + X i := by
        apply S.map_valO_injective
        rw [map_liftO, hφ.apply_X, map_add, map_C, map_X]
        rfl
      rw [this]
      simpa using S.xiO_pow_mem i
  ext1 g
  rw [← S.map_liftO hφ g, hlift]
  rfl

theorem expansion_io_isExpansion : S.IsExpansion S.io := by
  classical
  have h : ∃ φ, S.IsExpansion φ := ⟨_, S.expansion_isExpansion⟩
  unfold io
  rw [dif_pos h]
  exact h.choose_spec

theorem io_eq_expansion : S.io = S.expansion :=
  S.eq_expansion S.expansion_io_isExpansion

theorem expansionO_injective : Function.Injective S.expansionO := by
  obtain ⟨Ψ, hΨC, hΨX⟩ := AdicSubst.exists_ringHom (A := S.Oint) S.lamIdeal
    (fun i => C (-S.xiO i) + X i) fun i => by simpa using S.negXiO_pow_mem i
  have hcomp : Ψ.comp S.expansionO = MvPowerSeries.map (algebraMap (PowerSeries S.k) S.Oint) := by
    refine AdicSubst.ringHom_eq_of_isHausdorff S.lamIdeal _ _ (fun r => ?_) (fun i => ?_)
      (fun i => ?_)
    · rw [RingHom.comp_apply, expansionO_C, hΨC, map_C]
      rfl
    · rw [RingHom.comp_apply, expansionO_X, map_add, hΨC, hΨX, map_X]
      rw [← add_assoc, ← map_add]
      simp
    · refine ⟨1, ?_⟩
      rw [RingHom.comp_apply, expansionO_X, map_add, hΨC, hΨX]
      simp
  have hinj : Function.Injective (MvPowerSeries.map (σ := Fin n)
      (algebraMap (PowerSeries S.k) S.Oint)) := by
    intro f g h
    refine MvPowerSeries.ext fun e => ?_
    apply S.Oint_algebraMap_injective'
    have := congrArg (coeff e) h
    simpa [coeff_map] using this
  intro f g h
  apply hinj
  rw [← hcomp, RingHom.comp_apply, RingHom.comp_apply, h]

theorem expansion_injective : Function.Injective S.expansion :=
  S.map_valO_injective.comp S.expansionO_injective

theorem residue_expansionO_coeff (g : S.Lam) (f : Fin n →₀ ℕ) :
    IsLocalRing.residue S.Oint (coeff f (S.expansionO g)) =
      IsLocalRing.residue S.Oint (algebraMap (PowerSeries S.k) S.Oint (coeff f g)) := by
  have hξ : ∀ i, IsLocalRing.residue S.Oint (S.xiO i) = 0 := fun i =>
    (IsLocalRing.residue_eq_zero_iff _).2 (S.xiO_mem_maximalIdeal i)
  have h := AdicSubst.ringHom_eq_of_isNilpotent
    ((MvPowerSeries.map (IsLocalRing.residue S.Oint)).comp S.expansionO)
    (MvPowerSeries.map ((IsLocalRing.residue S.Oint).comp (algebraMap (PowerSeries S.k) S.Oint)))
    (fun r => by rw [RingHom.comp_apply, expansionO_C, map_C, map_C]; rfl)
    (fun i => by rw [RingHom.comp_apply, expansionO_X, map_add, map_C, map_X, map_X, hξ, map_zero,
      zero_add])
    (fun i => by
      have : constantCoeff (((MvPowerSeries.map (IsLocalRing.residue S.Oint)).comp
          S.expansionO) (X i)) = 0 := by
        rw [RingHom.comp_apply, expansionO_X, map_add, map_C, map_X, hξ, map_zero, zero_add,
          constantCoeff_X]
      rw [this]
      exact IsNilpotent.zero)
  have := congrArg (coeff f) (RingHom.congr_fun h g)
  simpa [coeff_map] using this

theorem residue_algebraMap_eq (r : PowerSeries S.k) :
    IsLocalRing.residue S.Oint (algebraMap (PowerSeries S.k) S.Oint r) =
      IsLocalRing.residue S.Oint (algebraMap (PowerSeries S.k) S.Oint
        (PowerSeries.C (PowerSeries.constantCoeff r))) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  apply S.lamIdeal_le_maximalIdeal
  obtain ⟨q, hq⟩ : PowerSeries.X ∣ r - PowerSeries.C (PowerSeries.constantCoeff r) := by
    rw [PowerSeries.X_dvd_iff]
    simp
  rw [hq, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

theorem expansion_isParameters_recentred {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc) :
    IsParameters (S.recentred Xc) := by
  classical
  refine ⟨fun i => ?_, ?_⟩
  · rw [mem_seriesMaximalIdeal, recentred, ev, map_sub, constantCoeff_C, sub_self]
  · let M : Matrix (Fin n) (Fin n) S.Oint := Matrix.of fun i t =>
      coeff (Finsupp.single t 1) (S.expansionO (Xc i))
    let L : Matrix (Fin n) (Fin n) S.k := Matrix.of fun i t => linearPart (S.red (Xc i)) t
    have hL : L.det ≠ 0 := by
      have : IsUnit L := Matrix.linearIndependent_rows_iff_isUnit.1 (by exact hX.linearIndependent)
      exact ((Matrix.isUnit_iff_isUnit_det L).1 this).ne_zero
    let ι : S.k →+* IsLocalRing.ResidueField S.Oint := (IsLocalRing.residue S.Oint).comp
      ((algebraMap (PowerSeries S.k) S.Oint).comp PowerSeries.C)
    have hM : (IsLocalRing.residue S.Oint).mapMatrix M = ι.mapMatrix L := by
      ext i t
      show IsLocalRing.residue S.Oint (M i t) = ι (L i t)
      simp only [M, L, Matrix.of_apply, linearPart, red, ι, RingHom.comp_apply]
      rw [residue_expansionO_coeff, residue_algebraMap_eq, coeff_map]
    have hdet : M.det ≠ 0 := by
      intro h
      have := congrArg (IsLocalRing.residue S.Oint) h
      rw [RingHom.map_det, hM, ← RingHom.map_det, map_zero] at this
      exact hL (ι.injective (by rw [this, map_zero]))
    have hrows : (fun i => linearPart (S.recentred Xc i)) = fun i => (S.valO.mapMatrix M) i := by
      funext i t
      show linearPart (S.recentred Xc i) t = S.valO (M i t)
      simp only [linearPart, recentred, map_sub, coeff_C, M, Matrix.of_apply, io_eq_expansion,
        expansion, RingHom.comp_apply, coeff_map]
      simp
    rw [hrows]
    apply Matrix.linearIndependent_rows_of_det_ne_zero
    rw [← RingHom.map_det]
    intro h
    exact hdet (Subtype.ext (by simpa using h))

section General

variable {τ σ : Type*} [Fintype τ] [Fintype σ]

theorem map_valO_injective' :
    Function.Injective (MvPowerSeries.map (σ := σ) S.valO) := by
  intro f g h
  refine MvPowerSeries.ext fun e => ?_
  apply Subtype.ext
  have := congrArg (coeff e) h
  simpa [coeff_map] using this

def liftIntFun (Φ : MvPowerSeries τ (PowerSeries S.k) →+* MvPowerSeries σ S.K')
    (hΦ : ∀ g e, IsIntegral (PowerSeries S.k) (coeff e (Φ g))) (g : MvPowerSeries τ (PowerSeries S.k)) :
    MvPowerSeries σ S.Oint :=
  fun e => ⟨coeff e (Φ g), hΦ g e⟩

theorem map_liftIntFun (Φ : MvPowerSeries τ (PowerSeries S.k) →+* MvPowerSeries σ S.K')
    (hΦ : ∀ g e, IsIntegral (PowerSeries S.k) (coeff e (Φ g))) (g : MvPowerSeries τ (PowerSeries S.k)) :
    MvPowerSeries.map S.valO (S.liftIntFun Φ hΦ g) = Φ g := by
  ext e
  rw [coeff_map]
  rfl

def liftInt (Φ : MvPowerSeries τ (PowerSeries S.k) →+* MvPowerSeries σ S.K')
    (hΦ : ∀ g e, IsIntegral (PowerSeries S.k) (coeff e (Φ g))) :
    MvPowerSeries τ (PowerSeries S.k) →+* MvPowerSeries σ S.Oint where
  toFun := S.liftIntFun Φ hΦ
  map_one' := S.map_valO_injective' (by rw [map_liftIntFun, map_one, map_one])
  map_mul' g h := S.map_valO_injective'
    (by rw [map_liftIntFun, map_mul, map_mul, map_liftIntFun, map_liftIntFun])
  map_zero' := S.map_valO_injective' (by rw [map_liftIntFun, map_zero, map_zero])
  map_add' g h := S.map_valO_injective'
    (by rw [map_liftIntFun, map_add, map_add, map_liftIntFun, map_liftIntFun])

theorem map_liftInt (Φ : MvPowerSeries τ (PowerSeries S.k) →+* MvPowerSeries σ S.K')
    (hΦ : ∀ g e, IsIntegral (PowerSeries S.k) (coeff e (Φ g))) (g : MvPowerSeries τ (PowerSeries S.k)) :
    MvPowerSeries.map S.valO (S.liftInt Φ hΦ g) = Φ g :=
  S.map_liftIntFun Φ hΦ g

theorem expansion_ringHom_eq_of_isIntegral_coeff (xi' : τ → S.K')
    (hxi : ∀ i, IsIntegral (PowerSeries S.k) (xi' i))
    (hxi' : ∀ i (y : S.K'), IsIntegral (PowerSeries S.k) y → xi' i * y ≠ 1)
    (Φ Ψ : MvPowerSeries τ (PowerSeries S.k) →+* MvPowerSeries σ S.K')
    (hC : ∀ a, Φ (C a) = Ψ (C a)) (hX : ∀ i, Φ (X i) = Ψ (X i))
    (hX0 : ∀ i, constantCoeff (Φ (X i)) = xi' i)
    (hΦ : ∀ g e, IsIntegral (PowerSeries S.k) (coeff e (Φ g)))
    (hΨ : ∀ g e, IsIntegral (PowerSeries S.k) (coeff e (Ψ g))) : Φ = Ψ := by
  have hmax : ∀ i, (⟨xi' i, hxi i⟩ : S.Oint) ∈ IsLocalRing.maximalIdeal S.Oint := by
    intro i
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    apply hxi' i v v.2
    have := congrArg (fun z : S.Oint => (z : S.K')) hv
    simpa using this
  have hlift : S.liftInt Φ hΦ = S.liftInt Ψ hΨ := by
    refine AdicSubst.ringHom_eq_of_isHausdorff S.lamIdeal _ _ (fun a => ?_) (fun i => ?_)
      (fun i => ?_)
    · exact S.map_valO_injective' (by rw [map_liftInt, map_liftInt, hC])
    · exact S.map_valO_injective' (by rw [map_liftInt, map_liftInt, hX])
    · have h0 : constantCoeff (S.liftInt Φ hΦ (X i)) = ⟨xi' i, hxi i⟩ := by
        apply Subtype.ext
        change _ = xi' i
        rw [← hX0 i, ← S.map_liftInt Φ hΦ (X i), constantCoeff_map]
        rfl
      rw [h0]
      exact S.exists_pow_mem_lamIdeal (hmax i)
  ext1 g
  rw [← S.map_liftInt Φ hΦ g, ← S.map_liftInt Ψ hΨ g, hlift]

end General

end Setting

end LimitLemma

end LargeCharacteristic

end
