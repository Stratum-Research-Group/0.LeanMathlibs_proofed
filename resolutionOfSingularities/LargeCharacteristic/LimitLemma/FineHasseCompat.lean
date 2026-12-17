import LargeCharacteristic.FormalInverseFunction
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.LimitLemma.FineHasseWeight
import LargeCharacteristic.LimitLemma.FineHasseTransport
import LargeCharacteristic.LimitLemma.FineHasseTaylor

noncomputable section

namespace LargeCharacteristic

namespace FineHasseCompat

open MvPowerSeries
open scoped ENNReal

section Generic

variable {σ τ F : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [Field F]

theorem map_pow_le {A A' : Type*} [CommRing A] [CommRing A'] (f : A →+* A') (I : Ideal A)
    (J : Ideal A') (h : I.map f ≤ J) (N : ℕ) : (I ^ N).map f ≤ J ^ N := by
  rw [Ideal.map_pow]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

theorem constantCoeff_map_eq_zero (ψ : MvPowerSeries σ F →+* MvPowerSeries τ F)
    (hψ : ∀ c, constantCoeff (ψ (C c)) = c) {x : MvPowerSeries σ F} (hx : constantCoeff x = 0) :
    constantCoeff (ψ x) = 0 := by
  by_contra ha
  set a := constantCoeff (ψ x)
  have hu : IsUnit (1 - x * C a⁻¹) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp [hx]
  have hu' := hu.map ψ
  rw [MvPowerSeries.isUnit_iff_constantCoeff] at hu'
  rw [map_sub, map_one, map_mul, map_sub, map_one, map_mul, hψ, mul_inv_cancel₀ ha, sub_self]
    at hu'
  exact not_isUnit_zero hu'

theorem map_maximalIdeal_le (ψ : MvPowerSeries σ F →+* MvPowerSeries τ F)
    (hψ : ∀ c, constantCoeff (ψ (C c)) = c) :
    (seriesMaximalIdeal σ F).map ψ ≤ seriesMaximalIdeal τ F := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  exact mem_seriesMaximalIdeal.2 (constantCoeff_map_eq_zero ψ hψ (mem_seriesMaximalIdeal.1 hx))

theorem ringHom_ext (ψ₁ ψ₂ : MvPowerSeries σ F →+* MvPowerSeries τ F)
    (h₁ : ∀ c, constantCoeff (ψ₁ (C c)) = c) (h₂ : ∀ c, constantCoeff (ψ₂ (C c)) = c)
    (hC : ∀ c, ψ₁ (C c) = ψ₂ (C c)) (hX : ∀ s, ψ₁ (X s) = ψ₂ (X s)) : ψ₁ = ψ₂ := by
  classical
  have hpoly : ∀ q : MvPolynomial σ F, ψ₁ (q : MvPowerSeries σ F) = ψ₂ q := by
    have : ψ₁.comp (MvPolynomial.coeToMvPowerSeries.ringHom) =
        ψ₂.comp (MvPolynomial.coeToMvPowerSeries.ringHom) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [hC]
      · intro l
        simp [hX]
    exact fun q => congrArg (fun φ : MvPolynomial σ F →+* MvPowerSeries τ F => φ q) this
  ext1 x
  rw [← sub_eq_zero]
  apply FormalInverseFunction.eq_zero_of_forall_mem_pow
  intro N
  set q := MvPowerSeries.truncTotal N x
  have hr : x - (q : MvPowerSeries σ F) ∈ seriesMaximalIdeal σ F ^ N := by
    rw [← le_seriesOrder_iff_mem_pow]
    apply MvPowerSeries.le_order
    intro d hd
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ (by exact_mod_cast hd),
      sub_self]
  have e : ψ₁ x - ψ₂ x = ψ₁ (x - q) - ψ₂ (x - q) := by
    rw [map_sub, map_sub, hpoly q]
    ring
  rw [e]
  exact Ideal.sub_mem _
    (map_pow_le ψ₁ _ _ (map_maximalIdeal_le ψ₁ h₁) N (Ideal.mem_map_of_mem _ hr))
    (map_pow_le ψ₂ _ _ (map_maximalIdeal_le ψ₂ h₂) N (Ideal.mem_map_of_mem _ hr))

def kappaIdeal (σ F : Type*) [Field F] : Ideal (PowerSeries (MvPowerSeries σ F)) :=
  RingHom.ker ((constantCoeff : MvPowerSeries σ F →+* F).comp PowerSeries.constantCoeff)

theorem eq_zero_of_forall_mem_kappaIdeal_pow {x : PowerSeries (MvPowerSeries σ F)}
    (hx : ∀ M : ℕ, x ∈ kappaIdeal σ F ^ M) : x = 0 := by
  have hle : (kappaIdeal σ F).map (optionEquivLeft σ F).symm.toRingEquiv.toRingHom ≤
      seriesMaximalIdeal (Option σ) F := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap, mem_seriesMaximalIdeal]
    have := coeff_coeff_optionEquivLeft ((optionEquivLeft σ F).symm y) 0 0
    rw [AlgEquiv.apply_symm_apply] at this
    have h0 : (0 : σ →₀ ℕ).optionElim 0 = 0 := by ext o; cases o <;> simp
    rw [h0, coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply] at this
    show constantCoeff ((optionEquivLeft σ F).symm y) = 0
    rw [← this]
    exact hy
  have h0 : (optionEquivLeft σ F).symm x = 0 := by
    apply FormalInverseFunction.eq_zero_of_forall_mem_pow
    intro N
    exact map_pow_le _ _ _ hle N (Ideal.mem_map_of_mem _ (hx N))
  simpa using h0

def inclHom (σ F : Type*) [Field F] : MvPowerSeries σ F →+* MvPowerSeries (Option σ) F :=
  (optionEquivLeft σ F).symm.toRingEquiv.toRingHom.comp PowerSeries.C

theorem inclHom_apply (g : MvPowerSeries σ F) :
    inclHom σ F g = FineHasseEstimate.incl g := rfl

theorem inclHom_C (c : F) : inclHom σ F (C c) = C c := by
  rw [inclHom_apply, FineHasseEstimate.incl, AlgEquiv.symm_apply_eq, optionEquivLeft_C]

theorem inclHom_X (s : σ) : inclHom σ F (X s) = X (some s) := by
  rw [inclHom_apply, FineHasseEstimate.incl, AlgEquiv.symm_apply_eq, optionEquivLeft_X_some]

theorem symm_X : (optionEquivLeft σ F).symm PowerSeries.X = X none := by
  rw [AlgEquiv.symm_apply_eq, optionEquivLeft_X_none]

theorem coefMap_C (θ : F →+* PowerSeries F) (c : F) :
    FineHasseSeries.coefMap σ θ (C c) = PowerSeries.map (C : F →+* MvPowerSeries σ F) (θ c) := by
  ext s e
  rw [FineHasseSeries.coeff_coeff_coefMap, PowerSeries.coeff_map, coeff_C, coeff_C]
  split_ifs <;> simp

theorem coefMap_X (θ : F →+* PowerSeries F) (s : σ) :
    FineHasseSeries.coefMap σ θ (X s) = PowerSeries.C (X s) := by
  classical
  ext m e
  rw [FineHasseSeries.coeff_coeff_coefMap, coeff_X, PowerSeries.coeff_C]
  split_ifs with h1 h2 h2
  · subst h2; simp [coeff_X, h1]
  · simp [map_one, PowerSeries.coeff_one, h2]
  · subst h2; simp [coeff_X, h1]
  · simp

end Generic

section Transl

variable {σ F : Type*} [Fintype σ] [DecidableEq σ] [Field F]

theorem coeff_symm (H : PowerSeries (MvPowerSeries σ F)) (e : Option σ →₀ ℕ) :
    coeff e ((optionEquivLeft σ F).symm H) =
      coeff (Finsupp.some e) (PowerSeries.coeff (e none) H) := by
  have h := coeff_coeff_optionEquivLeft ((optionEquivLeft σ F).symm H) (e none) (Finsupp.some e)
  rw [AlgEquiv.apply_symm_apply] at h
  have he : Finsupp.optionElim (e none) (Finsupp.some e) = e := by
    ext o
    cases o <;> simp
  rw [h, he]

theorem constantCoeff_symm (H : PowerSeries (MvPowerSeries σ F)) :
    constantCoeff ((optionEquivLeft σ F).symm H) = constantCoeff (PowerSeries.constantCoeff H) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_symm, ← coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

theorem subst_symm_map_C (a : Option σ → MvPowerSeries (Option σ) F) (ha : HasSubst a)
    (ha0 : a none = X none) (h : PowerSeries F) :
    subst a ((optionEquivLeft σ F).symm (PowerSeries.map (C : F →+* MvPowerSeries σ F) h)) =
      (optionEquivLeft σ F).symm (PowerSeries.map (C : F →+* MvPowerSeries σ F) h) := by
  let ψ₂ : MvPowerSeries Unit F →+* MvPowerSeries (Option σ) F :=
    (optionEquivLeft σ F).symm.toRingEquiv.toRingHom.comp
      (PowerSeries.map (C : F →+* MvPowerSeries σ F))
  let ψ₁ : MvPowerSeries Unit F →+* MvPowerSeries (Option σ) F :=
    (substAlgHom ha).toRingHom.comp ψ₂
  have hψ₂C : ∀ c, ψ₂ (C c) = C c := fun c => by
    show (optionEquivLeft σ F).symm (PowerSeries.map C (PowerSeries.C c)) = C c
    rw [PowerSeries.map_C, AlgEquiv.symm_apply_eq, optionEquivLeft_C]
  have hψ₂X : ψ₂ (X ()) = X none := by
    show (optionEquivLeft σ F).symm (PowerSeries.map C PowerSeries.X) = X none
    rw [PowerSeries.map_X, symm_X]
  have e := ringHom_ext ψ₁ ψ₂
    (fun c => by simp [ψ₁, hψ₂C, coe_substAlgHom])
    (fun c => by simp [hψ₂C])
    (fun c => by simp [ψ₁, hψ₂C, coe_substAlgHom])
    (fun s => by
      cases s
      simp only [ψ₁, RingHom.comp_apply, hψ₂X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        coe_substAlgHom, subst_X ha, ha0])
  have := congrArg (fun φ : MvPowerSeries Unit F →+* MvPowerSeries (Option σ) F => φ h) e
  simpa [ψ₁, ψ₂, coe_substAlgHom] using this

def bvec (Z : σ → MvPowerSeries σ F) (δ : σ → MvPowerSeries (Option σ) F) :
    Option σ → MvPowerSeries (Option σ) F :=
  fun o => o.elim (X none) (fun l => FineHasseEstimate.incl (Z l) + δ l)

theorem hasSubst_bvec (Z : σ → MvPowerSeries σ F) (hZ : ∀ l, constantCoeff (Z l) = 0)
    (δ : σ → MvPowerSeries (Option σ) F) (hδ : ∀ l, constantCoeff (δ l) = 0) :
    HasSubst (bvec Z δ) := by
  apply hasSubst_of_constantCoeff_zero
  intro o
  cases o with
  | none => simp [bvec]
  | some l =>
    simp only [bvec, Option.elim, map_add, hδ, add_zero]
    rw [FineHasseEstimate.incl, constantCoeff_symm, PowerSeries.constantCoeff_C, hZ]

def transl (φZ : MvPowerSeries σ F ≃ₐ[F] MvPowerSeries σ F) (θ : F →+* PowerSeries F)
    (Z : σ → MvPowerSeries σ F) (δ : σ → MvPowerSeries (Option σ) F) (hb : HasSubst (bvec Z δ)) :
    MvPowerSeries σ F →+* PowerSeries (MvPowerSeries σ F) :=
  (optionEquivLeft σ F).toRingEquiv.toRingHom.comp ((substAlgHom hb).toRingHom.comp
    ((FineHasseEstimate.coefMapPlus θ).comp φZ.toRingEquiv.toRingHom))

variable (φZ : MvPowerSeries σ F ≃ₐ[F] MvPowerSeries σ F) (θ : F →+* PowerSeries F)
  (Z : σ → MvPowerSeries σ F) (δ : σ → MvPowerSeries (Option σ) F) (hb : HasSubst (bvec Z δ))

theorem transl_apply (g : MvPowerSeries σ F) :
    transl φZ θ Z δ hb g = optionEquivLeft σ F (subst (bvec Z δ)
      ((optionEquivLeft σ F).symm (FineHasseSeries.coefMap σ θ (φZ g)))) := by
  simp [transl, FineHasseEstimate.coefMapPlus, coe_substAlgHom]

theorem algEquiv_C (c : F) : φZ (C c) = C c := by
  have := φZ.commutes c
  rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this

theorem transl_C (c : F) :
    transl φZ θ Z δ hb (C c) = PowerSeries.map (C : F →+* MvPowerSeries σ F) (θ c) := by
  rw [transl_apply, algEquiv_C, coefMap_C, subst_symm_map_C _ hb rfl, AlgEquiv.apply_symm_apply]

theorem transl_Z (hφZ : ∀ l, φZ (Z l) = X l) (l : σ) :
    transl φZ θ Z δ hb (Z l) = PowerSeries.C (Z l) + optionEquivLeft σ F (δ l) := by
  rw [transl_apply, hφZ, coefMap_X]
  have h1 : (optionEquivLeft σ F).symm (PowerSeries.C (X l)) = X (some l) := inclHom_X l
  rw [h1, subst_X hb]
  simp only [bvec, Option.elim, map_add, FineHasseEstimate.incl, AlgEquiv.apply_symm_apply]

theorem transl_constantCoeff (hθ : ∀ c, PowerSeries.constantCoeff (θ c) = c)
    (hφZ : ∀ l, φZ (Z l) = X l)
    (hδ0 : ∀ l, PowerSeries.constantCoeff (optionEquivLeft σ F (δ l)) = 0)
    (g : MvPowerSeries σ F) : PowerSeries.constantCoeff (transl φZ θ Z δ hb g) = g := by
  have hsymm : ∀ l, φZ.symm (X l) = Z l := fun l => by
    rw [AlgEquiv.symm_apply_eq, hφZ]
  let ψ₁ : MvPowerSeries σ F →+* MvPowerSeries σ F :=
    PowerSeries.constantCoeff.comp ((transl φZ θ Z δ hb).comp φZ.symm.toRingEquiv.toRingHom)
  let ψ₂ : MvPowerSeries σ F →+* MvPowerSeries σ F := φZ.symm.toRingEquiv.toRingHom
  have h1C : ∀ c, ψ₁ (C c) = C c := fun c => by
    simp only [ψ₁, RingHom.comp_apply]
    show PowerSeries.constantCoeff (transl φZ θ Z δ hb (φZ.symm (C c))) = C c
    rw [algEquiv_C, transl_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ]
  have h2C : ∀ c, ψ₂ (C c) = C c := fun c => algEquiv_C φZ.symm c
  have e := ringHom_ext ψ₁ ψ₂ (fun c => by rw [h1C]; simp) (fun c => by rw [h2C]; simp)
    (fun c => by rw [h1C, h2C])
    (fun l => by
      simp only [ψ₁, ψ₂, RingHom.comp_apply]
      show PowerSeries.constantCoeff (transl φZ θ Z δ hb (φZ.symm (X l))) = φZ.symm (X l)
      rw [hsymm, transl_Z φZ θ Z δ hb hφZ, map_add, PowerSeries.constantCoeff_C, hδ0, add_zero])
  have := congrArg (fun φ : MvPowerSeries σ F →+* MvPowerSeries σ F => φ (φZ g)) e
  simpa [ψ₁, ψ₂] using this

def avec (φY : MvPowerSeries σ F ≃ₐ[F] MvPowerSeries σ F)
    (T : MvPowerSeries σ F →+* PowerSeries (MvPowerSeries σ F)) (Y : σ → MvPowerSeries σ F) :
    Option σ → MvPowerSeries (Option σ) F :=
  fun o => o.elim (X none)
    (fun j => (optionEquivLeft σ F).symm (PowerSeries.map φY.toRingHom (T (Y j))))

theorem hasSubst_avec (φY : MvPowerSeries σ F ≃ₐ[F] MvPowerSeries σ F)
    (T : MvPowerSeries σ F →+* PowerSeries (MvPowerSeries σ F)) (Y : σ → MvPowerSeries σ F)
    (hφY : ∀ s, φY (Y s) = X s) (hT : ∀ g, PowerSeries.constantCoeff (T g) = g) :
    HasSubst (avec φY T Y) := by
  apply hasSubst_of_constantCoeff_zero
  intro o
  cases o with
  | none => simp [avec]
  | some j =>
    simp only [avec, Option.elim]
    rw [constantCoeff_symm, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hT]
    show constantCoeff (φY (Y j)) = 0
    rw [hφY, constantCoeff_X]

theorem transl_conj (hθ : ∀ c, PowerSeries.constantCoeff (θ c) = c)
    (φY : MvPowerSeries σ F ≃ₐ[F] MvPowerSeries σ F) (Y : σ → MvPowerSeries σ F)
    (hφY : ∀ s, φY (Y s) = X s) (ha : HasSubst (avec φY (transl φZ θ Z δ hb) Y))
    (g : MvPowerSeries σ F) :
    (optionEquivLeft σ F).symm (PowerSeries.map φY.toRingHom (transl φZ θ Z δ hb (φY.symm g))) =
      subst (avec φY (transl φZ θ Z δ hb) Y) (FineHasseEstimate.coefMapPlus θ g) := by
  have hYs : ∀ s, φY.symm (X s) = Y s := fun s => by rw [AlgEquiv.symm_apply_eq, hφY]
  have hmapC : ∀ c, PowerSeries.map φY.toRingHom (PowerSeries.map (C : F →+* MvPowerSeries σ F) (θ c)) =
      PowerSeries.map (C : F →+* MvPowerSeries σ F) (θ c) := fun c => by
    ext s : 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact algEquiv_C φY _
  let ψ₁ : MvPowerSeries σ F →+* MvPowerSeries (Option σ) F :=
    (optionEquivLeft σ F).symm.toRingEquiv.toRingHom.comp ((PowerSeries.map φY.toRingHom).comp
      ((transl φZ θ Z δ hb).comp φY.symm.toRingEquiv.toRingHom))
  let ψ₂ : MvPowerSeries σ F →+* MvPowerSeries (Option σ) F :=
    (substAlgHom ha).toRingHom.comp (FineHasseEstimate.coefMapPlus θ)
  have h1C : ∀ c, ψ₁ (C c) = (optionEquivLeft σ F).symm (PowerSeries.map (C : F →+* MvPowerSeries σ F) (θ c)) :=
    fun c => by
      have : ψ₁ (C c) = (optionEquivLeft σ F).symm (PowerSeries.map φY.toRingHom
        (transl φZ θ Z δ hb (φY.symm (C c)))) := rfl
      rw [this, algEquiv_C, transl_C, hmapC]
  have h2C : ∀ c, ψ₂ (C c) = (optionEquivLeft σ F).symm (PowerSeries.map (C : F →+* MvPowerSeries σ F) (θ c)) :=
    fun c => by
      have : ψ₂ (C c) = subst (avec φY (transl φZ θ Z δ hb) Y)
          ((optionEquivLeft σ F).symm (FineHasseSeries.coefMap σ θ (C c))) := by
        simp [ψ₂, coe_substAlgHom, FineHasseEstimate.coefMapPlus]
      rw [this, coefMap_C]
      exact subst_symm_map_C _ ha rfl _
  have hc : ∀ c, constantCoeff ((optionEquivLeft σ F).symm
      (PowerSeries.map (C : F →+* MvPowerSeries σ F) (θ c))) = c := fun c => by
    rw [constantCoeff_symm, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_C, hθ]
  have e := ringHom_ext ψ₁ ψ₂ (fun c => by rw [h1C, hc]) (fun c => by rw [h2C, hc])
    (fun c => by rw [h1C, h2C])
    (fun s => by
      have e1 : ψ₁ (X s) = (optionEquivLeft σ F).symm (PowerSeries.map φY.toRingHom
        (transl φZ θ Z δ hb (φY.symm (X s)))) := rfl
      have e2 : ψ₂ (X s) = subst (avec φY (transl φZ θ Z δ hb) Y)
          ((optionEquivLeft σ F).symm (FineHasseSeries.coefMap σ θ (X s))) := by
        simp [ψ₂, coe_substAlgHom, FineHasseEstimate.coefMapPlus]
      rw [e1, e2, hYs, coefMap_X]
      have h1 : (optionEquivLeft σ F).symm (PowerSeries.C (X s)) = X (some s) := inclHom_X s
      rw [h1, subst_X ha]
      rfl)
  have := congrArg (fun φ : MvPowerSeries σ F →+* MvPowerSeries (Option σ) F => φ g) e
  simpa [ψ₁, ψ₂, coe_substAlgHom] using this

end Transl

end FineHasseCompat

end LargeCharacteristic

end
