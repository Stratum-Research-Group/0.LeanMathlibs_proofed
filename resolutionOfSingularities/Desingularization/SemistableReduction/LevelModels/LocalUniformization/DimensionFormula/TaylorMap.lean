import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralCoeffSubalgebra
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMaps
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

abbrev TaylorVariables (r c d : ℕ) : Type := Fin r ⊕ Fin c ⊕ Fin d

section
variable {r c d : ℕ} {Rg : Type*} [CommRing Rg]

noncomputable def oneAddUnit (T : Rg) (i : Fin r) : (MvPowerSeries (TaylorVariables r c d) Rg)ˣ :=
  (isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 + C T * X (Sum.inl i) : MvPowerSeries (TaylorVariables r c d) Rg)).unit

lemma coe_oneAddUnit (T : Rg) (i : Fin r) : (oneAddUnit (c := c) (d := d) T i : MvPowerSeries (TaylorVariables r c d) Rg) = 1 + C T * X (Sum.inl i) := rfl

noncomputable def prodZPowHom {G : Type*} [CommGroup G] (g : Fin r → G) : (Fin r → ℤ) →+ Additive G where
  toFun a := Additive.ofMul (∏ i, g i ^ a i)
  map_zero' := by simp
  map_add' := by intro a b; simp [zpow_add, Finset.prod_mul_distrib]

lemma prodZPowHom_apply {G : Type*} [CommGroup G] (g : Fin r → G) (a : Fin r → ℤ) :
    (prodZPowHom g a).toMul = ∏ i, g i ^ a i := rfl

noncomputable def taylorUnitHom (T : Rg) (mq : Multiplicative (Fin r → ℤ) →* Rg) :
    Multiplicative (Fin r → ℤ) →* MvPowerSeries (TaylorVariables r c d) Rg where
  toFun q := (C (mq q) : MvPowerSeries (TaylorVariables r c d) Rg) *
    Units.val (prodZPowHom (oneAddUnit (c := c) (d := d) T) q.toAdd).toMul
  map_one' := by simp
  map_mul' := by
    intro a b
    simp only [toAdd_mul, map_add, toMul_add, Units.val_mul, map_mul]
    ring

noncomputable def shiftedVariables (r : ℕ) (T : Rg) (z : Fin c ⊕ Fin d → Rg) : Fin c ⊕ Fin d → MvPowerSeries (TaylorVariables r c d) Rg :=
  fun i => C (z i) + C T * X (Sum.inr i)

variable (k : Type*) [Field k] [Algebra k Rg] {Q : Set (k × (Fin r → ℤ))}

noncomputable def taylorMap (T : Rg) (mq : Multiplicative (Fin r → ℤ) →* Rg) (z : Fin c ⊕ Fin d → Rg) :
    AddMonoidAlgebra k (MonomialExponents Q c d) →ₐ[k] MvPowerSeries (TaylorVariables r c d) Rg :=
  AddMonoidAlgebra.lift k _ (MonomialExponents Q c d) (monomialHom (taylorUnitHom (c := c) (d := d) T mq) (shiftedVariables r T z))

lemma taylorMap_single (T : Rg) (mq : Multiplicative (Fin r → ℤ) →* Rg) (z : Fin c ⊕ Fin d → Rg) (t : MonomialExponents Q c d) :
    taylorMap k T mq z (AddMonoidAlgebra.single t 1) = monomialHom (taylorUnitHom (c := c) (d := d) T mq) (shiftedVariables r T z) (Multiplicative.ofAdd t) := by
  rw [taylorMap, AddMonoidAlgebra.lift_single, one_smul]

noncomputable def constantCoeffAlgHom : MvPowerSeries (TaylorVariables r c d) Rg →ₐ[k] Rg :=
  { (constantCoeff : MvPowerSeries (TaylorVariables r c d) Rg →+* Rg) with
    commutes' := fun a => by simp [MvPowerSeries.algebraMap_apply] }

lemma constantCoeff_prodZPowHom_oneAddUnit (T : Rg) (a : Fin r → ℤ) :
    constantCoeff (((prodZPowHom (oneAddUnit (c := c) (d := d) T) a).toMul : (MvPowerSeries (TaylorVariables r c d) Rg)ˣ) : MvPowerSeries (TaylorVariables r c d) Rg) = 1 := by
  have h1 : ∀ i, Units.map (constantCoeff : MvPowerSeries (TaylorVariables r c d) Rg →+* Rg).toMonoidHom (oneAddUnit (c := c) (d := d) T i) = 1 := by
    intro i; ext; simp [oneAddUnit]
  have h2 : ∀ u : (MvPowerSeries (TaylorVariables r c d) Rg)ˣ, constantCoeff (u : MvPowerSeries (TaylorVariables r c d) Rg) =
      ((Units.map (constantCoeff : MvPowerSeries (TaylorVariables r c d) Rg →+* Rg).toMonoidHom u : Rgˣ) : Rg) := fun u => rfl
  rw [h2, prodZPowHom_apply, map_prod]
  simp only [map_zpow, h1, one_zpow, Finset.prod_const_one, Units.val_one]

lemma constantCoeff_comp_taylorMap (T : Rg) (mq : Multiplicative (Fin r → ℤ) →* Rg) (z : Fin c ⊕ Fin d → Rg) :
    (constantCoeffAlgHom k).comp (taylorMap k T mq z) = AddMonoidAlgebra.lift k Rg (MonomialExponents Q c d) (monomialHom mq z) := by
  apply (AddMonoidAlgebra.lift k Rg (MonomialExponents Q c d)).symm.injective
  refine MonoidHom.ext fun t => ?_
  rw [Equiv.symm_apply_apply, AddMonoidAlgebra.lift_symm_apply, AlgHom.comp_apply, taylorMap_single]
  rw [show t = Multiplicative.ofAdd t.toAdd from rfl, monomialHom_apply, monomialHom_apply]
  show constantCoeff (taylorUnitHom (c := c) (d := d) T mq _ * _) = _
  rw [map_mul, map_finsuppProd]
  simp [taylorUnitHom, shiftedVariables, constantCoeff_prodZPowHom_oneAddUnit]

lemma map_prodZPowHom_oneAddUnit {Rg' : Type*} [CommRing Rg'] (f : Rg →+* Rg') (T : Rg) (a : Fin r → ℤ) :
    MvPowerSeries.map f (Units.val (prodZPowHom (oneAddUnit (c := c) (d := d) T) a).toMul) =
      Units.val (prodZPowHom (oneAddUnit (c := c) (d := d) (f T)) a).toMul := by
  have h1 : ∀ i, Units.map (MvPowerSeries.map (σ := TaylorVariables r c d) f).toMonoidHom (oneAddUnit T i) = oneAddUnit (f T) i := by
    intro i; apply Units.ext; simp [oneAddUnit]
  have h2 : ∀ u : (MvPowerSeries (TaylorVariables r c d) Rg)ˣ, MvPowerSeries.map f (u : MvPowerSeries (TaylorVariables r c d) Rg) =
      ((Units.map (MvPowerSeries.map (σ := TaylorVariables r c d) f).toMonoidHom u : (MvPowerSeries (TaylorVariables r c d) Rg')ˣ) :
        MvPowerSeries (TaylorVariables r c d) Rg') := fun u => rfl
  rw [h2, prodZPowHom_apply, prodZPowHom_apply, map_prod]
  simp only [map_zpow, h1]

end

lemma prodZPowHom_single {r : ℕ} {G : Type*} [CommGroup G] (g : Fin r → G) (i : Fin r) :
    (prodZPowHom g (Pi.single i 1)).toMul = g i := by
  rw [prodZPowHom_apply, Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMaps
