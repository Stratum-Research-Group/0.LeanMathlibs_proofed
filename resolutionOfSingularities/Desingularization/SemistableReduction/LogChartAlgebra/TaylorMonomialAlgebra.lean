import Desingularization.SemistableReduction.LogChartAlgebra.MonomialAlgebra
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorMaps
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts

abbrev TaylorVars (r c d : ℕ) : Type := Fin r ⊕ Fin c ⊕ Fin d

section
variable {r c d : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Rg : Type*} [CommRing Rg]

noncomputable def oneAddMulXUnit (T : Rg) (i : Fin r) : (MvPowerSeries (TaylorVars r c d) Rg)ˣ :=
  (isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 + C T * X (Sum.inl i) : MvPowerSeries (TaylorVars r c d) Rg)).unit

lemma coe_oneAddMulXUnit (T : Rg) (i : Fin r) : (oneAddMulXUnit (c := c) (d := d) T i : MvPowerSeries (TaylorVars r c d) Rg) = 1 + C T * X (Sum.inl i) := rfl

noncomputable def zpowProdHom {G : Type*} [CommGroup G] (g : Fin r → G) : (Fin r → ℤ) →+ Additive G where
  toFun a := Additive.ofMul (∏ i, g i ^ a i)
  map_zero' := by simp
  map_add' := by intro a b; simp [zpow_add, Finset.prod_mul_distrib]

lemma zpowProdHom_apply {G : Type*} [CommGroup G] (g : Fin r → G) (a : Fin r → ℤ) :
    (zpowProdHom g a).toMul = ∏ i, g i ^ a i := rfl

noncomputable def taylorMonomialHom (T : Rg) (mq : Multiplicative ↥Q →* Rg) :
    Multiplicative ↥Q →* MvPowerSeries (TaylorVars r c d) Rg where
  toFun q := (C (mq q) : MvPowerSeries (TaylorVars r c d) Rg) *
    Units.val (zpowProdHom (oneAddMulXUnit (c := c) (d := d) T) (q.toAdd : Fin r → ℤ)).toMul
  map_one' := by simp
  map_mul' := by
    intro a b
    simp only [toAdd_mul, AddSubmonoid.coe_add, map_add, toMul_add, Units.val_mul, map_mul]
    ring

noncomputable def translatedVariables (r : ℕ) (T : Rg) (z : Fin c ⊕ Fin d → Rg) : Fin c ⊕ Fin d → MvPowerSeries (TaylorVars r c d) Rg :=
  fun i => C (z i) + C T * X (Sum.inr i)

variable (k : Type*) [Field k] [Algebra k Rg]

noncomputable def taylorMonomialAlgebra (T : Rg) (mq : Multiplicative ↥Q →* Rg) (z : Fin c ⊕ Fin d → Rg) :
    AddMonoidAlgebra k (MonomialExponents Q c d) →ₐ[k] MvPowerSeries (TaylorVars r c d) Rg :=
  AddMonoidAlgebra.lift k _ (MonomialExponents Q c d) (monomialHom (taylorMonomialHom (c := c) (d := d) T mq) (translatedVariables r T z))

lemma taylorMonomialAlgebra_single (T : Rg) (mq : Multiplicative ↥Q →* Rg) (z : Fin c ⊕ Fin d → Rg) (t : MonomialExponents Q c d) :
    taylorMonomialAlgebra k T mq z (AddMonoidAlgebra.single t 1) = monomialHom (taylorMonomialHom (c := c) (d := d) T mq) (translatedVariables r T z) (Multiplicative.ofAdd t) := by
  rw [taylorMonomialAlgebra, AddMonoidAlgebra.lift_single, one_smul]

noncomputable def constantCoeffAlgHom : MvPowerSeries (TaylorVars r c d) Rg →ₐ[k] Rg :=
  { (constantCoeff : MvPowerSeries (TaylorVars r c d) Rg →+* Rg) with
    commutes' := fun a => by simp [MvPowerSeries.algebraMap_apply] }

lemma constantCoeff_zpowProdHom_oneAddMulXUnit (T : Rg) (a : Fin r → ℤ) :
    constantCoeff (((zpowProdHom (oneAddMulXUnit (c := c) (d := d) T) a).toMul : (MvPowerSeries (TaylorVars r c d) Rg)ˣ) : MvPowerSeries (TaylorVars r c d) Rg) = 1 := by
  have h1 : ∀ i, Units.map (constantCoeff : MvPowerSeries (TaylorVars r c d) Rg →+* Rg).toMonoidHom (oneAddMulXUnit (c := c) (d := d) T i) = 1 := by
    intro i; ext; simp [oneAddMulXUnit]
  have h2 : ∀ u : (MvPowerSeries (TaylorVars r c d) Rg)ˣ, constantCoeff (u : MvPowerSeries (TaylorVars r c d) Rg) =
      ((Units.map (constantCoeff : MvPowerSeries (TaylorVars r c d) Rg →+* Rg).toMonoidHom u : Rgˣ) : Rg) := fun u => rfl
  rw [h2, zpowProdHom_apply, map_prod]
  simp only [map_zpow, h1, one_zpow, Finset.prod_const_one, Units.val_one]

lemma constantCoeffAlgHom_comp_taylorMonomialAlgebra (T : Rg) (mq : Multiplicative ↥Q →* Rg) (z : Fin c ⊕ Fin d → Rg) :
    (constantCoeffAlgHom k).comp (taylorMonomialAlgebra k T mq z) = AddMonoidAlgebra.lift k Rg (MonomialExponents Q c d) (monomialHom mq z) := by
  apply (AddMonoidAlgebra.lift k Rg (MonomialExponents Q c d)).symm.injective
  refine MonoidHom.ext fun t => ?_
  rw [Equiv.symm_apply_apply, AddMonoidAlgebra.lift_symm_apply, AlgHom.comp_apply, taylorMonomialAlgebra_single]
  rw [show t = Multiplicative.ofAdd t.toAdd from rfl, monomialHom_apply, monomialHom_apply]
  show constantCoeff (taylorMonomialHom (c := c) (d := d) T mq _ * _) = _
  rw [map_mul, map_finsuppProd]
  simp [taylorMonomialHom, translatedVariables, constantCoeff_zpowProdHom_oneAddMulXUnit]

lemma map_zpowProdHom_oneAddMulXUnit {Rg' : Type*} [CommRing Rg'] (f : Rg →+* Rg') (T : Rg) (a : Fin r → ℤ) :
    MvPowerSeries.map f (Units.val (zpowProdHom (oneAddMulXUnit (c := c) (d := d) T) a).toMul) =
      Units.val (zpowProdHom (oneAddMulXUnit (c := c) (d := d) (f T)) a).toMul := by
  have h1 : ∀ i, Units.map (MvPowerSeries.map (σ := TaylorVars r c d) f).toMonoidHom (oneAddMulXUnit T i) = oneAddMulXUnit (f T) i := by
    intro i; apply Units.ext; simp [oneAddMulXUnit]
  have h2 : ∀ u : (MvPowerSeries (TaylorVars r c d) Rg)ˣ, MvPowerSeries.map f (u : MvPowerSeries (TaylorVars r c d) Rg) =
      ((Units.map (MvPowerSeries.map (σ := TaylorVars r c d) f).toMonoidHom u : (MvPowerSeries (TaylorVars r c d) Rg')ˣ) :
        MvPowerSeries (TaylorVars r c d) Rg') := fun u => rfl
  rw [h2, zpowProdHom_apply, zpowProdHom_apply, map_prod]
  simp only [map_zpow, h1]

lemma mapAlgHom_comp_taylorMonomialAlgebra {Rg' : Type*} [CommRing Rg'] [Algebra k Rg'] (f : Rg →ₐ[k] Rg') (T : Rg)
    (mq : Multiplicative ↥Q →* Rg) (z : Fin c ⊕ Fin d → Rg) (mq' : Multiplicative ↥Q →* Rg')
    (z' : Fin c ⊕ Fin d → Rg') (hm : ∀ q, f (mq q) = mq' q) (hz : ∀ i, f (z i) = z' i) :
    (MvPowerSeries.mapAlgHom f).comp (taylorMonomialAlgebra k T mq z) = taylorMonomialAlgebra k (f T) mq' z' := by
  apply (AddMonoidAlgebra.lift k _ (MonomialExponents Q c d)).symm.injective
  refine MonoidHom.ext fun t => ?_
  rw [AddMonoidAlgebra.lift_symm_apply, AddMonoidAlgebra.lift_symm_apply, AlgHom.comp_apply, taylorMonomialAlgebra_single,
    taylorMonomialAlgebra_single, show t = Multiplicative.ofAdd t.toAdd from rfl, monomialHom_apply, monomialHom_apply]
  show MvPowerSeries.map (f : Rg →+* Rg') (taylorMonomialHom (c := c) (d := d) T mq _ * _) = _
  rw [map_mul, map_finsuppProd]
  simp only [taylorMonomialHom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_C, map_zpowProdHom_oneAddMulXUnit, translatedVariables, map_pow, map_add, map_X]
  simp [hm, hz]

end

lemma zpowProdHom_single {r : ℕ} {G : Type*} [CommGroup G] (g : Fin r → G) (i : Fin r) :
    (zpowProdHom g (Pi.single i 1)).toMul = g i := by
  rw [zpowProdHom_apply, Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorMaps
