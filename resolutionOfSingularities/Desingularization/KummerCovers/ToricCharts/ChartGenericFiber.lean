import Desingularization.KummerCovers.ToricCharts.ChartTensorRing

open TensorProduct

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts

variable {O : Type u} [CommRing O] {O' : Type u} [CommRing O'] [Algebra O O'] {A : Type u} [CommRing A] [Algebra O A]
  {ϖ : O} {ϖ' : O'} {m r s d : ℕ} {a' : Fin r → ℕ} {u : Aˣ} {x : Fin r → A} {y : Fin s → A}
  {v : Fin r → (KummerCover d u)ˣ} {Mi : Fin r → ℕ} {M : ℕ} {c : Fin r → ℤ}
  (H : BezoutChartData ϖ ϖ' m a' u x y v Mi M c)

abbrev Lz (_ : BezoutChartData ϖ ϖ' m a' u x y v Mi M c) : Type u := Localization.Away ((1 : A) ⊗ₜ[O] ϖ')

noncomputable def iA : A →+* Lz H :=
  (algebraMap (A ⊗[O] O') (Lz H)).comp Algebra.TensorProduct.includeLeftRingHom

noncomputable def iO : O' →+* Lz H :=
  (algebraMap (A ⊗[O] O') (Lz H)).comp Algebra.TensorProduct.includeRight.toRingHom

theorem leftLocMap_apply (a : A) : iA H a = algebraMap (A ⊗[O] O') (Lz H) (a ⊗ₜ 1) := rfl

theorem rightLocMap_apply (o : O') : iO H o = algebraMap (A ⊗[O] O') (Lz H) (1 ⊗ₜ o) := rfl

theorem algebraMap_tmul_one_eq_one_tmul_algebraMap (o : O) : (algebraMap O A o) ⊗ₜ[O] (1 : O') = (1 : A) ⊗ₜ[O] algebraMap O O' o := by
  rw [Algebra.algebraMap_eq_smul_one (A := A) o, Algebra.algebraMap_eq_smul_one (A := O') o, TensorProduct.smul_tmul]

theorem leftLocMap_algebraMap (o : O) : iA H (algebraMap O A o) = iO H (algebraMap O O' o) := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.leftLocMap_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.rightLocMap_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.algebraMap_tmul_one_eq_one_tmul_algebraMap]

noncomputable def ϖL : (Lz H)ˣ := (IsLocalization.Away.algebraMap_isUnit ((1 : A) ⊗ₜ[O] ϖ')).unit

theorem coe_uniformizerUnit : (ϖL H : Lz H) = iO H ϖ' := rfl

theorem leftLocMap_uniformizer : iA H (algebraMap O A ϖ) = (ϖL H : Lz H) ^ m := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.leftLocMap_algebraMap, H.he, map_pow, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coe_uniformizerUnit]

theorem isUnit_leftLocMap_coord (i : Fin r) : IsUnit (iA H (x i)) := by
  have h1 : IsUnit (iA H (algebraMap O A ϖ)) := by rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.leftLocMap_uniformizer]; exact (ϖL H).isUnit.pow _
  rw [H.hx, map_mul, map_prod] at h1
  have h2 := isUnit_of_mul_isUnit_right h1
  have h3 : IsUnit (iA H (x i ^ (d * a' i))) :=
    isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun k => iA H (x k ^ (d * a' k))) (Finset.mem_univ i)) h2
  rw [map_pow] at h3
  exact (isUnit_pow_iff (Nat.mul_ne_zero H.hd.ne' (H.ha i).ne')).1 h3

noncomputable def xL (i : Fin r) : (Lz H)ˣ := (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.isUnit_leftLocMap_coord H i).unit

theorem coe_invertibleCoord (i : Fin r) : (xL H i : Lz H) = iA H (x i) := rfl

noncomputable def XL : (Lz H)ˣ := ∏ i, xL H i ^ a' i

noncomputable def τ : (Lz H)ˣ := ϖL H ^ M * (XL H)⁻¹

theorem uniformizerUnit_pow : ϖL H ^ m = Units.map (iA H).toMonoidHom u * XL H ^ d := by
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, XL, Units.coe_prod, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coe_invertibleCoord]
  rw [← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.leftLocMap_uniformizer, H.hx, map_mul, map_prod, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, ← pow_mul, mul_comm d]

theorem coe_root_pow_degree : (τ H : Lz H) ^ d = iA H (u : A) := by
  have h : τ H ^ d = Units.map (iA H).toMonoidHom u := by
    rw [τ, mul_pow, ← pow_mul, mul_comm M d, H.hdM, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.uniformizerUnit_pow, inv_pow, mul_inv_cancel_right]
  rw [← Units.val_pow_eq_pow_val, h]; rfl

noncomputable def bA : As H →+* Lz H :=
  AdjoinRoot.lift (iA H) (τ H : Lz H) (by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coe_root_pow_degree, sub_self])

theorem adjoinLift_of (a : A) : bA H (AdjoinRoot.of _ a) = iA H a := AdjoinRoot.lift_of _

theorem adjoinLift_root : bA H (AdjoinRoot.root _) = (τ H : Lz H) := AdjoinRoot.lift_root _

noncomputable def wL (i : Fin r) : (Lz H)ˣ := Units.map (bA H).toMonoidHom (v i) * xL H i

theorem coe_unitCoord (i : Fin r) : (wL H i : Lz H) = bA H (vA H i) * iA H (x i) := rfl

theorem prod_unitCoord_pow_eq_uniformizer_pow : ∏ i, wL H i ^ a' i = ϖL H ^ M := by
  have h1 : ∏ i, (Units.map (bA H).toMonoidHom (v i)) ^ a' i = τ H := by
    apply Units.ext
    simp only [Units.coe_prod, Units.val_pow_eq_pow_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe]
    rw [← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.adjoinLift_root, ← H.hv, map_prod]
    simp only [map_pow]
  simp only [wL, mul_pow, Finset.prod_mul_distrib, h1, τ, XL, inv_mul_cancel_right]

noncomputable def gU : Multiplicative (Qc H) →* (Lz H)ˣ where
  toFun q := ϖL H ^ J Mi a' c ((Multiplicative.toAdd q : Qc H) : Fin (latticeRank Mi a' c) → ℤ) *
    ∏ i, wL H i ^ K Mi a' c i ((Multiplicative.toAdd q : Qc H) : Fin (latticeRank Mi a' c) → ℤ)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, AddSubmonoid.coe_add, map_add, zpow_add, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _

theorem unitCharacter_apply (q : Qc H) : gU H (Multiplicative.ofAdd q) =
    ϖL H ^ J Mi a' c (q : Fin (latticeRank Mi a' c) → ℤ) * ∏ i, wL H i ^ K Mi a' c i (q : Fin (latticeRank Mi a' c) → ℤ) := rfl

theorem unitCharacter_oneGen : gU H (Multiplicative.ofAdd (q₀Q H)) = ϖL H := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.unitCharacter_apply]
  simp [q₀Q, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.level_oneGen Mi a' c H.hc, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.divQuot_oneGen Mi a' c H.hc]

theorem unitCharacter_basisGen (i : Fin r) : gU H (Multiplicative.ofAdd (εQ H i)) = wL H i := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.unitCharacter_apply]
  simp only [εQ, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.level_basisGen Mi a' c H.hM, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.divQuot_basisGen Mi a' c H.hM H.hMi]
  have e : ∀ k, wL H k ^ ((if k = i then 1 else 0) - c i * (a' k : ℤ)) =
      wL H k ^ (if k = i then (1 : ℤ) else 0) * ((wL H k ^ a' k) ^ c i)⁻¹ := by
    intro k
    rw [zpow_sub, ← zpow_natCast, ← zpow_mul, mul_comm (c i)]
  have e2 : ∏ k, wL H k ^ (if k = i then (1 : ℤ) else 0) = wL H i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have e3 : ∏ k, (wL H k ^ a' k) ^ c i = (ϖL H ^ M) ^ c i := by
    rw [Finset.prod_zpow, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.prod_unitCoord_pow_eq_uniformizer_pow]
  rw [Finset.prod_congr rfl (fun k _ => e k), Finset.prod_mul_distrib, Finset.prod_inv_distrib, e2, e3,
    ← zpow_natCast, ← zpow_mul, mul_comm (M : ℤ) (c i), mul_left_comm, mul_inv_cancel, mul_one]

noncomputable def bB : Bs H →+* Lz H :=
  Ideal.Quotient.lift _ (AddMonoidAlgebra.liftNCRingHom (iO H) ((Units.coeHom _).comp (gU H))
    (fun _ _ => Commute.all _ _)) (fun p hp => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hp
      rw [map_mul, map_sub]
      change _ * (_ - AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single 0 ϖ')) = 0
      rw [AddMonoidAlgebra.liftNCRingHom_single, AddMonoidAlgebra.liftNCRingHom_single]
      simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, map_one, one_mul, ofAdd_zero,
        map_one, Units.val_one, mul_one]
      change _ * ((gU H (Multiplicative.ofAdd (q₀Q H)) : Lz H) - _) = 0
      rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.unitCharacter_oneGen, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coe_uniformizerUnit, sub_self, mul_zero])

noncomputable def bT : Ts H →+* Lz H := MvPolynomial.eval₂Hom (bB H) (fun j => iA H (y j))

theorem toricLift_character (q : Qc H) : bT H (chi H (Multiplicative.ofAdd q)) = (gU H (Multiplicative.ofAdd q) : Lz H) := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.character_apply, bT, cT, MvPolynomial.eval₂Hom_C, bB, Ideal.Quotient.lift_mk,
    AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  rfl

theorem toricLift_algebraMap (o : O') : bT H (algebraMap O' (Ts H) o) = iO H o := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.algebraMap_toricAlgebra, bT, cT, MvPolynomial.eval₂Hom_C, bB, Ideal.Quotient.lift_mk,
    AddMonoidAlgebra.liftNCRingHom_single]
  simp

theorem toricLift_smoothCoord (j : Fin s) : bT H (zT H j) = iA H (y j) := MvPolynomial.eval₂Hom_X' _ _ _

theorem toricLift_modelQuotMap (p : Ps H) : bT H (θ H p) = bA H (φ H p) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.modelQuotMap_mk, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.chartQuotMap_mk]
  change ((bT H).comp (modelPolyMap H)) p = ((bA H).comp (chartMap (algebraMap O A) u x y v)) p
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro o
    simp only [RingHom.comp_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.modelPolyMap_C, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricLift_algebraMap, chartMap, MvPolynomial.eval₂Hom_C, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.adjoinLift_of,
      Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.leftLocMap_algebraMap]
  · rintro (i | j)
    · simp only [RingHom.comp_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.modelPolyMap_X_inl, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricLift_character, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.unitCharacter_basisGen, chartMap, MvPolynomial.eval₂Hom_X', Sum.elim_inl,
        map_mul, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.adjoinLift_of, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coe_unitCoord]
      rfl
    · simp only [RingHom.comp_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.modelPolyMap_X_inr, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricLift_smoothCoord, chartMap, MvPolynomial.eval₂Hom_X', Sum.elim_inr, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.adjoinLift_of]

noncomputable def β : Cs H →+* Lz H := tensorLift (bT H) (bA H) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricLift_modelQuotMap H)

theorem locLift_toricInclusion (t : Ts H) : β H (ιT H t) = bT H t := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_apply, β, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.tensorLift_tmul, map_one, mul_one]

theorem locLift_adjoinInclusion (b : As H) : β H (ιA H b) = bA H b := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.adjoinInclusion_apply, β, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.tensorLift_tmul, map_one, one_mul]

theorem locLift_baseMap (z : A ⊗[O] O') : β H (α H z) = algebraMap (A ⊗[O] O') (Lz H) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a o =>
    rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.baseMap_tmul, map_mul, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.locLift_adjoinInclusion, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.locLift_toricInclusion, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.adjoinLift_of, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricLift_algebraMap, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.leftLocMap_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.rightLocMap_apply, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add z w hz hw => rw [RingHom.map_add, RingHom.map_add, hz, hw, RingHom.map_add]

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts
