import Desingularization.KummerCovers.MultiplicityBounds.ToricSpecialFiberReduced
import Desingularization.KummerCovers.MultiplicityBounds.ToricModelFlat
import Desingularization.KummerCovers.MultiplicityBounds.LaurentIntegrallyClosed
import Desingularization.KummerCovers.IntegralityOverToricAway

open AlgebraicGeometry TensorProduct

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

section

variable {O' : Type u} [CommRing O'] {n k : ℕ} (nr : Fin k → (Fin n → ℤ) →+ ℤ) {q₀ : Fin n → ℤ}
  (hq : ∀ i, nr i q₀ = 1) (ϖ : O') (i₀ : Fin k)

noncomputable abbrev tq : AddMonoidAlgebra O' (monomialCone nr) :=
  AddMonoidAlgebra.single (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O')

noncomputable abbrev tI : Ideal (AddMonoidAlgebra O' (monomialCone nr)) :=
  Ideal.span {tq nr hq - algebraMap O' (AddMonoidAlgebra O' (monomialCone nr)) ϖ}

abbrev tR : Type u := AddMonoidAlgebra O' (monomialCone nr) ⧸ tI nr hq ϖ

noncomputable abbrev hyp : Submodule ℤ (Fin n → ℤ) := LinearMap.ker (nr i₀).toIntLinearMap

theorem mem_hyperplane_iff {a : Fin n → ℤ} : a ∈ hyp nr i₀ ↔ nr i₀ a = 0 := by rw [hyp, LinearMap.mem_ker]; rfl

def prj (a : Fin n → ℤ) : hyp nr i₀ :=
  ⟨a - nr i₀ a • q₀, (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.mem_hyperplane_iff nr i₀).2 (by rw [map_sub, map_zsmul, hq i₀, smul_eq_mul, mul_one, sub_self])⟩

theorem hyperplaneProjection_add (a b : Fin n → ℤ) : prj nr hq i₀ (a + b) = prj nr hq i₀ a + prj nr hq i₀ b := by
  apply Subtype.ext
  simp only [prj, map_add, add_smul, Submodule.coe_add]
  abel

abbrev tL : Type u := AddMonoidAlgebra (Localization.Away ϖ) (hyp nr i₀)

noncomputable def chartMapMonoidHom : Multiplicative (monomialCone nr) →* tL nr ϖ i₀ where
  toFun a := AddMonoidAlgebra.single (prj nr hq i₀ (Multiplicative.toAdd a).1)
    (algebraMap O' (Localization.Away ϖ) ϖ ^ (nr i₀ (Multiplicative.toAdd a).1).toNat)
  map_one' := by
    rw [AddMonoidAlgebra.one_def]
    congr 1
    · apply Subtype.ext; simp [prj]
    · simp
  map_mul' a b := by
    have ha : 0 ≤ nr i₀ (Multiplicative.toAdd a).1 := (Multiplicative.toAdd a).2 i₀
    have hb : 0 ≤ nr i₀ (Multiplicative.toAdd b).1 := (Multiplicative.toAdd b).2 i₀
    rw [AddMonoidAlgebra.single_mul_single, ← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.hyperplaneProjection_add, ← pow_add]
    congr 2
    simp only [toAdd_mul, AddSubmonoid.coe_add, map_add]
    exact Int.toNat_add ha hb

noncomputable def chartMapAlgebra : AddMonoidAlgebra O' (monomialCone nr) →ₐ[O'] tL nr ϖ i₀ :=
  AddMonoidAlgebra.lift O' (tL nr ϖ i₀) (monomialCone nr) (chartMapMonoidHom nr hq ϖ i₀)

theorem chartMapAlgebra_single (a : monomialCone nr) (c : O') :
    chartMapAlgebra nr hq ϖ i₀ (AddMonoidAlgebra.single a c) =
      AddMonoidAlgebra.single (prj nr hq i₀ a.1) (algebraMap O' (Localization.Away ϖ) (c * ϖ ^ (nr i₀ a.1).toNat)) := by
  rw [chartMapAlgebra, AddMonoidAlgebra.lift_single]
  simp only [chartMapMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [AddMonoidAlgebra.smul_single, map_mul, map_pow, Algebra.smul_def]

theorem chartMapAlgebra_eq_zero_of_mem_toricIdeal : ∀ x ∈ tI nr hq ϖ, chartMapAlgebra nr hq ϖ i₀ x = 0 := by
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [map_mul, map_sub, AlgHom.commutes, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapAlgebra_single, hq i₀]
  have : prj nr hq i₀ q₀ = 0 := Subtype.ext (by simp [prj, hq i₀])
  rw [this, Int.toNat_one, pow_one, one_mul, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, sub_self,
    mul_zero]

noncomputable def chartMapQuotient : tR nr hq ϖ →ₐ[O'] tL nr ϖ i₀ :=
  Ideal.Quotient.liftₐ (tI nr hq ϖ) (chartMapAlgebra nr hq ϖ i₀) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapAlgebra_eq_zero_of_mem_toricIdeal nr hq ϖ i₀)

theorem chartMapQuotient_mk (x : AddMonoidAlgebra O' (monomialCone nr)) :
    chartMapQuotient nr hq ϖ i₀ (Ideal.Quotient.mk (tI nr hq ϖ) x) = chartMapAlgebra nr hq ϖ i₀ x := rfl

noncomputable abbrev toricUniformizer : tR nr hq ϖ := algebraMap O' (tR nr hq ϖ) ϖ

theorem isUnit_chartMapQuotient_boundaryMonomial : IsUnit (chartMapQuotient nr hq ϖ i₀ (toricUniformizer nr hq ϖ)) := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply O' (Localization.Away ϖ) (tL nr ϖ i₀)]
  exact (IsLocalization.Away.algebraMap_isUnit ϖ).map _

noncomputable def chartMapLocalization : Localization.Away (toricUniformizer nr hq ϖ) →+* tL nr ϖ i₀ :=
  IsLocalization.Away.lift (toricUniformizer nr hq ϖ) (g := (chartMapQuotient nr hq ϖ i₀).toRingHom) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isUnit_chartMapQuotient_boundaryMonomial nr hq ϖ i₀)

theorem chartMapLocalization_algebraMap (x : tR nr hq ϖ) :
    chartMapLocalization nr hq ϖ i₀ (algebraMap _ (Localization.Away (toricUniformizer nr hq ϖ)) x) = chartMapQuotient nr hq ϖ i₀ x :=
  IsLocalization.lift_eq _ x

noncomputable abbrev ConeMonomialClass (b : monomialCone nr) : tR nr hq ϖ :=
  Ideal.Quotient.mk (tI nr hq ϖ) (AddMonoidAlgebra.single b 1)

theorem coneMonomial_add (b c : monomialCone nr) : Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass nr hq ϖ (b + c) = Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass nr hq ϖ b * Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass nr hq ϖ c := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

theorem coneMonomial_base_eq_boundaryMonomial : Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass nr hq ϖ ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ = toricUniformizer nr hq ϖ := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass, toricUniformizer, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton_self _

theorem coneMonomial_add_smul (b : monomialCone nr) (l : ℕ) :
    Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass nr hq ϖ (b + l • ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩) = Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass nr hq ϖ b * toricUniformizer nr hq ϖ ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [succ_nsmul, ← add_assoc, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.coneMonomial_add, ih, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.coneMonomial_base_eq_boundaryMonomial, pow_succ, mul_assoc]

def Jf (h : Fin n → ℤ) : ℕ := ∑ i, (nr i h).natAbs

include hq in
theorem add_smul_mem_coneMonoid_of_le (h : Fin n → ℤ) (j : ℕ) (hj : Jf nr h ≤ j) : h + j • q₀ ∈ monomialCone nr := by
  intro i
  have h1 : (nr i h).natAbs ≤ Jf nr h :=
    Finset.single_le_sum (f := fun i => (nr i h).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [map_add, map_nsmul, hq i, nsmul_eq_mul, mul_one]
  omega

noncomputable def hyperplaneMonomial (h : hyp nr i₀) : Localization.Away (toricUniformizer nr hq ϖ) :=
  IsLocalization.mk' _ (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass nr hq ϖ ⟨h.1 + Jf nr h.1 • q₀, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.add_smul_mem_coneMonoid_of_le nr hq h.1 _ le_rfl⟩)
    (⟨toricUniformizer nr hq ϖ ^ Jf nr h.1, Jf nr h.1, rfl⟩ : Submonoid.powers (toricUniformizer nr hq ϖ))

theorem mk_coneMonomial_eq_hyperplaneMonomial (h : hyp nr i₀) (j : ℕ) (hj : h.1 + j • q₀ ∈ monomialCone nr) :
    IsLocalization.mk' (Localization.Away (toricUniformizer nr hq ϖ)) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass nr hq ϖ ⟨h.1 + j • q₀, hj⟩)
      (⟨toricUniformizer nr hq ϖ ^ j, j, rfl⟩ : Submonoid.powers (toricUniformizer nr hq ϖ)) = hyperplaneMonomial nr hq ϖ i₀ h := by
  rw [hyperplaneMonomial, IsLocalization.mk'_eq_iff_eq]
  congr 1
  simp only
  rw [mul_comm, ← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.coneMonomial_add_smul, mul_comm, ← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.coneMonomial_add_smul]
  congr 1
  apply Subtype.ext
  simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul]
  abel

theorem coneMonomial_zero : Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass nr hq ϖ 0 = 1 := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ConeMonomialClass, ← AddMonoidAlgebra.one_def, map_one]

noncomputable def hyperplaneMonomialHom : Multiplicative (hyp nr i₀) →* Localization.Away (toricUniformizer nr hq ϖ) where
  toFun h := hyperplaneMonomial nr hq ϖ i₀ (Multiplicative.toAdd h)
  map_one' := by
    have h0 : (Multiplicative.toAdd (1 : Multiplicative (hyp nr i₀))).1 + 0 • q₀ ∈ monomialCone nr := by
      simp only [toAdd_one, ZeroMemClass.coe_zero, zero_smul, add_zero]; exact (monomialCone nr).zero_mem
    rw [← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.mk_coneMonomial_eq_hyperplaneMonomial nr hq ϖ i₀ _ 0 h0]
    have : (⟨_, h0⟩ : monomialCone nr) = 0 := Subtype.ext (by simp only [zero_smul, add_zero]; rfl)
    rw [this, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.coneMonomial_zero]
    simp
  map_mul' a b := by
    set x := Multiplicative.toAdd a
    set y := Multiplicative.toAdd b
    have hxy : (Multiplicative.toAdd (a * b)).1 + (Jf nr x.1 + Jf nr y.1) • q₀ ∈ monomialCone nr := by
      have := (monomialCone nr).add_mem (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.add_smul_mem_coneMonoid_of_le nr hq x.1 _ le_rfl) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.add_smul_mem_coneMonoid_of_le nr hq y.1 _ le_rfl)
      convert this using 1
      simp only [toAdd_mul, Submodule.coe_add, add_smul, x, y]
      abel
    change hyperplaneMonomial nr hq ϖ i₀ (Multiplicative.toAdd (a * b)) = hyperplaneMonomial nr hq ϖ i₀ x * hyperplaneMonomial nr hq ϖ i₀ y
    rw [← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.mk_coneMonomial_eq_hyperplaneMonomial nr hq ϖ i₀ _ _ hxy, hyperplaneMonomial, hyperplaneMonomial, ← IsLocalization.mk'_mul, ← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.coneMonomial_add]
    congr 1
    · congr 1
      apply Subtype.ext
      simp only [toAdd_mul, Submodule.coe_add, add_smul, AddSubmonoid.coe_add, x, y]
      abel
    · apply Subtype.ext
      simp [pow_add]

noncomputable def kf : Localization.Away ϖ →+* Localization.Away (toricUniformizer nr hq ϖ) :=
  IsLocalization.Away.lift ϖ (g := (algebraMap (tR nr hq ϖ) (Localization.Away (toricUniformizer nr hq ϖ))).comp
    (algebraMap O' (tR nr hq ϖ))) (IsLocalization.Away.algebraMap_isUnit (toricUniformizer nr hq ϖ))

theorem coefficientMap_algebraMap (c : O') :
    kf nr hq ϖ (algebraMap O' _ c) = algebraMap (tR nr hq ϖ) _ (algebraMap O' (tR nr hq ϖ) c) :=
  IsLocalization.lift_eq _ c

noncomputable def chartInverse : tL nr ϖ i₀ →+* Localization.Away (toricUniformizer nr hq ϖ) :=
  AddMonoidAlgebra.liftNCRingHom (kf nr hq ϖ) (hyperplaneMonomialHom nr hq ϖ i₀) (fun _ _ => Commute.all _ _)

theorem chartInverse_single (h : hyp nr i₀) (c : Localization.Away ϖ) :
    chartInverse nr hq ϖ i₀ (AddMonoidAlgebra.single h c) = kf nr hq ϖ c * hyperplaneMonomial nr hq ϖ i₀ h := by
  rw [chartInverse, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

theorem hyperplaneMonomial_zero : hyperplaneMonomial nr hq ϖ i₀ 0 = 1 := (hyperplaneMonomialHom nr hq ϖ i₀).map_one

theorem hyperplaneProjection_zero : prj nr hq i₀ 0 = 0 := Subtype.ext (by simp [prj])

theorem chartMapQuotient_boundaryMonomial : chartMapQuotient nr hq ϖ i₀ (toricUniformizer nr hq ϖ) =
    AddMonoidAlgebra.single 0 (algebraMap O' (Localization.Away ϖ) ϖ) := by
  rw [AlgHom.commutes, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply]

theorem chartInverse_comp_chartMapLocalization : (chartInverse nr hq ϖ i₀).comp (chartMapLocalization nr hq ϖ i₀) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (toricUniformizer nr hq ϖ))
  apply Ideal.Quotient.ringHom_ext
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapLocalization_algebraMap, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapQuotient_mk, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapAlgebra_single, ZeroMemClass.coe_zero, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.hyperplaneProjection_zero, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartInverse_single, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.hyperplaneMonomial_zero, mul_one,
      Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.coefficientMap_algebraMap, map_zero, Int.toNat_zero, pow_zero, mul_one, ← Ideal.Quotient.mk_algebraMap]
    rfl
  · intro a
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapLocalization_algebraMap, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapQuotient_mk, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapAlgebra_single, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartInverse_single, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.coefficientMap_algebraMap]
    have hℓ : 0 ≤ nr i₀ a.1 := a.2 i₀
    have hb : (prj nr hq i₀ a.1).1 + (nr i₀ a.1).toNat • q₀ = a.1 := by
      simp only [prj]
      rw [← natCast_zsmul, Int.toNat_of_nonneg hℓ]
      abel
    have hmem : (prj nr hq i₀ a.1).1 + (nr i₀ a.1).toNat • q₀ ∈ monomialCone nr := by rw [hb]; exact a.2
    rw [← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.mk_coneMonomial_eq_hyperplaneMonomial nr hq ϖ i₀ _ _ hmem]
    have : (⟨_, hmem⟩ : monomialCone nr) = a := Subtype.ext hb
    rw [this, one_mul, map_pow]
    exact IsLocalization.mk'_spec' (M := Submonoid.powers (toricUniformizer nr hq ϖ)) (Localization.Away (toricUniformizer nr hq ϖ)) _ _

theorem chartMapLocalization_comp_coefficientMap : (chartMapLocalization nr hq ϖ i₀).comp (kf nr hq ϖ) = algebraMap (Localization.Away ϖ) (tL nr ϖ i₀) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ϖ)
  ext c
  simp only [RingHom.comp_apply]
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.coefficientMap_algebraMap, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapLocalization_algebraMap, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

theorem chartMapLocalization_comp_chartInverse : (chartMapLocalization nr hq ϖ i₀).comp (chartInverse nr hq ϖ i₀) = RingHom.id _ := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartInverse_single, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.hyperplaneMonomial_zero, mul_one, ← RingHom.comp_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapLocalization_comp_coefficientMap,
      AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.id_apply]
  · intro h
    rw [RingHom.comp_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartInverse_single, map_one, one_mul, RingHom.id_apply]
    have hu : IsUnit (chartMapLocalization nr hq ϖ i₀ (algebraMap _ (Localization.Away (toricUniformizer nr hq ϖ)) (toricUniformizer nr hq ϖ ^ Jf nr h.1))) := by
      rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapLocalization_algebraMap, map_pow]; exact (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isUnit_chartMapQuotient_boundaryMonomial nr hq ϖ i₀).pow _
    apply hu.mul_left_inj.1
    rw [← map_mul, hyperplaneMonomial, IsLocalization.mk'_spec, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapLocalization_algebraMap, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapLocalization_algebraMap, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapQuotient_mk, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapAlgebra_single, map_pow,
      Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapQuotient_boundaryMonomial, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
    simp only [one_mul, smul_zero, add_zero]
    have hh : nr i₀ h.1 = 0 := (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.mem_hyperplane_iff nr i₀).1 h.2
    have h1 : nr i₀ (h.1 + Jf nr h.1 • q₀) = Jf nr h.1 := by
      rw [map_add, hh, map_nsmul, hq i₀, zero_add, nsmul_eq_mul, mul_one]
    have h2 : prj nr hq i₀ (h.1 + Jf nr h.1 • q₀) = h := by
      apply Subtype.ext
      simp only [prj, h1, natCast_zsmul]
      abel
    rw [h1, h2, Int.toNat_natCast, map_pow]

noncomputable def genericEquiv : Localization.Away (toricUniformizer nr hq ϖ) ≃+* tL nr ϖ i₀ :=
  RingEquiv.ofRingHom (chartMapLocalization nr hq ϖ i₀) (chartInverse nr hq ϖ i₀) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartMapLocalization_comp_chartInverse nr hq ϖ i₀) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.chartInverse_comp_chartMapLocalization nr hq ϖ i₀)

end

theorem toricModel_normal {O' : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {n k : ℕ}
    (nr : Fin k → (Fin n → ℤ) →+ ℤ) {q₀ : Fin n → ℤ} (hq : ∀ i, nr i q₀ = 1) {ϖ : O'} (hϖ : Irreducible ϖ)
    (i₀ : Fin k) (s : ℕ) :
    IsDomain (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) ∧
      IsIntegrallyClosed (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) := by
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero

  have hleϖ : Submonoid.powers ϖ ≤ nonZeroDivisors O' := powers_le_nonZeroDivisors_of_noZeroDivisors hϖ0
  have : IsDomain (Localization.Away ϖ) := IsLocalization.isDomain_localization hleϖ
  have : IsIntegrallyClosed (Localization.Away ϖ) :=
    isIntegrallyClosed_of_isLocalization (Localization.Away ϖ) (Submonoid.powers ϖ) hleϖ

  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) (hyp nr i₀)
  let eL : tL nr ϖ i₀ ≃+* AddMonoidAlgebra (Localization.Away ϖ) (Fin r → ℤ) :=
    AddMonoidAlgebra.mapDomainRingEquiv (Localization.Away ϖ) b.equivFun.toAddEquiv
  have : IsIntegrallyClosed (AddMonoidAlgebra (Localization.Away ϖ) (Fin r → ℤ)) :=
    Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isIntegrallyClosed_laurentPolynomial_fin _ r
  have : IsDomain (tL nr ϖ i₀) := Function.Injective.isDomain eL.toRingHom eL.injective
  have : IsIntegrallyClosed (tL nr ϖ i₀) := IsIntegrallyClosed.of_equiv eL.symm

  let eG := genericEquiv nr hq ϖ i₀
  have : IsDomain (Localization.Away (toricUniformizer nr hq ϖ)) := Function.Injective.isDomain eG.toRingHom eG.injective
  have : IsIntegrallyClosed (Localization.Away (toricUniformizer nr hq ϖ)) := IsIntegrallyClosed.of_equiv eG.symm

  have hw : toricUniformizer nr hq ϖ ∈ nonZeroDivisors (tR nr hq ϖ) := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hx' : ϖ • x = 0 := by rw [Algebra.smul_def]; exact hx
      have hmem : x ∈ Submodule.torsion O' (tR nr hq ϖ) :=
        ⟨⟨ϖ, mem_nonZeroDivisors_of_ne_zero hϖ0⟩, hx'⟩
      rw [torsion_quot_eq_bot _ hϖ] at hmem
      exact (Submodule.mem_bot _).1 hmem
    · have hx' : ϖ • x = 0 := by rw [Algebra.smul_def, mul_comm]; exact hx
      have hmem : x ∈ Submodule.torsion O' (tR nr hq ϖ) :=
        ⟨⟨ϖ, mem_nonZeroDivisors_of_ne_zero hϖ0⟩, hx'⟩
      rw [torsion_quot_eq_bot _ hϖ] at hmem
      exact (Submodule.mem_bot _).1 hmem
  have hle : Submonoid.powers (toricUniformizer nr hq ϖ) ≤ nonZeroDivisors (tR nr hq ϖ) := Submonoid.powers_le.2 hw
  have hinj : Function.Injective (algebraMap (tR nr hq ϖ) (Localization.Away (toricUniformizer nr hq ϖ))) :=
    IsLocalization.injective _ hle
  have : IsDomain (tR nr hq ϖ) := Function.Injective.isDomain _ hinj
  have : FaithfulSMul (tR nr hq ϖ) (Localization.Away (toricUniformizer nr hq ϖ)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hred := isReduced_toricSpecialFiber nr hq hϖ
  have : IsIntegrallyClosedIn (tR nr hq ϖ) (Localization.Away (toricUniformizer nr hq ϖ)) :=
    ⟨hinj, fun {x} => ⟨fun hx => exists_of_isIntegral_away (toricUniformizer nr hq ϖ) hw hred x hx,
      fun ⟨y, hy⟩ => hy ▸ isIntegral_algebraMap⟩⟩
  have : IsIntegrallyClosed (tR nr hq ϖ) :=
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn (R := tR nr hq ϖ)
      (S := Localization.Away (toricUniformizer nr hq ϖ))
  exact ⟨inferInstance, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isIntegrallyClosed_mvPolynomial_fin (tR nr hq ϖ) s⟩

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
