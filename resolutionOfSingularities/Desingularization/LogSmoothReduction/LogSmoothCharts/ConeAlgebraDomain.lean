import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.ToricNormalizationOfLogResolution

noncomputable section
open Desingularization.SemistableModelConstruction.ToricModels

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

universe u

section
variable {K : Type*} [Field K] {n : ℕ}

def _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearMonoidHom (n₀ : (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ) (c : K) (hc : c ≠ 0) :
    Multiplicative (Fin n → ℤ) →* AddMonoidAlgebra K (Fin n → ℤ) where
  toFun a := AddMonoidAlgebra.single (a.toAdd - n₀ a.toAdd • q₀) (c ^ n₀ a.toAdd)
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' a b := by
    rw [AddMonoidAlgebra.single_mul_single, toAdd_mul, map_add, zpow_add₀ hc, add_smul]
    congr 1
    abel

def _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearAlgHom (n₀ : (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ) (c : K) (hc : c ≠ 0) :
    AddMonoidAlgebra K (Fin n → ℤ) →ₐ[K] AddMonoidAlgebra K (Fin n → ℤ) :=
  AddMonoidAlgebra.lift K _ _ (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearMonoidHom n₀ q₀ c hc)

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearAlgHom_single (n₀ : (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ) (c : K) (hc : c ≠ 0) (a : Fin n → ℤ) (r : K) :
    Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearAlgHom n₀ q₀ c hc (AddMonoidAlgebra.single a r) = AddMonoidAlgebra.single (a - n₀ a • q₀) (r * c ^ n₀ a) := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearAlgHom, AddMonoidAlgebra.lift_single]
  change r • AddMonoidAlgebra.single _ _ = _
  rw [AddMonoidAlgebra.smul_single']
  rfl

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.single_natCast_smul_sub_single_zpow_mem_span (q₀ : Fin n → ℤ) (c : K) (N : ℕ) :
    AddMonoidAlgebra.single ((N : ℤ) • q₀) (1 : K) - AddMonoidAlgebra.single 0 (c ^ (N : ℤ)) ∈
      Ideal.span {AddMonoidAlgebra.single q₀ (1 : K) - AddMonoidAlgebra.single 0 c} := by
  rw [Ideal.mem_span_singleton]
  have h1 : AddMonoidAlgebra.single ((N : ℤ) • q₀) (1 : K) = (AddMonoidAlgebra.single q₀ (1 : K)) ^ N := by
    rw [AddMonoidAlgebra.single_pow, one_pow, natCast_zsmul]
  have h2 : AddMonoidAlgebra.single (0 : Fin n → ℤ) (c ^ (N : ℤ)) = (AddMonoidAlgebra.single 0 c) ^ N := by
    rw [AddMonoidAlgebra.single_pow, smul_zero, zpow_natCast]
  rw [h1, h2]
  exact sub_dvd_pow_sub_pow _ _ _

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.single_zsmul_sub_single_zpow_mem_span (q₀ : Fin n → ℤ) (c : K) (hc : c ≠ 0) (m : ℤ) :
    AddMonoidAlgebra.single (m • q₀) (1 : K) - AddMonoidAlgebra.single 0 (c ^ m) ∈
      Ideal.span {AddMonoidAlgebra.single q₀ (1 : K) - AddMonoidAlgebra.single 0 c} := by
  obtain ⟨N, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · exact Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.single_natCast_smul_sub_single_zpow_mem_span q₀ c N
  · have h : AddMonoidAlgebra.single ((-(N : ℤ)) • q₀) (1 : K) - AddMonoidAlgebra.single 0 (c ^ (-(N : ℤ))) =
        -AddMonoidAlgebra.single ((-(N : ℤ)) • q₀) (c ^ (-(N : ℤ))) *
          (AddMonoidAlgebra.single ((N : ℤ) • q₀) (1 : K) - AddMonoidAlgebra.single 0 (c ^ (N : ℤ))) := by
      rw [neg_mul, mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, neg_smul,
        neg_add_cancel, add_zero, mul_one, ← zpow_add₀ hc, neg_add_cancel, zpow_zero]
      abel
    rw [h]
    exact Ideal.mul_mem_left _ _ (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.single_natCast_smul_sub_single_zpow_mem_span q₀ c N)

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.sub_shearAlgHom_mem (n₀ : (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ) (c : K) (hc : c ≠ 0) (x : AddMonoidAlgebra K (Fin n → ℤ)) :
    x - Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearAlgHom n₀ q₀ c hc x ∈ Ideal.span {AddMonoidAlgebra.single q₀ (1 : K) - AddMonoidAlgebra.single 0 c} := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hx hy
  | single a r =>
    rw [Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearAlgHom_single]
    have : AddMonoidAlgebra.single a r - AddMonoidAlgebra.single (a - n₀ a • q₀) (r * c ^ n₀ a) =
        AddMonoidAlgebra.single (a - n₀ a • q₀) r *
          (AddMonoidAlgebra.single (n₀ a • q₀) (1 : K) - AddMonoidAlgebra.single 0 (c ^ n₀ a)) := by
      rw [mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, sub_add_cancel, add_zero,
        mul_one]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.single_zsmul_sub_single_zpow_mem_span q₀ c hc _)

end

section
variable {O' : Type u} [CommRing O'] [IsDomain O']
variable {n k' : ℕ} {nr : Fin k' → (Fin n → ℤ) →+ ℤ} {q₀ : Fin n → ℤ}

abbrev _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.qc (hq : ∀ i, nr i q₀ = 1) : monomialCone nr := ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩

abbrev _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomialSubUniformizer (hq : ∀ i, nr i q₀ = 1) (ϖ : O') : AddMonoidAlgebra O' (monomialCone nr) :=
  AddMonoidAlgebra.single (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.qc hq) 1 - algebraMap O' _ ϖ

abbrev _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.TB (hq : ∀ i, nr i q₀ = 1) (ϖ : O') := AddMonoidAlgebra O' (monomialCone nr) ⧸ Ideal.span {Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomialSubUniformizer hq ϖ}

variable (nr) in

def _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent : AddMonoidAlgebra O' (monomialCone nr) →+* AddMonoidAlgebra (FractionRing O') (Fin n → ℤ) :=
  (AddMonoidAlgebra.mapDomainRingHom _ (monomialCone nr).subtype).comp
    (AddMonoidAlgebra.mapRingHom _ (algebraMap O' (FractionRing O')))

omit [IsDomain O'] in
theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_single (a : monomialCone nr) (r : O') :
    Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent nr (AddMonoidAlgebra.single a r) = AddMonoidAlgebra.single (a : Fin n → ℤ) (algebraMap O' _ r) := by
  simp [Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent, AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single, AddMonoidAlgebra.mapDomain_single]

omit [IsDomain O'] in
theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_injective : Function.Injective (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent (O' := O') nr) := by
  refine (AddMonoidAlgebra.mapDomain_injective Subtype.val_injective).comp fun x y hxy => ?_
  have h := congrArg AddMonoidAlgebra.coeff hxy
  simp only [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.coeff_map] at h
  exact AddMonoidAlgebra.ext (Finsupp.mapRange_injective _ (map_zero _) (IsFractionRing.injective O' _) h)

omit [IsDomain O'] in
theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_monomial_sub_uniformizer (hq : ∀ i, nr i q₀ = 1) (ϖ : O') :
    Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent nr (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomialSubUniformizer hq ϖ) = AddMonoidAlgebra.single q₀ 1 - AddMonoidAlgebra.single 0 (algebraMap O' _ ϖ) := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomialSubUniformizer, map_sub, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_single, map_one, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    show (AddMonoidAlgebra.single (0 : monomialCone nr) (algebraMap O' O' ϖ)) = AddMonoidAlgebra.single 0 ϖ from rfl,
    Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_single]
  rfl

omit [IsDomain O'] in

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.noZeroDivisors_cone (F : Type*) [Field F] : NoZeroDivisors (AddMonoidAlgebra F (monomialCone nr)) :=
  Function.Injective.noZeroDivisors (AddMonoidAlgebra.mapDomainRingHom F (monomialCone nr).subtype)
    (AddMonoidAlgebra.mapDomain_injective Subtype.val_injective) (map_zero _) (map_mul _)

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_eq_smul_of_dvd {R : Type*} [CommRing R] {M : Type*} (ϖ : R) (x : AddMonoidAlgebra R M)
    (h : ∀ m, ϖ ∣ x.coeff m) : ∃ y : AddMonoidAlgebra R M, x = ϖ • y := by
  classical
  induction x using AddMonoidAlgebra.induction with
  | zero => exact ⟨0, by simp⟩
  | single_add m r x hm hr ih =>
    have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.1 hm
    have hx : ∀ m', ϖ ∣ x.coeff m' := fun m' => by
      by_cases hmm : m' = m
      · rw [hmm, hxm]; exact dvd_zero _
      · have := h m'
        simpa [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Ne.symm hmm] using this
    have hr' : ϖ ∣ r := by
      have := h m
      simpa [AddMonoidAlgebra.coeff_single, hxm] using this
    obtain ⟨y, rfl⟩ := ih hx
    obtain ⟨r', rfl⟩ := hr'
    exact ⟨AddMonoidAlgebra.single m r' + y, by rw [smul_add, AddMonoidAlgebra.smul_single']⟩

variable (hk : 0 < k') (hq : ∀ i, nr i q₀ = 1) {ϖ : O'} (hϖ0 : ϖ ≠ 0)
include hk hq hϖ0

set_option linter.unusedSectionVars false in
theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.algebraMap_fractionRing_ne_zero : algebraMap O' (FractionRing O') ϖ ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective O' _)).2 hϖ0

def _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.laurentMap : AddMonoidAlgebra O' (monomialCone nr) →+* AddMonoidAlgebra (FractionRing O') (Fin n → ℤ) :=
  (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearAlgHom (nr ⟨0, hk⟩) q₀ _ (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.algebraMap_fractionRing_ne_zero hk hq hϖ0)).toRingHom.comp (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent nr)

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.laurentMap_monomial_sub_uniformizer_eq_zero : Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.laurentMap hk hq hϖ0 (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomialSubUniformizer hq ϖ) = 0 := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.laurentMap, RingHom.comp_apply, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_monomial_sub_uniformizer, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearAlgHom_single,
    Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearAlgHom_single, hq, one_smul, sub_self, map_zero, zero_smul, sub_zero, zpow_one, zpow_zero, one_mul, mul_one, sub_self]

def _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientLaurentMap : Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.TB hq ϖ →+* AddMonoidAlgebra (FractionRing O') (Fin n → ℤ) :=
  Ideal.Quotient.lift _ (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.laurentMap hk hq hϖ0) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.laurentMap_monomial_sub_uniformizer_eq_zero, mul_zero]

omit hk hϖ0 in

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_add_mem (a : Fin n → ℤ) : ∃ N : ℕ, a + N • q₀ ∈ monomialCone nr := by
  refine ⟨∑ i, (nr i a).natAbs, fun i => ?_⟩
  rw [map_add, map_nsmul, hq, nsmul_eq_mul, mul_one]
  have h1 : ((nr i a).natAbs : ℤ) ≤ ((∑ j, (nr j a).natAbs : ℕ) : ℤ) := by
    exact_mod_cast Finset.single_le_sum (f := fun j => (nr j a).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  push_cast at h1 ⊢
  have h3 := neg_abs_le (nr i a)
  linarith

variable [IsDiscreteValuationRing O'] (hϖ : Irreducible ϖ)
include hϖ

omit hk hϖ0 in

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.clear_denom (x : AddMonoidAlgebra (FractionRing O') (Fin n → ℤ)) :
    ∃ (M N : ℕ) (h : AddMonoidAlgebra O' (monomialCone nr)),
      Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent nr h = AddMonoidAlgebra.single (N • q₀) (algebraMap O' _ ϖ ^ M) * x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨M₁, N₁, h₁, e₁⟩ := hx
    obtain ⟨M₂, N₂, h₂, e₂⟩ := hy
    have hm₁ : N₁ • q₀ ∈ monomialCone nr := nsmul_mem (Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq) N₁
    have hm₂ : N₂ • q₀ ∈ monomialCone nr := nsmul_mem (Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq) N₂
    refine ⟨M₁ + M₂, N₁ + N₂, AddMonoidAlgebra.single ⟨N₂ • q₀, hm₂⟩ (ϖ ^ M₂) * h₁ +
      AddMonoidAlgebra.single ⟨N₁ • q₀, hm₁⟩ (ϖ ^ M₁) * h₂, ?_⟩
    rw [map_add, map_mul, map_mul, e₁, e₂, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_single, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_single, ← mul_assoc, ← mul_assoc,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_add]
    congr 2 <;> congr 1 <;> simp only [add_smul, map_pow, pow_add] <;> first | abel | ring
  | single a r =>
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective O' r
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    obtain ⟨j, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hy0 hϖ
    obtain ⟨N, hN⟩ := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_add_mem hq a
    refine ⟨j, N, AddMonoidAlgebra.single ⟨a + N • q₀, hN⟩ (x * u), ?_⟩
    rw [Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_single, AddMonoidAlgebra.single_mul_single, add_comm (N • q₀)]
    congr 1
    have hy' : algebraMap O' (FractionRing O') y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O' _)).2 hy0
    rw [← map_pow, ← hu, map_mul, map_mul]
    field_simp

omit hk hϖ0 in

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.eq_zero_of_uniformizer_mul_eq_zero (y : Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.TB hq ϖ) (hy : Ideal.Quotient.mk _ (algebraMap O' _ ϖ) * y = 0) : y = 0 := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hy
  obtain ⟨h₁, hh⟩ := hy
  set ρ := AddMonoidAlgebra.mapRingHom (monomialCone nr) (IsLocalRing.residue O') with hρdef
  have hρϖ : ρ (algebraMap O' _ ϖ) = 0 := by
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, hρdef, AddMonoidAlgebra.coe_mapRingHom]
    erw [AddMonoidAlgebra.map_single]
    simp [(IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)]
  have hρ := congrArg ρ hh
  rw [map_mul, map_mul, hρϖ, zero_mul] at hρ
  have := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.noZeroDivisors_cone (nr := nr) (IsLocalRing.ResidueField O')
  have hρt : ρ (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomialSubUniformizer hq ϖ) ≠ 0 := by
    rw [Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomialSubUniformizer, map_sub, hρϖ, sub_zero, hρdef, AddMonoidAlgebra.coe_mapRingHom]
    erw [AddMonoidAlgebra.map_single]
    simp
  have h0 : ρ h₁ = 0 := (mul_eq_zero.1 hρ).resolve_right hρt
  have hdvd : ∀ m, ϖ ∣ h₁.coeff m := fun m => by
    have := congrArg (fun z => z.coeff m) h0
    simp only [hρdef, AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    rw [IsLocalRing.residue_eq_zero_iff, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
      Ideal.mem_span_singleton] at this
    exact this
  obtain ⟨h₂, rfl⟩ := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_eq_smul_of_dvd ϖ h₁ hdvd
  have hg : g = h₂ * Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomialSubUniformizer hq ϖ := by
    have e : ϖ • g = ϖ • (h₂ * Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomialSubUniformizer hq ϖ) := by
      rw [Algebra.smul_def, ← hh, smul_mul_assoc, Algebra.smul_def]
    apply AddMonoidAlgebra.ext
    ext m
    have := congrArg (fun z => z.coeff m) e
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hϖ.ne_zero this
  rw [hg]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))

omit hk hϖ0 in
theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.eq_zero_of_uniformizer_pow_mul_eq_zero (j : ℕ) (y : Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.TB hq ϖ) (hy : Ideal.Quotient.mk _ (algebraMap O' _ ϖ) ^ j * y = 0) :
    y = 0 := by
  induction j generalizing y with
  | zero => simpa using hy
  | succ j ih =>
    rw [pow_succ, mul_assoc] at hy
    exact Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.eq_zero_of_uniformizer_mul_eq_zero hq hϖ y (ih _ hy)

omit [IsDomain O'] [IsDiscreteValuationRing O'] hk hϖ0 hϖ in
theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotient_mk_single_eq_algebraMap_uniformizer : Ideal.Quotient.mk (Ideal.span {Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomialSubUniformizer hq ϖ}) (AddMonoidAlgebra.single (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.qc hq) 1) =
    Ideal.Quotient.mk _ (algebraMap O' _ ϖ) := by
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

omit hϖ0 in
theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientLaurentMap_injective : Function.Injective (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientLaurentMap hk hq hϖ.ne_zero) := by
  let f := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientLaurentMap hk hq hϖ.ne_zero
  suffices hker : ∀ y, f y = 0 → y = 0 by
    intro a b hab
    apply sub_eq_zero.mp (hker (a - b) ?_)
    rw [f.map_sub, hab, sub_self]
  intro y hy
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h0 : Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.laurentMap hk hq hϖ.ne_zero g = 0 := hy
  have hmem := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.sub_shearAlgHom_mem (nr ⟨0, hk⟩) q₀ _ (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.algebraMap_fractionRing_ne_zero hk hq hϖ.ne_zero) (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent nr g)
  have hz : Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearAlgHom (nr ⟨0, hk⟩) q₀ _ (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.algebraMap_fractionRing_ne_zero hk hq hϖ.ne_zero) (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent nr g) = 0 := h0
  rw [hz, sub_zero, Ideal.mem_span_singleton'] at hmem
  obtain ⟨h, hh⟩ := hmem
  obtain ⟨M, N, h', hh'⟩ := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.clear_denom hq hϖ h
  have hN : N • q₀ ∈ monomialCone nr := nsmul_mem (Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq) N
  have key : AddMonoidAlgebra.single ⟨N • q₀, hN⟩ (ϖ ^ M) * g = h' * Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomialSubUniformizer hq ϖ := by
    apply Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_injective
    rw [map_mul, map_mul, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_single, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_monomial_sub_uniformizer, hh', ← hh, map_pow]
    ring
  have e1 : AddMonoidAlgebra.single (⟨N • q₀, hN⟩ : monomialCone nr) (ϖ ^ M) =
      (algebraMap O' _ ϖ) ^ M * (AddMonoidAlgebra.single (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.qc hq) 1) ^ N := by
    rw [AddMonoidAlgebra.single_pow, one_pow, ← map_pow, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    congr 1
  have key' : (Ideal.Quotient.mk (Ideal.span {Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomialSubUniformizer hq ϖ}) (algebraMap O' _ ϖ)) ^ (M + N) *
      Ideal.Quotient.mk _ g = 0 := by
    have : Ideal.Quotient.mk (Ideal.span {Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomialSubUniformizer hq ϖ}) (AddMonoidAlgebra.single ⟨N • q₀, hN⟩ (ϖ ^ M) * g) = 0 := by
      rw [key, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rwa [map_mul, e1, map_mul, map_pow, map_pow, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotient_mk_single_eq_algebraMap_uniformizer hq, ← pow_add] at this
  exact Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.eq_zero_of_uniformizer_pow_mul_eq_zero hq hϖ _ _ key'

omit hϖ0 in
theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.isDomain_quotient_span_monomial_sub_uniformizer : IsDomain (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.TB hq ϖ) :=
  Function.Injective.isDomain (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientLaurentMap hk hq hϖ.ne_zero) (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientLaurentMap_injective hk hq hϖ)

end

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.toric_isDomain (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {n k' : ℕ}
    (nr : Fin k' → (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ) (hq : ∀ i, nr i q₀ = 1) (hk : 0 < k') (s : ℕ) (ϖ : O')
    (hϖ : Irreducible ϖ) : IsDomain (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) := by
  have := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.isDomain_quotient_span_monomial_sub_uniformizer hk hq hϖ
  show IsDomain (MvPolynomial (Fin s) (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.TB hq ϖ))
  infer_instance

section

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomial_algIndep {K : Type*} [Field K] {n m : ℕ} (w : Fin m → (Fin n → ℤ)) (hw : LinearIndependent ℤ w)
    (c : Fin m → K) (hc : ∀ j, c j ≠ 0) :
    AlgebraicIndependent K (fun j => AddMonoidAlgebra.single (w j) (c j)) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  set L : (Fin m →₀ ℕ) → (Fin n → ℤ) := fun e => ∑ j, (e j : ℤ) • w j with hLdef
  have hL : Function.Injective L := by
    intro e e' h
    have h0 : ∑ j, ((e j : ℤ) - e' j) • w j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 h
    have := Fintype.linearIndependent_iff.1 hw _ h0
    ext j; have := this j; omega
  have key : MvPolynomial.aeval (fun j => AddMonoidAlgebra.single (w j) (c j)) p =
      ∑ e ∈ p.support, AddMonoidAlgebra.single (L e) (p.coeff e * ∏ j, c j ^ e j) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.coe_algebraMap,
      Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add,
      hLdef, natCast_zsmul]
  ext e
  have h2 := congrArg (fun z => z.coeff (L e)) (key.symm.trans hp)
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    hL.eq_iff, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  rw [Finset.sum_ite_eq'] at h2
  split_ifs at h2 with he
  · rw [MvPolynomial.coeff_zero_apply]
    exact (mul_eq_zero.1 h2).resolve_right (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hc j))
  · rw [MvPolynomial.coeff_zero_apply]; exact MvPolynomial.notMem_support_iff.1 he

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.algIndep_sumElim_C_X {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {ι σ : Type*} {x : ι → A}
    (hx : AlgebraicIndependent R x) :
    AlgebraicIndependent R (Sum.elim (fun i => (MvPolynomial.C (x i) : MvPolynomial σ A)) MvPolynomial.X) := by
  have h : (MvPolynomial.aeval (Sum.elim (fun i => (MvPolynomial.C (x i) : MvPolynomial σ A)) MvPolynomial.X) :
      MvPolynomial (ι ⊕ σ) R →ₐ[R] MvPolynomial σ A) =
      (MvPolynomial.mapAlgHom (MvPolynomial.aeval x)).comp
        ((MvPolynomial.sumAlgEquiv R σ ι).toAlgHom.comp (MvPolynomial.rename Sum.swap)) := by
    apply MvPolynomial.algHom_ext
    rintro (i | j) <;> simp
  show Function.Injective _
  rw [h]
  exact (MvPolynomial.map_injective _ hx).comp
    ((MvPolynomial.sumAlgEquiv R σ ι).injective.comp (MvPolynomial.rename_injective _ Sum.swap_leftInverse.injective))

end

section
variable {O' : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
variable {n k' : ℕ} {nr : Fin k' → (Fin n → ℤ) →+ ℤ} {q₀ : Fin n → ℤ}
variable (hk : 0 < k') (hq : ∀ i, nr i q₀ = 1) {ϖ : O'} (hϖ : Irreducible ϖ)
include hk hq hϖ

def _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientMapOfIrreducible : Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.TB hq ϖ →ₐ[O'] AddMonoidAlgebra (FractionRing O') (Fin n → ℤ) :=
  { Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientLaurentMap hk hq hϖ.ne_zero with
    commutes' := fun r => by
      change Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientLaurentMap hk hq hϖ.ne_zero (Ideal.Quotient.mk _ (algebraMap O' _ r)) = _
      rw [Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientLaurentMap, Ideal.Quotient.lift_mk, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.laurentMap, RingHom.comp_apply, AddMonoidAlgebra.coe_algebraMap,
        Function.comp_apply, show (AddMonoidAlgebra.single (0 : monomialCone nr) (algebraMap O' O' r)) =
          AddMonoidAlgebra.single 0 r from rfl, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_single, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearAlgHom_single, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply]
      simp }

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientMapOfIrreducible_mk_single (a : monomialCone nr) :
    Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientMapOfIrreducible hk hq hϖ (Ideal.Quotient.mk _ (AddMonoidAlgebra.single a 1)) =
      AddMonoidAlgebra.single ((a : Fin n → ℤ) - nr ⟨0, hk⟩ a • q₀)
        (algebraMap O' (FractionRing O') ϖ ^ nr ⟨0, hk⟩ a) := by
  change Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientLaurentMap hk hq hϖ.ne_zero (Ideal.Quotient.mk _ _) = _
  rw [Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientLaurentMap, Ideal.Quotient.lift_mk, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.laurentMap, RingHom.comp_apply, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.coneAlgebraToLaurent_single, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.shearAlgHom_single, map_one, one_mul]

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.algebraicIndependent_single_sumElim_X {s m : ℕ} (v : Fin m → monomialCone nr)
    (hv : LinearIndependent ℤ (Fin.cons q₀ (fun j => (v j : Fin n → ℤ)) : Fin (m + 1) → (Fin n → ℤ))) :
    AlgebraicIndependent O' (Sum.elim (fun j => (MvPolynomial.C (Ideal.Quotient.mk _ (AddMonoidAlgebra.single (v j) 1)) :
      MvPolynomial (Fin s) (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.TB hq ϖ))) MvPolynomial.X) := by
  set n₀ := nr ⟨0, hk⟩
  set c := algebraMap O' (FractionRing O') ϖ
  have hc : c ≠ 0 := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.algebraMap_fractionRing_ne_zero hk hq hϖ.ne_zero
  set w : Fin m → (Fin n → ℤ) := fun j => (v j : Fin n → ℤ) - n₀ (v j) • q₀
  have hw : LinearIndependent ℤ w := by
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro g hg j
    have := hv (Fin.cons (-∑ j, g j * n₀ (v j)) g) (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hg]
      simp only [w, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, neg_smul]
      abel)
    simpa using this (Fin.succ j)
  have h1 := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.algIndep_sumElim_C_X (σ := Fin s)
    (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.monomial_algIndep w hw (fun j => c ^ n₀ (v j)) fun j => zpow_ne_zero _ hc)
  have h2 := h1.restrictScalars (R := O') (IsFractionRing.injective O' (FractionRing O'))
  refine AlgebraicIndependent.of_comp (MvPolynomial.mapAlgHom (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientMapOfIrreducible hk hq hϖ)) ?_
  convert h2 using 1
  funext i
  rcases i with j | j
  · simp only [Function.comp_apply, Sum.elim_inl, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.quotientMapOfIrreducible_mk_single hk hq hϖ (v j))
  · simp [MvPolynomial.mapAlgHom_apply]

end

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_mul_pow_mem {k : Type u} [Field k] {vk : Valuation k NNReal} {O' : Type u} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] (κ' : O' ≃+* vk.integer) {ϖ : O'} (hϖ : Irreducible ϖ) (c : k) :
    ∃ j : ℕ, c * ((κ' ϖ : vk.integer) : k) ^ j ∈ Set.range ((vk.integer.subtype).comp κ'.toRingHom) := by
  by_cases hc1 : vk c ≤ 1
  · exact ⟨0, κ'.symm ⟨c, hc1⟩, by simp⟩
  · have hc0 : c ≠ 0 := fun h => hc1 (by simp [h])
    have hi : vk c⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc1))
    set y := κ'.symm ⟨c⁻¹, hi⟩ with hy
    have hy0 : y ≠ 0 := by
      rw [hy, Ne, RingEquiv.symm_apply_eq, map_zero]
      intro h; exact inv_ne_zero hc0 (congrArg Subtype.val h)
    obtain ⟨j, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hy0 hϖ
    refine ⟨j, u, ?_⟩
    have h1 := congrArg (fun z => ((κ' z : vk.integer) : k)) hu
    simp only [map_mul, map_pow, Subring.coe_mul, Subring.coe_pow, hy, RingEquiv.apply_symm_apply] at h1
    simp only [RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [← h1, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.toric_algIndep {k : Type u} [Field k] {vk : Valuation k NNReal} (O' : Type u) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] (κ' : O' ≃+* vk.integer) {n k' : ℕ} (nr : Fin k' → (Fin n → ℤ) →+ ℤ)
    (q₀ : Fin n → ℤ) (hq : ∀ i, nr i q₀ = 1) (hk : 0 < k') (s : ℕ) (ϖ : O') (hϖ : Irreducible ϖ)
    (Ks : Type u) [Field Ks] [Algebra k Ks]
    (Φ : ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ →+* Ks) (hΦ : Function.Injective Φ)
    (hc : ∀ y : O', Φ (algebraMap O' _ y) = algebraMap k Ks (κ' y : k))
    {m : ℕ} (v : Fin m → (Fin n → ℤ)) (hvQ : ∀ j, v j ∈ monomialCone nr)
    (hv : LinearIndependent ℤ (Fin.cons q₀ v : Fin (m + 1) → (Fin n → ℤ))) :
    AlgebraicIndependent k (Sum.elim
      (fun j => Φ (MvPolynomial.C (Ideal.Quotient.mk _
        (AddMonoidAlgebra.single (⟨v j, hvQ j⟩ : monomialCone nr) (1 : O')))))
      (fun j => Φ (MvPolynomial.X j))) := by
  classical
  set θ : O' →+* k := (vk.integer.subtype).comp κ'.toRingHom with hθ
  have hθi : Function.Injective θ := Subtype.val_injective.comp κ'.injective
  set y : Fin m ⊕ Fin s → ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ :=
    Sum.elim (fun j => MvPolynomial.C (Ideal.Quotient.mk _ (AddMonoidAlgebra.single (⟨v j, hvQ j⟩ : monomialCone nr) 1)))
      MvPolynomial.X with hy
  have hyi : AlgebraicIndependent O' y := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.algebraicIndependent_single_sumElim_X hk hq hϖ (fun j => ⟨v j, hvQ j⟩) hv
  set x : Fin m ⊕ Fin s → Ks := Sum.elim
    (fun j => Φ (MvPolynomial.C (Ideal.Quotient.mk _ (AddMonoidAlgebra.single (⟨v j, hvQ j⟩ : monomialCone nr) (1 : O')))))
    (fun j => Φ (MvPolynomial.X j)) with hx
  have hcomm : Φ.comp (MvPolynomial.aeval y : MvPolynomial (Fin m ⊕ Fin s) O' →ₐ[O'] _).toRingHom =
      (MvPolynomial.aeval x : MvPolynomial (Fin m ⊕ Fin s) k →ₐ[k] Ks).toRingHom.comp (MvPolynomial.map θ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C, MvPolynomial.map_C]
      rw [hc]; rfl
    · rintro (j | j) <;> simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.map_X, hy, hx, Sum.elim_inl, Sum.elim_inr]
  rw [algebraicIndependent_iff]
  intro p hp
  choose jf hjf using fun c : k => Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_mul_pow_mem κ' hϖ c
  set J := p.support.sup fun e => jf (p.coeff e) with hJ
  set π₀ : k := θ ϖ with hπ₀
  have hπ₀0 : π₀ ≠ 0 := (map_ne_zero_iff _ hθi).2 hϖ.ne_zero
  have hmem : MvPolynomial.C (π₀ ^ J) * p ∈ Set.range (MvPolynomial.map θ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hcf
    obtain ⟨e, he, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hcf
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at he
    rw [MvPolynomial.coeff_C_mul]
    have hce : p.coeff e ≠ 0 := right_ne_zero_of_mul he
    have hle : jf (p.coeff e) ≤ J := Finset.le_sup (f := fun e => jf (p.coeff e)) (MvPolynomial.mem_support_iff.2 hce)
    obtain ⟨z, hz⟩ := hjf (p.coeff e)
    refine ⟨ϖ ^ (J - jf (p.coeff e)) * z, ?_⟩
    rw [map_mul, hz, map_pow, ← hπ₀, show ((κ' ϖ : vk.integer) : k) = π₀ from rfl, mul_comm (p.coeff e),
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  obtain ⟨p', hp'⟩ := hmem
  have h1 : Φ (MvPolynomial.aeval y p') = 0 := by
    have := congrArg (fun f => f p') hcomm
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this, hp', map_mul, hp, mul_zero]
  have h2 : p' = 0 := (algebraicIndependent_iff.1 hyi) p' ((map_eq_zero_iff Φ hΦ).1 h1)
  rw [h2, map_zero] at hp'
  exact (mul_eq_zero.1 hp'.symm).resolve_left (by
    intro h; rw [MvPolynomial.C_eq_zero] at h; exact pow_ne_zero _ hπ₀0 h)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
