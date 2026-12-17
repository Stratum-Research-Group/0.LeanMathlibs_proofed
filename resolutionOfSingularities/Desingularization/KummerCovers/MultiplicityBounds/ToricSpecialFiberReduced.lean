import Desingularization.KummerCovers.MultiplicityBounds.ToricModelReduced

open AlgebraicGeometry TensorProduct

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

section

variable {O : Type*} [CommRing O] {n k : ℕ} (nr : Fin k → (Fin n → ℤ) →+ ℤ)

theorem mem_sup_of_uniformizer_dvd_coeff {q₀ : Fin n → ℤ} (hq : ∀ i, nr i q₀ = 1) (ϖ : O)
    (f : AddMonoidAlgebra O (monomialCone nr))
    (hf : ∀ a : monomialCone nr, (∃ i, nr i a.1 = 0) → ϖ ∣ f.coeff a) :
    f ∈ Ideal.span {AddMonoidAlgebra.single (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O)} ⊔
      Ideal.span {algebraMap O (AddMonoidAlgebra O (monomialCone nr)) ϖ} := by
  classical
  rw [← AddMonoidAlgebra.sum_coeff_single f]
  refine Ideal.sum_mem _ fun a _ => ?_
  by_cases ha : ∃ i, nr i a.1 = 0
  · obtain ⟨c, hc⟩ := hf a ha
    refine Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨AddMonoidAlgebra.single a c, ?_⟩)
    rw [hc]; simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.single_mul_single, mul_comm]
  · push Not at ha
    have hb : a.1 - q₀ ∈ monomialCone nr := fun i => by
      have h1 := a.2 i
      have h2 := ha i
      rw [map_sub, hq i]; omega
    refine Ideal.mem_sup_left (Ideal.mem_span_singleton'.2 ⟨AddMonoidAlgebra.single ⟨_, hb⟩ (f.coeff a), ?_⟩)
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    exact Subtype.ext (by simp)

noncomputable def faceHom (K : Type*) [CommRing K] (i : Fin k) :
    Multiplicative (monomialCone nr) →* AddMonoidAlgebra K (Fin n → ℤ) where
  toFun a := if nr i (Multiplicative.toAdd a).1 = 0 then AddMonoidAlgebra.single (Multiplicative.toAdd a).1 1 else 0
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' a b := by
    have ha := (Multiplicative.toAdd a).2 i
    have hb := (Multiplicative.toAdd b).2 i
    change 0 ≤ nr i (Multiplicative.toAdd a).1 at ha
    change 0 ≤ nr i (Multiplicative.toAdd b).1 at hb
    simp only [toAdd_mul, AddSubmonoid.coe_add, map_add]
    by_cases h1 : nr i (Multiplicative.toAdd a).1 = 0 <;> by_cases h2 : nr i (Multiplicative.toAdd b).1 = 0
    · simp [h1, h2, AddMonoidAlgebra.single_mul_single]
    · have : nr i (Multiplicative.toAdd a).1 + nr i (Multiplicative.toAdd b).1 ≠ 0 := by omega
      simp [h1, h2]
    · have : nr i (Multiplicative.toAdd a).1 + nr i (Multiplicative.toAdd b).1 ≠ 0 := by omega
      simp [h1, h2]
    · have : nr i (Multiplicative.toAdd a).1 + nr i (Multiplicative.toAdd b).1 ≠ 0 := by omega
      simp [h1, h2, this]

theorem uniformizer_dvd_coeff_of_pow_mem_sup [IsLocalRing O] {q₀ : Fin n → ℤ} (hq : ∀ i, nr i q₀ = 1) {ϖ : O}
    (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) (f : AddMonoidAlgebra O (monomialCone nr)) (N : ℕ)
    (hN : f ^ N ∈ Ideal.span {AddMonoidAlgebra.single (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O)} ⊔
      Ideal.span {algebraMap O (AddMonoidAlgebra O (monomialCone nr)) ϖ}) :
    ∀ a : monomialCone nr, (∃ i, nr i a.1 = 0) → ϖ ∣ f.coeff a := by
  classical
  rintro a ⟨i, hi⟩
  set φ := AddMonoidAlgebra.lift O (AddMonoidAlgebra (IsLocalRing.ResidueField O) (Fin n → ℤ)) (monomialCone nr)
    (faceHom nr (IsLocalRing.ResidueField O) i)
  have hϖ0 : IsLocalRing.residue O ϖ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, hϖ]; exact Ideal.mem_span_singleton_self ϖ
  have hL : Ideal.span {AddMonoidAlgebra.single (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O)} ⊔
      Ideal.span {algebraMap O (AddMonoidAlgebra O (monomialCone nr)) ϖ} ≤ RingHom.ker φ.toRingHom := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AddMonoidAlgebra.lift_single]
      simp [faceHom, hq i]
    · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
        AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, IsLocalRing.ResidueField.algebraMap_eq, hϖ0]
      simp
  have h0 : φ f ^ N = 0 := by rw [← map_pow]; exact hL hN
  have h1 : φ f = 0 := IsNilpotent.eq_zero ⟨N, h0⟩
  have h2 : (φ f).coeff a.1 = IsLocalRing.residue O (f.coeff a) := by
    rw [AddMonoidAlgebra.lift_apply, AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum,
      Finsupp.finsetSum_apply, Finset.sum_eq_single a]
    · simp [faceHom, hi, Algebra.smul_def,
        IsLocalRing.ResidueField.algebraMap_eq]
    · intro b _ hb
      have hb' : b.1 ≠ a.1 := fun h => hb (Subtype.ext h)
      by_cases h : nr i b.1 = 0
      · simp [faceHom, h, hb']
      · simp [faceHom, h]
    · intro ha
      rw [Finsupp.notMem_support_iff.1 ha]; simp
  rw [h1] at h2
  have h3 : f.coeff a ∈ IsLocalRing.maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff, ← h2]; rfl
  rw [hϖ, Ideal.mem_span_singleton] at h3
  exact h3

theorem isRadical_toricSpecialFiberIdeal [IsLocalRing O] {q₀ : Fin n → ℤ} (hq : ∀ i, nr i q₀ = 1) {ϖ : O}
    (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) :
    (Ideal.span {AddMonoidAlgebra.single (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O)} ⊔
      Ideal.span {algebraMap O (AddMonoidAlgebra O (monomialCone nr)) ϖ}).IsRadical := by
  rintro f ⟨N, hN⟩
  exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.mem_sup_of_uniformizer_dvd_coeff nr hq ϖ f (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.uniformizer_dvd_coeff_of_pow_mem_sup nr hq hϖ f N hN)

theorem fg_monomialCone (hsh : ∀ a, (∀ i, nr i a = 0) → a = 0) : AddMonoid.FG (monomialCone nr) := by
  let L : monomialCone nr →+ (Fin k → ℕ) :=
    { toFun := fun a i => (nr i a.1).toNat
      map_zero' := by ext i; simp
      map_add' := fun a b => by
        ext i
        have ha : 0 ≤ nr i a.1 := a.2 i
        have hb : 0 ≤ nr i b.1 := b.2 i
        simp only [AddSubmonoid.coe_add, map_add, Pi.add_apply]
        omega }
  have hL : ∀ a i, ((L a i : ℕ) : ℤ) = nr i a.1 := fun a i => by
    have ha : 0 ≤ nr i a.1 := a.2 i
    change (((nr i a.1).toNat : ℕ) : ℤ) = _
    omega
  have hinj : Function.Injective L := by
    intro a b hab
    refine Subtype.ext (sub_eq_zero.1 (hsh _ fun i => ?_))
    rw [map_sub, ← hL a i, ← hL b i, hab, sub_self]
  have hP : (AddMonoidHom.mrange L).FG := by
    refine AddSubmonoid.fg_of_subtractive fun x hx y hxy => ?_
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hxy
    have hc : b.1 - a.1 ∈ monomialCone nr := fun i => by
      have := congrArg (fun z => ((z i : ℕ) : ℤ)) hb
      simp only [Pi.add_apply, Nat.cast_add, hL] at this
      rw [map_sub]; omega
    refine ⟨⟨_, hc⟩, funext fun i => ?_⟩
    have := congrArg (fun z => ((z i : ℕ) : ℤ)) hb
    simp only [Pi.add_apply, Nat.cast_add, hL] at this
    have h2 := hL ⟨_, hc⟩ i
    simp only [map_sub] at h2
    omega
  have : AddMonoid.FG (AddMonoidHom.mrange L) := (AddMonoid.fg_iff_addSubmonoid_fg _).2 hP
  let e : monomialCone nr ≃+ AddMonoidHom.mrange L :=
    AddEquiv.ofBijective L.mrangeRestrict ⟨fun a b h => hinj (congrArg Subtype.val h), L.mrangeRestrict_surjective⟩
  exact AddMonoid.fg_of_surjective e.symm.toAddMonoidHom e.symm.surjective

end

theorem toricSpecialFiber_reduced : ToricSpecialFiberReduced.{u} := by
  intro O' _ _ _ n k s nr q₀ hq ϖ hsh hϖ
  set A := AddMonoidAlgebra O' (monomialCone nr)
  set t : A := AddMonoidAlgebra.single (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O')
  set I : Ideal A := Ideal.span {t - algebraMap O' A ϖ}
  set J' : Ideal A := Ideal.span {algebraMap O' A ϖ}
  set R := A ⧸ I
  set T := ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ
  set m := IsLocalRing.maximalIdeal O'
  have hm : m = Ideal.span {ϖ} := hϖ.maximalIdeal_eq

  have hSupEq : I ⊔ J' = Ideal.span {t} ⊔ J' := by
    refine le_antisymm (sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) le_sup_right)
      (sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) le_sup_right)
    · exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self t))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    · have : t = (t - algebraMap O' A ϖ) + algebraMap O' A ϖ := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have h1 : _root_.IsReduced (A ⧸ (I ⊔ J')) := by
    rw [hSupEq]
    exact (Ideal.isRadical_iff_quotient_reduced _).1 (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isRadical_toricSpecialFiberIdeal nr hq hm)
  have hJ : m.map (algebraMap O' R) = J'.map (Ideal.Quotient.mk I) := by
    rw [hm, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      Ideal.Quotient.mk_algebraMap]
  have h2 : _root_.IsReduced (R ⧸ m.map (algebraMap O' R)) := by
    rw [hJ]
    exact isReduced_of_injective (DoubleQuot.quotQuotEquivQuotSup I J').toRingHom
      (DoubleQuot.quotQuotEquivQuotSup I J').injective
  have hT : m.map (algebraMap O' T) = (m.map (algebraMap O' R)).map MvPolynomial.C := by
    rw [Ideal.map_map, IsScalarTower.algebraMap_eq O' R T, MvPolynomial.algebraMap_eq]
  have h3 : _root_.IsReduced (T ⧸ m.map (algebraMap O' T)) := by
    rw [hT]
    have e := (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin s) (m.map (algebraMap O' R))).symm
    exact isReduced_of_injective e.toRingEquiv.toRingHom e.injective
  have e4 := Algebra.TensorProduct.quotIdealMapEquivTensorQuot T m
  refine ⟨isReduced_of_injective (e4.symm.toRingEquiv.toRingHom :
    T ⊗[O'] IsLocalRing.ResidueField O' →+* T ⧸ m.map (algebraMap O' T)) e4.symm.injective, ?_⟩

  have : AddMonoid.FG (monomialCone nr) := fg_monomialCone nr hsh
  have : Algebra.FiniteType O' R := inferInstance
  have : Algebra.FiniteType O' T := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have : IsNoetherianRing (IsLocalRing.ResidueField O' ⊗[O'] T) :=
    Algebra.FiniteType.isNoetherianRing (IsLocalRing.ResidueField O') _
  exact isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm O' _ T).toRingEquiv

theorem isReduced_toricSpecialFiber {O' : Type*} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {n k : ℕ}
    (nr : Fin k → (Fin n → ℤ) →+ ℤ) {q₀ : Fin n → ℤ} (hq : ∀ i, nr i q₀ = 1) {ϖ : O'} (hϖ : Irreducible ϖ) :
    _root_.IsReduced ((AddMonoidAlgebra O' (monomialCone nr) ⧸ Ideal.span {(AddMonoidAlgebra.single
      (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O') - algebraMap O' (AddMonoidAlgebra O' (monomialCone nr)) ϖ)}) ⧸
      Ideal.span {(algebraMap O' (AddMonoidAlgebra O' (monomialCone nr) ⧸ Ideal.span {(AddMonoidAlgebra.single
        (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O') - algebraMap O' (AddMonoidAlgebra O' (monomialCone nr)) ϖ)}) ϖ)}) := by
  set A := AddMonoidAlgebra O' (monomialCone nr)
  set t : A := AddMonoidAlgebra.single (⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ : monomialCone nr) (1 : O')
  set I : Ideal A := Ideal.span {t - algebraMap O' A ϖ}
  set J' : Ideal A := Ideal.span {algebraMap O' A ϖ}
  have hm : IsLocalRing.maximalIdeal O' = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hSupEq : I ⊔ J' = Ideal.span {t} ⊔ J' := by
    refine le_antisymm (sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) le_sup_right)
      (sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) le_sup_right)
    · exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self t))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    · have : t = (t - algebraMap O' A ϖ) + algebraMap O' A ϖ := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have h1 : _root_.IsReduced (A ⧸ (I ⊔ J')) := by
    rw [hSupEq]
    exact (Ideal.isRadical_iff_quotient_reduced _).1 (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isRadical_toricSpecialFiberIdeal nr hq hm)
  have hJ : Ideal.span {algebraMap O' (A ⧸ I) ϖ} = J'.map (Ideal.Quotient.mk I) := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.Quotient.mk_algebraMap]
  rw [hJ]
  exact isReduced_of_injective (DoubleQuot.quotQuotEquivQuotSup I J').toRingHom
    (DoubleQuot.quotQuotEquivQuotSup I J').injective

theorem toricModel_reduced : ReducedSpecialFiberOfLocallyToric.{u} := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.toricModel_reduced_of_toricSpecialFiber_reduced Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.toricSpecialFiber_reduced

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
