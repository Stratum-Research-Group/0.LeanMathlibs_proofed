import Mathlib
import LargeCharacteristic.GenericRank
import LargeCharacteristic.Foundations.FiniteAlgebraRank

noncomputable section

namespace LargeCharacteristic.Mixed

open scoped Pointwise TensorProduct

section RankFormulaHelpers

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

private theorem rankFormula_isDVR {x : R} (hx : x ≠ 0) [(Ideal.span {x}).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {x})) := by
  set L := Localization.AtPrime (Ideal.span {x})
  have hmax : IsLocalRing.maximalIdeal L = Ideal.span {algebraMap R L x} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {x}) L, Ideal.map_span,
      Set.image_singleton]
  have hinj : Function.Injective (algebraMap R L) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {x}))
  have hnf : ¬ IsField L := by
    intro hf
    have h0 := IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
    rw [hmax, Ideal.span_singleton_eq_bot] at h0
    exact hx (hinj (by rw [h0, map_zero]))
  have : IsNoetherianRing L :=
    IsLocalization.isNoetherianRing (Ideal.span {x}).primeCompl _ inferInstance
  have hpr : (IsLocalRing.maximalIdeal L).IsPrincipal := ⟨⟨_, hmax⟩⟩
  exact ((IsDiscreteValuationRing.TFAE L hnf).out 1 5).mpr hpr

private theorem rankFormula_free {x : R} (hx : x ≠ 0) [(Ideal.span {x}).IsPrime]
    (N : Type*) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hN : ∀ e : N, x • e = 0 → e = 0) :
    Module.Free (Localization.AtPrime (Ideal.span {x}))
      (Localization.AtPrime (Ideal.span {x}) ⊗[R] N) := by
  set L := Localization.AtPrime (Ideal.span {x})
  have := rankFormula_isDVR hx
  have hirr : Irreducible (algebraMap R L x) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {x}) L, Ideal.map_span,
      Set.image_singleton]
  have key : ∀ z : L ⊗[R] N, algebraMap R L x • z = 0 → z = 0 := by
    intro z hz
    obtain ⟨⟨e, s⟩, hs⟩ := IsLocalizedModule.surj (Ideal.span {x}).primeCompl
      (TensorProduct.mk R L N 1) z
    rw [Submonoid.smul_def] at hs
    have h1 : TensorProduct.mk R L N 1 (x • e) = 0 := by
      rw [LinearMap.map_smul, ← hs, smul_comm, ← algebraMap_smul L x z, hz, smul_zero]
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := (Ideal.span {x}).primeCompl)
      (f := TensorProduct.mk R L N 1) (h1.trans (map_zero _).symm)
    rw [Submonoid.smul_def, Submonoid.smul_def, smul_zero, smul_comm] at hc
    have h2 : (c : R) • e = 0 := hN _ hc
    have h3 : ((c : R) * s) • z = 0 := by
      rw [mul_smul, hs, ← LinearMap.map_smul, h2, map_zero]
    have hu : IsUnit (algebraMap R L ((c : R) * s)) := IsLocalization.map_units _ (c * s)
    rw [← algebraMap_smul L] at h3
    exact hu.smul_eq_zero.mp h3
  have hpow : ∀ (k : ℕ) (y : L ⊗[R] N), (algebraMap R L x) ^ k • y = 0 → y = 0 := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih =>
      intro y hy
      rw [pow_succ, mul_smul] at hy
      exact key _ (ih _ hy)
  have : Module.IsTorsionFree L (L ⊗[R] N) := by
    refine ⟨fun a ha z w hzw => ?_⟩
    have hzw' : a • z = a • w := hzw
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha.ne_zero hirr
    have h0 : ((u : L) * (algebraMap R L x) ^ k) • (z - w) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact hzw'
    rw [mul_smul, u.isUnit.smul_eq_zero] at h0
    exact sub_eq_zero.mp (hpow k _ h0)
  exact Module.free_of_finite_type_torsion_free'

private theorem rankFormula_quotient {x : R} (hx : x ≠ 0) [(Ideal.span {x}).IsPrime]
    (N : Type*) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hN : ∀ e : N, x • e = 0 → e = 0) :
    genericRank (R ⧸ Ideal.span {x}) (N ⧸ (Ideal.span {x}) • (⊤ : Submodule R N)) =
      genericRank R N := by
  set p := Ideal.span {x}
  set L := Localization.AtPrime p
  set k := p.ResidueField
  have := rankFormula_free hx N hN
  have hinj : Function.Injective (algebraMap R L) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors p)
  have : FaithfulSMul (R ⧸ p) k :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr p.injective_algebraMap_quotient_residueField
  have hsurj : Function.Surjective (algebraMap R (R ⧸ p)) := Ideal.Quotient.mk_surjective
  let e1 : (R ⧸ p) ⊗[R] N ≃ₗ[R ⧸ p] N ⧸ p • (⊤ : Submodule R N) :=
    (TensorProduct.quotTensorEquivQuotSMul N p).extendScalarsOfSurjective hsurj
  let e : k ⊗[R ⧸ p] (N ⧸ p • (⊤ : Submodule R N)) ≃ₗ[k] k ⊗[L] (L ⊗[R] N) :=
    (e1.symm.baseChange (R ⧸ p) k _ _).trans
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R (R ⧸ p) k k N).trans
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R L k k N).symm)
  rw [finiteAlgebraRank_genericRank_eq_finrank, ← (TensorProduct.isBaseChange (R ⧸ p)
      (N ⧸ p • (⊤ : Submodule R N)) k).finrank_eq, e.finrank_eq, Module.finrank_baseChange,
    ← finiteAlgebraRank_genericRank_eq_finrank, genericRank_baseChange hinj]

private theorem rankFormula_congr {A : Type*} [CommRing A] [IsDomain A] [Algebra R A]
    (hA : Function.Surjective (algebraMap R A)) {P Q : Type*} [AddCommGroup P] [Module R P]
    [Module A P] [IsScalarTower R A P] [AddCommGroup Q] [Module R Q] [Module A Q]
    [IsScalarTower R A Q] (e : P ≃ₗ[R] Q) : genericRank A P = genericRank A Q := by
  rw [finiteAlgebraRank_genericRank_eq_finrank, finiteAlgebraRank_genericRank_eq_finrank]
  exact (e.extendScalarsOfSurjective hA).finrank_eq

private theorem rankFormula_smul_top_le {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (I : Ideal R) (f : M →ₗ[R] N) :
    I • (⊤ : Submodule R M) ≤ (I • (⊤ : Submodule R N)).comap f := by
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

private theorem rankFormula_mem_smul_top {M : Type*} [AddCommGroup M] [Module R M] (x : R)
    (m : M) : m ∈ (Ideal.span {x}) • (⊤ : Submodule R M) ↔ ∃ n : M, x • n = m := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

end RankFormulaHelpers

theorem rankFormula_genericRank {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {x : R} (hx : x ≠ 0) [(Ideal.span {x}).IsPrime] (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    genericRank R M + genericRank (R ⧸ Ideal.span {x}) (Submodule.torsionBy R M x) =
      genericRank (R ⧸ Ideal.span {x}) (M ⧸ (Ideal.span {x}) • (⊤ : Submodule R M)) := by
  classical
  set p := Ideal.span {x} with hp
  have hsurj : Function.Surjective (algebraMap R (R ⧸ p)) := Ideal.Quotient.mk_surjective
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' R M
  set K := LinearMap.ker π with hK
  have htfF : ∀ f : Fin m → R, x • f = 0 → f = 0 := by
    intro f hf
    funext i
    have := congrFun hf i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hx
  have htfK : ∀ k : K, x • k = 0 → k = 0 := fun k hk =>
    Subtype.ext (htfF _ (congrArg Subtype.val hk))
  have hAF : genericRank (R ⧸ p) ((Fin m → R) ⧸ p • (⊤ : Submodule R (Fin m → R))) =
      genericRank R (Fin m → R) := rankFormula_quotient hx (Fin m → R) htfF
  have hAK : genericRank (R ⧸ p) (K ⧸ p • (⊤ : Submodule R K)) = genericRank R K :=
    rankFormula_quotient hx K htfK
  have hRF : genericRank R (Fin m → R) = genericRank R K + genericRank R M :=
    genericRank_eq_add_of_exact K.subtype π K.injective_subtype hπ
      (by rw [Submodule.range_subtype])
  let ι : (K ⧸ p • (⊤ : Submodule R K)) →ₗ[R ⧸ p]
      ((Fin m → R) ⧸ p • (⊤ : Submodule R (Fin m → R))) :=
    (Submodule.mapQ _ _ K.subtype (rankFormula_smul_top_le p K.subtype)).extendScalarsOfSurjective
      hsurj
  let πb : ((Fin m → R) ⧸ p • (⊤ : Submodule R (Fin m → R))) →ₗ[R ⧸ p]
      (M ⧸ p • (⊤ : Submodule R M)) :=
    (Submodule.mapQ _ _ π (rankFormula_smul_top_le p π)).extendScalarsOfSurjective hsurj
  have hι : ∀ k : K, ι (Submodule.Quotient.mk k) = Submodule.Quotient.mk (k : Fin m → R) :=
    fun k => rfl
  have hπb : ∀ f : Fin m → R, πb (Submodule.Quotient.mk f) = Submodule.Quotient.mk (π f) :=
    fun f => rfl
  have hπbs : Function.Surjective πb := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨f, rfl⟩ := hπ y
    exact ⟨_, hπb f⟩
  have hker : LinearMap.range ι = LinearMap.ker πb := by
    ext q
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · rintro ⟨q', hq'⟩
      obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
      rw [hι] at hq'
      rw [LinearMap.mem_ker, ← hq', hπb, Submodule.Quotient.mk_eq_zero]
      have : π (k : Fin m → R) = 0 := k.2
      rw [this]
      exact Submodule.zero_mem _
    · intro hq
      rw [LinearMap.mem_ker, hπb, Submodule.Quotient.mk_eq_zero, rankFormula_mem_smul_top] at hq
      obtain ⟨y, hy⟩ := hq
      obtain ⟨f0, rfl⟩ := hπ y
      have hk : f - x • f0 ∈ K := by
        rw [hK, LinearMap.mem_ker, map_sub, map_smul, hy, sub_self]
      refine ⟨Submodule.Quotient.mk ⟨_, hk⟩, ?_⟩
      rw [hι, Submodule.Quotient.eq]
      rw [rankFormula_mem_smul_top]
      exact ⟨-f0, by simp⟩
  set C := K.comap (x • LinearMap.id : (Fin m → R) →ₗ[R] (Fin m → R)) with hC
  have hmemC : ∀ f : Fin m → R, f ∈ C ↔ x • f ∈ K := fun f => Iff.rfl
  let φ : C →ₗ[R] (K ⧸ p • (⊤ : Submodule R K)) :=
    (p • (⊤ : Submodule R K)).mkQ ∘ₗ
      LinearMap.codRestrict K ((x • LinearMap.id) ∘ₗ C.subtype)
        (fun c => by simpa using (hmemC _).mp c.2)
  have hφ : ∀ c : C, φ c = Submodule.Quotient.mk ⟨x • (c : Fin m → R), c.2⟩ := fun c => rfl
  have hψmem : ∀ c : C, π (c : Fin m → R) ∈ Submodule.torsionBy R M x := by
    intro c
    rw [Submodule.mem_torsionBy_iff, ← map_smul]
    exact c.2
  let ψ : C →ₗ[R] Submodule.torsionBy R M x :=
    LinearMap.codRestrict _ (π ∘ₗ C.subtype) hψmem
  have hψ : ∀ c : C, ((ψ c : Submodule.torsionBy R M x) : M) = π (c : Fin m → R) := fun c => rfl
  have hψs : Function.Surjective ψ := by
    rintro ⟨t, ht⟩
    obtain ⟨f, rfl⟩ := hπ t
    have hf : f ∈ C := by
      rw [hmemC, hK, LinearMap.mem_ker, map_smul]
      exact (Submodule.mem_torsionBy_iff _ _).mp ht
    exact ⟨⟨f, hf⟩, Subtype.ext (hψ _)⟩
  have hkers : LinearMap.ker ψ = LinearMap.ker φ := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hφ, Submodule.Quotient.mk_eq_zero,
      rankFormula_mem_smul_top]
    constructor
    · intro h
      have hc : (c : Fin m → R) ∈ K := by
        rw [hK, LinearMap.mem_ker, ← hψ, h]
        rfl
      exact ⟨⟨_, hc⟩, rfl⟩
    · rintro ⟨k, hk⟩
      have h1 : x • ((k : Fin m → R) - c) = 0 := by
        rw [smul_sub, sub_eq_zero]
        exact congrArg Subtype.val hk
      have h2 : (c : Fin m → R) = k := (sub_eq_zero.mp (htfF _ h1)).symm
      apply Subtype.ext
      rw [hψ, h2]
      exact k.2
  have hrange : LinearMap.range φ = (LinearMap.ker ι).restrictScalars R := by
    ext q
    rw [Submodule.restrictScalars_mem, LinearMap.mem_ker]
    constructor
    · rintro ⟨c, rfl⟩
      rw [hφ, hι, Submodule.Quotient.mk_eq_zero, rankFormula_mem_smul_top]
      exact ⟨c, rfl⟩
    · intro hq
      obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [hι, Submodule.Quotient.mk_eq_zero, rankFormula_mem_smul_top] at hq
      obtain ⟨f, hf⟩ := hq
      have hfC : f ∈ C := by
        rw [hmemC, hf]
        exact k.2
      exact ⟨⟨f, hfC⟩, by rw [hφ]; congr 1; exact Subtype.ext hf⟩
  let eT : Submodule.torsionBy R M x ≃ₗ[R] LinearMap.range φ :=
    (ψ.quotKerEquivOfSurjective hψs).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hkers ≪≫ₗ
      φ.quotKerEquivRange
  let δ : Submodule.torsionBy R M x →ₗ[R ⧸ p] (K ⧸ p • (⊤ : Submodule R K)) :=
    ((LinearMap.range φ).subtype ∘ₗ eT.toLinearMap).extendScalarsOfSurjective hsurj
  have hδ : ∀ t, δ t = ((eT t : LinearMap.range φ) : K ⧸ p • (⊤ : Submodule R K)) :=
    fun t => rfl
  have hδi : Function.Injective δ := fun s t h =>
    eT.injective (Subtype.ext (by rwa [hδ, hδ] at h))
  have hδr : LinearMap.range δ = LinearMap.ker ι.rangeRestrict := by
    rw [LinearMap.ker_rangeRestrict]
    ext q
    constructor
    · rintro ⟨t, rfl⟩
      have h : ((eT t : LinearMap.range φ) : K ⧸ p • (⊤ : Submodule R K)) ∈
          (LinearMap.ker ι).restrictScalars R := by
        rw [← hrange]
        exact (eT t).2
      rw [hδ]
      exact h
    · intro hq
      have h : q ∈ LinearMap.range φ := by rw [hrange]; exact hq
      obtain ⟨t, ht⟩ := eT.surjective ⟨q, h⟩
      exact ⟨t, by rw [hδ, ht]⟩
  have hE2 := genericRank_eq_add_of_exact δ ι.rangeRestrict hδi ι.surjective_rangeRestrict hδr
  have hE1 := genericRank_eq_add_of_exact (LinearMap.range ι).subtype πb
    (LinearMap.range ι).injective_subtype hπbs (by rw [Submodule.range_subtype, hker])
  show genericRank R M + genericRank (R ⧸ p) (Submodule.torsionBy R M x) =
    genericRank (R ⧸ p) (M ⧸ p • (⊤ : Submodule R M))
  omega

private theorem rankFormula_swap_aux {B : Type*} [CommRing B] {a b : B}
    (hb : b ∈ nonZeroDivisors B) :
    Nonempty ((↥(Submodule.colon (Ideal.span {a}) {b}) ⧸
        Submodule.comap (Submodule.colon (Ideal.span {a}) {b}).subtype (Ideal.span {a})) ≃ₗ[B]
      (↥(Ideal.span {a} ⊓ Ideal.span {b}) ⧸
        Submodule.comap (Ideal.span {a} ⊓ Ideal.span {b}).subtype (Ideal.span {a * b}))) := by
  set C := Submodule.colon (Ideal.span {a}) {b} with hC
  set K := Ideal.span {a} ⊓ Ideal.span {b} with hK
  have hmem : ∀ u : C, (u : B) * b ∈ K := by
    intro u
    refine ⟨?_, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b)⟩
    have := Submodule.mem_colon_singleton.mp u.2
    simpa [smul_eq_mul] using this
  let f : C →ₗ[B] K :=
    { toFun := fun u => ⟨(u : B) * b, hmem u⟩
      map_add' := fun u v => by ext; simp [add_mul]
      map_smul' := fun r u => by ext; simp [mul_assoc] }
  have hf : ∀ u : C, ((f u : K) : B) = (u : B) * b := fun u => rfl
  have hinj : Function.Injective f := by
    intro u v h
    have h' : (u : B) * b = (v : B) * b := by rw [← hf, ← hf, h]
    exact Subtype.ext ((mul_cancel_right_mem_nonZeroDivisors hb).mp h')
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hya, hyb⟩
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hyb
    exact ⟨⟨u, Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using hya)⟩, rfl⟩
  let e := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  have he : ∀ u : C, ((e u : K) : B) = (u : B) * b := fun u => rfl
  refine ⟨Submodule.Quotient.equiv _ _ e ?_⟩
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨u, hu, hue⟩
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hu
    have h1 : y = (u : B) * b := by
      have h := congrArg Subtype.val hue
      simp only [LinearEquiv.coe_coe] at h
      rw [← he, h]
    rw [h1, ← ht]
    exact Ideal.mem_span_singleton'.mpr ⟨t, by ring⟩
  · intro hy'
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hy'
    obtain ⟨u, hu⟩ := hsurj ⟨y, hy⟩
    refine ⟨u, ?_, hu⟩
    have h1 : (u : B) * b = y := by rw [← hf, hu]
    have h2 : (u : B) * b = (t * a) * b := by rw [h1, ← ht]; ring
    rw [(mul_cancel_right_mem_nonZeroDivisors hb).mp h2]
    exact Ideal.mem_span_singleton'.mpr ⟨t, rfl⟩

theorem rankFormula_swap {B : Type*} [CommRing B] {a b : B} (ha : a ∈ nonZeroDivisors B)
    (hb : b ∈ nonZeroDivisors B) :
    Nonempty ((↥(Submodule.colon (Ideal.span {a}) {b}) ⧸
        Submodule.comap (Submodule.colon (Ideal.span {a}) {b}).subtype (Ideal.span {a})) ≃ₗ[B]
      (↥(Submodule.colon (Ideal.span {b}) {a}) ⧸
        Submodule.comap (Submodule.colon (Ideal.span {b}) {a}).subtype (Ideal.span {b}))) := by
  obtain ⟨e1⟩ := rankFormula_swap_aux (a := a) hb
  obtain ⟨e2⟩ := rankFormula_swap_aux (a := b) ha
  let e3 := LinearEquiv.ofEq _ _ (inf_comm (Ideal.span {a}) (Ideal.span {b}))
  refine ⟨e1.trans ((Submodule.Quotient.equiv _ _ e3 ?_).trans e2.symm)⟩
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨x, hx, hxy⟩
    have : (x : B) = y := congrArg Subtype.val hxy
    rw [← this, mul_comm]; exact hx
  · intro h
    refine ⟨⟨y, by rw [inf_comm]; exact hy⟩, by rw [mul_comm]; exact h, rfl⟩

end LargeCharacteristic.Mixed

end
