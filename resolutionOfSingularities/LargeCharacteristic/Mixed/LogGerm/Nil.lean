import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.LocalInvariant.RingEquivTransport
import LargeCharacteristic.LocalInvariant.RootIdeal
import LargeCharacteristic.LocalInvariant.CharSystem
import LargeCharacteristic.LocalInvariant.ImprovementSteps
import LargeCharacteristic.Invariant.Admissible
import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.Invariant.SepParamFinite
import LargeCharacteristic.Descent.LiftProjection
import LargeCharacteristic.Foundations.CoefficientFields

noncomputable section

universe u

open scoped ENNReal

open IsLocalRing Polynomial
open scoped TensorProduct

namespace LargeCharacteristic.Mixed

private theorem nil_eval_eq_zero_of_aeval {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] {L : Type*} [Field L] (j : K →+* L) (a : A) (p : K[X])
    (hp : aeval a p = 0) (θ : L)
    (hθ : eval₂ j θ (LinearMap.charpoly (Algebra.lmul K A a)) = 0) :
    eval₂ j θ p = 0 := by
  let : Algebra K L := j.toAlgebra
  set f : Module.End L (L ⊗[K] A) := (Algebra.lmul K A a).baseChange L with hf
  have hroot : f.charpoly.IsRoot θ := by
    rw [hf, LinearMap.charpoly_baseChange, Polynomial.IsRoot, Polynomial.eval_map,
      RingHom.algebraMap_toAlgebra]
    exact hθ
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly f θ).2 hroot).exists_hasEigenvector
  have h1 := Module.End.aeval_apply_of_hasEigenvector (p := p.map (algebraMap K L)) hv
  have h2 : aeval f (p.map (algebraMap K L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have h3 : f = Module.End.baseChangeHom K L A (Algebra.lmul K A a) := rfl
    rw [h3, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, hp, map_zero, map_zero]
  rw [h2, LinearMap.zero_apply, Polynomial.eval_map, RingHom.algebraMap_toAlgebra] at h1
  exact (smul_eq_zero.mp h1.symm).resolve_right hv.2

private theorem nil_charpoly_roots_of_surjective {R E F : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [CommRing F] [Algebra R E] [Algebra R F] [Module.Finite R E] [Module.Finite R F]
    (π : E →ₐ[R] F) (hπ : Function.Surjective π) (hker : RingHom.ker π ≤ nilradical E)
    {L : Type*} [Field L] (j : FractionRing R →+* L) (z : E) (θ : L) :
    Polynomial.eval₂ j θ (genericCharpoly R E z) = 0 ↔
      Polynomial.eval₂ j θ (genericCharpoly R F (π z)) = 0 := by
  classical
  let K := FractionRing R
  let πK : K ⊗[R] E →ₐ[K] K ⊗[R] F := Algebra.TensorProduct.map (AlgHom.id K K) π
  let I : Ideal E := RingHom.ker π
  let f : I.restrictScalars R →ₗ[R] E := (I.restrictScalars R).subtype
  let g : E →ₗ[R] F := π.toLinearMap
  have hfg : Function.Exact f g := by
    intro y
    simp only [g, f, AlgHom.toLinearMap_apply, Set.mem_range, Submodule.subtype_apply]
    exact ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨y', hy'⟩ => hy' ▸ y'.2⟩
  have hex := lTensor_exact K hfg hπ
  have hπK : ∀ y, πK y = LinearMap.lTensor K g y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul k e => simp [πK, g]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hnil : ∀ y, πK y = 0 → IsNilpotent y := by
    intro y hy
    rw [hπK] at hy
    obtain ⟨y', rfl⟩ := (hex y).1 hy
    clear hy
    rw [← mem_nilradical]
    induction y' using TensorProduct.induction_on with
    | zero => simp
    | tmul k i =>
      rw [LinearMap.lTensor_tmul, mem_nilradical]
      obtain ⟨n, hn⟩ := hker i.2
      refine ⟨n, ?_⟩
      rw [Algebra.TensorProduct.tmul_pow]
      simp only [f, Submodule.subtype_apply]
      rw [show ((i : E) ^ n) = 0 from hn, TensorProduct.tmul_zero]
    | add y₁ y₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  have hπa : πK ((1 : K) ⊗ₜ[R] z) = (1 : K) ⊗ₜ[R] (π z) := by
    simp [πK]
  have hA := aeval_genericCharpoly (R := R) (E := E) z
  have hB := aeval_genericCharpoly (R := R) (E := F) (π z)
  constructor
  · intro h
    obtain ⟨k, hk⟩ := hnil (aeval ((1 : K) ⊗ₜ[R] z) (genericCharpoly R F (π z)))
      (by rw [← Polynomial.aeval_algHom_apply, hπa, hB])
    have h' := nil_eval_eq_zero_of_aeval j ((1 : K) ⊗ₜ[R] z)
      (genericCharpoly R F (π z) ^ k) (by rw [map_pow]; exact hk) θ h
    rw [Polynomial.eval₂_pow] at h'
    exact (pow_eq_zero_iff'.mp h').1
  · intro h
    exact nil_eval_eq_zero_of_aeval j ((1 : K) ⊗ₜ[R] (π z))
      (genericCharpoly R E z) (by rw [← hπa, Polynomial.aeval_algHom_apply, hA, map_zero]) θ h

theorem nil_charpoly_quotient_roots {R E : Type*} [CommRing R] [IsDomain R] [CommRing E]
    [Algebra R E] [Module.Finite R E] (I : Ideal E) (hI : I ≤ nilradical E)
    [Module.Finite R (E ⧸ I)] {L : Type*} [Field L] (j : FractionRing R →+* L) (z : E) (θ : L) :
    Polynomial.eval₂ j θ (genericCharpoly R E z) = 0 ↔
      Polynomial.eval₂ j θ (genericCharpoly R (E ⧸ I) (Ideal.Quotient.mk I z)) = 0 :=
  nil_charpoly_roots_of_surjective (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ_surjective R I)
    (fun a ha => hI (by
      rwa [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at ha)) j z θ

private def nilCharpoly {A D : Type*} [CommRing A] [IsDomain A] [CommRing D] (φ : A →+* D)
    (x : D) : Polynomial (FractionRing A) := by
  classical
  let := φ.toAlgebra
  exact if h : Module.Finite A D then (haveI := h; genericCharpoly A D x) else 1

private theorem nil_projectionCharpoly_eq {D : Type*} [CommRing D] [IsLocalRing D] {n : ℕ}
    (φ : MvPowerSeries (Fin n) (ResidueField D) →+* D) (x : D) :
    projectionCharpoly D φ x = nilCharpoly φ x :=
  rfl

private theorem nil_roots {A E R : Type*} [CommRing A] [IsDomain A] [CommRing E] [CommRing R]
    (ψ : A →+* E) (hψ : ψ.Finite) (π : E →+* R) (hπ : Function.Surjective π)
    (hker : RingHom.ker π ≤ nilradical E) {L : Type*} [Field L] (j : FractionRing A →+* L)
    (x : E) (θ : L) :
    eval₂ j θ (nilCharpoly ψ x) = 0 ↔ eval₂ j θ (nilCharpoly (π.comp ψ) (π x)) = 0 := by
  classical
  let := ψ.toAlgebra
  let : Algebra A R := (π.comp ψ).toAlgebra
  have hE : Module.Finite A E := hψ
  have hfin : (π.comp ψ).Finite := (RingHom.Finite.of_surjective π hπ).comp hψ
  have hR : Module.Finite A R := hfin
  let πA : E →ₐ[A] R := { π with commutes' := fun _ => rfl }
  have h1 : nilCharpoly ψ x = genericCharpoly A E x := by
    unfold nilCharpoly
    exact dif_pos hE
  have h2 : nilCharpoly (π.comp ψ) (π x) = genericCharpoly A R (πA x) := by
    unfold nilCharpoly
    exact dif_pos hR
  rw [h1, h2]
  exact nil_charpoly_roots_of_surjective πA hπ (fun a ha => hker ha) j x θ

private theorem nil_charpoly_transport {A A' D : Type*} [CommRing A] [IsDomain A] [CommRing A']
    [IsDomain A'] [CommRing D] (s : A ≃+* A') (ψ : A' →+* D) (hψ : ψ.Finite) (x : D)
    (f : Polynomial A) (hf : f.map (algebraMap A (FractionRing A)) = nilCharpoly (ψ.comp s.toRingHom) x) :
    (f.map s.toRingHom).map (algebraMap A' (FractionRing A')) = nilCharpoly ψ x := by
  classical
  let : Algebra A A' := s.toRingHom.toAlgebra
  let : Algebra A D := (ψ.comp s.toRingHom).toAlgebra
  let : Algebra A' D := ψ.toAlgebra
  have : IsScalarTower A A' D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hD' : Module.Finite A' D := hψ
  have hD : Module.Finite A D :=
    (hψ.comp (RingHom.Finite.of_surjective _ s.surjective) : (ψ.comp s.toRingHom).Finite)
  let β : D ≃ₐ[A] D := { RingEquiv.refl D with commutes' := fun _ => rfl }
  have hb : Function.Bijective (algebraMap A A') := s.bijective
  have key := ClassDDTransport.genericCharpoly_eq_of_bijective hb β x
  have hfrac : (algebraMap A' (FractionRing A')).comp s.toRingHom =
      (ClassDDTransport.fracMap hb.1).comp (algebraMap A (FractionRing A)) :=
    RingHom.ext fun a => (ClassDDTransport.fracMap_algebraMap hb.1 a).symm
  have h1 : nilCharpoly ψ x = genericCharpoly A' D x := by
    unfold nilCharpoly
    exact dif_pos hD'
  have h2 : nilCharpoly (ψ.comp s.toRingHom) x = genericCharpoly A D x := by
    unfold nilCharpoly
    exact dif_pos hD
  rw [Polynomial.map_map, hfrac, ← Polynomial.map_map, hf, h1, h2]
  exact key.symm

private theorem nil_mem_roots_iff {A : Type*} [CommRing A] [IsDomain A] {f : A[X]} (hf : f.Monic)
    {P : Polynomial (FractionRing A)} (hP : f.map (algebraMap A (FractionRing A)) = P)
    (θ : AlgebraicClosure (FractionRing A)) :
    θ ∈ (f.map (algebraMap A (AlgebraicClosure (FractionRing A)))).roots ↔
      eval₂ (algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))) θ P = 0 := by
  rw [Polynomial.mem_roots (hf.map _).ne_zero, IsRoot,
    IsScalarTower.algebraMap_eq A (FractionRing A) (AlgebraicClosure (FractionRing A)),
    ← Polynomial.map_map, hP, Polynomial.eval_map]

private theorem nil_admissible_map {k k' : Type*} [Field k] [Field k'] {n : ℕ} {ι : Type*}
    (r : k →+* k') (f : MonicSystem (MvPowerSeries (Fin n) k) ι) (w : Fin n → ℝ)
    (hw : ∀ s, 0 ≤ w s) (h : f.Admissible 0 (Centre.standard w hw)) :
    (f.map (MvPowerSeries.map r)).Admissible 0 (Centre.standard w hw) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun i l hl1 hl2 => ?_⟩
  have h3 := h2 i l hl1 hl2
  simp only [Pi.zero_apply, Polynomial.taylor_zero] at h3 ⊢
  rw [MonicSystem.map_f, MonicSystem.map_deg, Polynomial.coeff_map]
  have h4 := Ideal.mem_map_of_mem (MvPowerSeries.map r) h3
  rw [ClassDDTransport.map_standard_ideal] at h4
  exact h4

private theorem nil_admissible_comap {k k' : Type*} [Field k] [Field k'] {n : ℕ} {ι : Type*}
    (r : k ≃+* k') (f : MonicSystem (MvPowerSeries (Fin n) k) ι) (w : Fin n → ℝ)
    (hw : ∀ s, 0 ≤ w s)
    (h : (f.map (MvPowerSeries.map (r : k →+* k'))).Admissible 0 (Centre.standard w hw)) :
    f.Admissible 0 (Centre.standard w hw) := by
  obtain ⟨h1, h2⟩ := nil_admissible_map (r.symm : k' →+* k) _ w hw h
  refine ⟨h1, fun i l hl1 hl2 => ?_⟩
  have h3 := h2 i l hl1 (by simpa [MonicSystem.map_deg] using hl2)
  simp only [Pi.zero_apply, Polynomial.taylor_zero, MonicSystem.map_f, MonicSystem.map_deg,
    Polynomial.map_map] at h3 ⊢
  have hid : (MvPowerSeries.map (σ := Fin n) (r.symm : k' →+* k)).comp
      (MvPowerSeries.map (σ := Fin n) (r : k →+* k')) =
      RingHom.id _ := by
    ext g c
    simp
  rwa [hid, Polynomial.map_id] at h3

private theorem nil_admissible_of_roots {σ κ ι : Type*} [Fintype σ] [Field κ]
    {P Q : MonicSystem (MvPowerSeries σ κ) ι}
    (h : ∀ i, ∀ θ ∈ ((P.f i).map (algebraMap (MvPowerSeries σ κ)
        (AlgebraicClosure (FractionRing (MvPowerSeries σ κ))))).roots,
      θ ∈ ((Q.f i).map (algebraMap (MvPowerSeries σ κ)
        (AlgebraicClosure (FractionRing (MvPowerSeries σ κ))))).roots)
    {c : ι → MvPowerSeries σ κ} {C : Centre σ κ} (hQ : Q.Admissible c C) : P.Admissible c C := by
  have hν : ∀ (g : MvPowerSeries σ κ) (a : ℝ), 0 ≤ a → (g ∈ C.ideal a ↔ (a : WithTop ℝ) ≤
      LocalInvariant.rootIdealValuation C (algebraMap (MvPowerSeries σ κ)
        (AlgebraicClosure (FractionRing (MvPowerSeries σ κ))) g)) :=
    fun g a _ => (LocalInvariant.rootIdealValuation_algebraMap C g a).symm
  rw [P.admissible_iff_roots c C hQ.1 _ hν]
  have hQ' := (Q.admissible_iff_roots c C hQ.1 _ hν).1 hQ
  exact fun i θ hθ => hQ' i θ (h i θ hθ)

section Reduced

variable {E : Type u} [CommRing E] [IsLocalRing E] [IsLocalRing (E ⧸ nilradical E)]

private instance nil_isLocalHom_mk : IsLocalHom (Ideal.Quotient.mk (nilradical E)) :=
  IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective

private theorem nil_ker_le : RingHom.ker (Ideal.Quotient.mk (nilradical E)) ≤ nilradical E := by
  intro a ha
  rwa [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] at ha

private def nilResidueEquiv : ResidueField E ≃+* ResidueField (E ⧸ nilradical E) :=
  RingEquiv.ofBijective (ResidueField.map (Ideal.Quotient.mk (nilradical E)))
    ⟨(ResidueField.map (Ideal.Quotient.mk (nilradical E))).injective, fun c => by
      obtain ⟨r, rfl⟩ := residue_surjective c
      obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨residue E e, ResidueField.map_residue _ e⟩⟩

private theorem nilResidueEquiv_residue (e : E) :
    nilResidueEquiv (residue E e) = residue (E ⧸ nilradical E) (Ideal.Quotient.mk _ e) :=
  ResidueField.map_residue _ e

private def nilSeriesEquiv (n : ℕ) :
    MvPowerSeries (Fin n) (ResidueField E) ≃+*
      MvPowerSeries (Fin n) (ResidueField (E ⧸ nilradical E)) where
  toFun := MvPowerSeries.map (nilResidueEquiv (E := E) : ResidueField E →+* _)
  invFun := MvPowerSeries.map ((nilResidueEquiv (E := E)).symm : _ →+* ResidueField E)
  left_inv f := by
    ext c
    simp
  right_inv f := by
    ext c
    simp
  map_mul' := map_mul _
  map_add' := map_add _

private theorem nilSeriesEquiv_toRingHom (n : ℕ) : (nilSeriesEquiv (E := E) n).toRingHom =
    MvPowerSeries.map (nilResidueEquiv (E := E) : ResidueField E →+* _) :=
  rfl

private theorem nilSeriesEquiv_symm_C (n : ℕ) (c : ResidueField (E ⧸ nilradical E)) :
    (nilSeriesEquiv (E := E) n).symm (MvPowerSeries.C c) =
      MvPowerSeries.C ((nilResidueEquiv (E := E)).symm c) := by
  show MvPowerSeries.map ((nilResidueEquiv (E := E)).symm : _ →+* ResidueField E)
    (MvPowerSeries.C c) = _
  exact MvPowerSeries.map_C _ c

private theorem nilSeriesEquiv_X (n : ℕ) (i : Fin n) :
    nilSeriesEquiv (E := E) n (MvPowerSeries.X i) = MvPowerSeries.X i := by
  show MvPowerSeries.map
    (nilResidueEquiv (E := E) : ResidueField E →+* ResidueField (E ⧸ nilradical E)) (MvPowerSeries.X i) = _
  exact MvPowerSeries.map_X _ i

private theorem nilSeriesEquiv_C (n : ℕ) (c : ResidueField E) :
    nilSeriesEquiv (E := E) n (MvPowerSeries.C c) = MvPowerSeries.C (nilResidueEquiv c) := by
  show MvPowerSeries.map
    (nilResidueEquiv (E := E) : ResidueField E →+* ResidueField (E ⧸ nilradical E)) (MvPowerSeries.C c) = _
  exact MvPowerSeries.map_C _ c

private def nilReduceProj {n : ℕ} (φ : MvPowerSeries (Fin n) (ResidueField E) →+* E) :
    MvPowerSeries (Fin n) (ResidueField (E ⧸ nilradical E)) →+* E ⧸ nilradical E :=
  (Ideal.Quotient.mk (nilradical E)).comp (φ.comp (nilSeriesEquiv n).symm.toRingHom)

private theorem nilReduceProj_apply {n : ℕ} (φ : MvPowerSeries (Fin n) (ResidueField E) →+* E)
    (a : MvPowerSeries (Fin n) (ResidueField (E ⧸ nilradical E))) :
    nilReduceProj φ a = Ideal.Quotient.mk (nilradical E) (φ ((nilSeriesEquiv n).symm a)) :=
  rfl

private theorem nil_isProjection_reduce {n : ℕ} {φ : MvPowerSeries (Fin n) (ResidueField E) →+* E}
    (hφ : IsProjection E φ) : IsProjection (E ⧸ nilradical E) (nilReduceProj φ) where
  injective := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [nilReduceProj_apply, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at ha
    obtain ⟨k, hk⟩ := ha
    rw [← map_pow] at hk
    have h0 := hφ.injective (hk.trans (map_zero φ).symm)
    have h1 : (nilSeriesEquiv (E := E) n).symm a = 0 := IsNilpotent.eq_zero ⟨k, h0⟩
    exact (nilSeriesEquiv (E := E) n).symm.injective (h1.trans (map_zero _).symm)
  isLocalHom := ⟨fun a ha => by
    have := hφ.isLocalHom
    rw [nilReduceProj_apply] at ha
    have h2 := isUnit_of_map_unit φ _ (isUnit_of_map_unit (Ideal.Quotient.mk (nilradical E)) _ ha)
    have h3 := h2.map (nilSeriesEquiv (E := E) n)
    rwa [RingEquiv.apply_symm_apply] at h3⟩
  residue_apply_C := fun c => by
    rw [nilReduceProj_apply, nilSeriesEquiv_symm_C, ← nilResidueEquiv_residue, hφ.residue_apply_C,
      RingEquiv.apply_symm_apply]
  finite := (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp
    (hφ.finite.comp (RingHom.Finite.of_surjective _ (nilSeriesEquiv n).symm.surjective))

private theorem nil_isTorsionFree_reduce {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField E) →+* E} (htf : IsTorsionFreeVia E φ) :
    IsTorsionFreeVia (E ⧸ nilradical E) (nilReduceProj φ) := by
  intro v d hvd
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective d
  rw [nilReduceProj_apply, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at hvd
  obtain ⟨k, hk⟩ := hvd
  rw [mul_pow, ← map_pow] at hk
  rcases htf _ _ hk with h | h
  · left
    have h1 : (nilSeriesEquiv (E := E) n).symm v = 0 := IsNilpotent.eq_zero ⟨k, h⟩
    exact (nilSeriesEquiv (E := E) n).symm.injective (h1.trans (map_zero _).symm)
  · right
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
    exact ⟨k, h⟩

private theorem nil_ne_top : nilradical E ≠ ⊤ := fun h =>
  (maximalIdeal.isMaximal E).ne_top (top_le_iff.1 (h ▸ nilradical_le_prime (maximalIdeal E)))

private theorem nil_isClassDD (hE : IsClassDD E) : IsClassDD (E ⧸ nilradical E) where
  isNoetherianRing := by
    have := hE.isNoetherianRing
    infer_instance
  isAdicComplete := by
    have := hE.isNoetherianRing
    have := hE.isAdicComplete
    exact sepFinite_quotient_isAdicComplete (nilradical E) nil_ne_top
  infinite_residueField := by
    have := hE.infinite_residueField
    exact Infinite.of_injective _ (nilResidueEquiv (E := E)).injective
  exists_projection := by
    obtain ⟨n, φ, hφ, htf⟩ := hE.exists_projection
    exact ⟨n, nilReduceProj φ, nil_isProjection_reduce hφ, nil_isTorsionFree_reduce htf⟩

private theorem nil_exists_reduce (F : WeightedProjection E) :
    ∃ F' : WeightedProjection (E ⧸ nilradical E), ∀ {N : ℕ} (g : Gauge N), g.psi F'.w = g.psi F.w := by
  classical
  let s := nilSeriesEquiv (E := E) F.n
  let mk := Ideal.Quotient.mk (nilradical E)
  let ψ : MvPowerSeries (Fin F.n) (ResidueField (E ⧸ nilradical E)) →+* E :=
    F.φ.comp s.symm.toRingHom
  have hψ : ψ.Finite :=
    F.isProjection.finite.comp (RingHom.Finite.of_surjective _ s.symm.surjective)
  have hψs : ψ.comp s.toRingHom = F.φ := RingHom.ext fun a => by simp [ψ]
  have hφ' := nil_isProjection_reduce F.isProjection
  obtain ⟨fR, hfR⟩ := LocalInvariant.exists_isCharacteristicSystem hφ' (fun i => mk (F.x i))
  have hsys : ∀ i, ((F.system.map s.toRingHom).f i).map (algebraMap _ (FractionRing _)) =
      nilCharpoly ψ (F.x i) := fun i => by
    rw [MonicSystem.map_f]
    apply nil_charpoly_transport s ψ hψ
    rw [hψs, ← nil_projectionCharpoly_eq]
    exact F.isCharacteristicSystem.map_eq i
  have hadm : (F.system.map s.toRingHom).Admissible 0 (Centre.standard F.w F.w_nonneg) := by
    rw [nilSeriesEquiv_toRingHom]
    exact nil_admissible_map _ F.system F.w F.w_nonneg F.admissible
  refine ⟨⟨F.n, nilReduceProj F.φ, hφ', F.w, F.w_nonneg, F.m, fun i => mk (F.x i), ?_, fR, hfR, ?_⟩,
    fun g => rfl⟩
  · intro y
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P, hP⟩ := F.surjective_eval e
    refine ⟨MvPolynomial.map s.toRingHom P, ?_⟩
    have h1 : (nilReduceProj F.φ).comp s.toRingHom = mk.comp F.φ :=
      RingHom.ext fun a => by
        show nilReduceProj F.φ (s a) = mk (F.φ a)
        rw [nilReduceProj_apply]
        exact congrArg (fun b => mk (F.φ b)) (s.symm_apply_apply a)
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, h1, ← hP, MvPolynomial.coe_eval₂Hom]
    exact (MvPolynomial.eval₂_comp_left _ _ _ _).symm
  · refine nil_admissible_of_roots (Q := F.system.map s.toRingHom) (fun i θ hθ => ?_) hadm
    rw [nil_mem_roots_iff (fR.monic i) (hfR.map_eq i), nil_projectionCharpoly_eq] at hθ
    rw [nil_mem_roots_iff ((F.system.map s.toRingHom).monic i) (hsys i)]
    exact (nil_roots ψ hψ mk Ideal.Quotient.mk_surjective nil_ker_le _ (F.x i) θ).2 hθ

private theorem nil_charP {A : Type*} [CommRing A] [Nontrivial A] {p : ℕ} (hp : p.Prime)
    (h : (p : A) = 0) : CharP A p := by
  rcases (Nat.dvd_prime hp).1 (ringChar.dvd h) with h2 | h2
  · exact absurd h2 CharP.ringChar_ne_one
  · exact ringChar.of_eq h2

private theorem nil_root_zero {A D : Type*} [CommRing A] [IsDomain A] [CommRing D] (φ : A →+* D)
    (hφ : φ.Finite) {L : Type*} [Field L] (j : FractionRing A →+* L) (θ : L)
    (h : eval₂ j θ (nilCharpoly φ 0) = 0) : θ = 0 := by
  classical
  let _ := φ.toAlgebra
  have hD : Module.Finite A D := hφ
  have h1 : nilCharpoly φ 0 = genericCharpoly A D 0 := by
    unfold nilCharpoly
    exact dif_pos hD
  rw [h1] at h
  have h2 := nil_eval_eq_zero_of_aeval j ((1 : FractionRing A) ⊗ₜ[A] (0 : D)) X
    (by rw [aeval_X, TensorProduct.tmul_zero]) θ h
  rwa [eval₂_X] at h2

private theorem nil_exists_lift {p : ℕ} (hp : p.Prime) (hpE : (p : E) = 0) (hE : IsClassDD E)
    (F' : WeightedProjection (E ⧸ nilradical E)) :
    ∃ F : WeightedProjection E, ∀ {N : ℕ} (g : Gauge N), g.psi F.w = g.psi F'.w := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hEN : IsNoetherianRing E := hE.isNoetherianRing
  have hEC : IsAdicComplete (maximalIdeal E) E := hE.isAdicComplete
  have hR := nil_isClassDD hE
  have hRN : IsNoetherianRing (E ⧸ nilradical E) := hR.isNoetherianRing
  have hRC : IsAdicComplete (maximalIdeal (E ⧸ nilradical E)) (E ⧸ nilradical E) :=
    hR.isAdicComplete
  let mk := Ideal.Quotient.mk (nilradical E)
  have hmk : ∀ a : E, mk a = Ideal.Quotient.mk (nilradical E) a := fun _ => rfl
  have hcE : CharP E p := nil_charP hp hpE
  have hcR : CharP (E ⧸ nilradical E) p := nil_charP hp (by rw [← map_natCast mk, hpE, map_zero])
  have hcκ : CharP (ResidueField E) p :=
    nil_charP hp (by rw [← map_natCast (residue E), hpE, map_zero])
  let n := F'.n
  let s := nilSeriesEquiv (E := E) F'.n

  let j : ResidueField E →+* E ⧸ nilradical E :=
    (F'.φ.comp MvPowerSeries.C).comp
      (nilResidueEquiv (E := E) : ResidueField E →+* ResidueField (E ⧸ nilradical E))
  have hj : ∀ c, residue (E ⧸ nilradical E) (j c) = nilResidueEquiv c := fun c =>
    F'.isProjection.residue_apply_C _
  obtain ⟨B, hB⟩ := exists_isPBasis (p := p) (ResidueField E)
  let b' : B → E := fun x => (Ideal.Quotient.mk_surjective (j x)).choose
  have hb'mk : ∀ x, mk (b' x) = j x := fun x => (Ideal.Quotient.mk_surjective (j x)).choose_spec
  have hb' : ∀ x : B, residue E (b' x) = x := fun x => by
    apply (nilResidueEquiv (E := E)).injective
    rw [nilResidueEquiv_residue, ← hmk, hb'mk, hj]
  obtain ⟨ι, ⟨hι, hιb⟩, -⟩ := coefficientField_existsUnique hB b' hb'
  have hιj : mk.comp ι = j := by
    refine eq_of_residue_comp_eq (D := E ⧸ nilradical E) hB (RingHom.ext fun c => ?_)
      (fun x => ?_)
    · show residue _ (mk (ι c)) = residue _ (j c)
      rw [hj, hmk, ← nilResidueEquiv_residue, hι]
    · show mk (ι x) = j x
      rw [hιb, hb'mk]

  have hXR : ∀ i, F'.φ (MvPowerSeries.X i) ∈ maximalIdeal (E ⧸ nilradical E) := fun i => by
    have := F'.isProjection.isLocalHom
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := isUnit_of_map_unit F'.φ _ hu
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X] at h1
    exact not_isUnit_zero h1
  let t : Fin F'.n → E := fun i => (Ideal.Quotient.mk_surjective (F'.φ (MvPowerSeries.X i))).choose
  have htmk : ∀ i, mk (t i) = F'.φ (MvPowerSeries.X i) := fun i =>
    (Ideal.Quotient.mk_surjective (F'.φ (MvPowerSeries.X i))).choose_spec
  have ht : ∀ i, t i ∈ maximalIdeal E := fun i => by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := hu.map mk
    rw [htmk] at h1
    exact (mem_maximalIdeal _).1 (hXR i) h1

  obtain ⟨n0, ψ0, hψ0, htf0⟩ := hE.exists_projection
  have d1 : ringKrullDim E = n0 := unmixed_ringKrullDim hψ0 htf0
  have d2 : ringKrullDim (E ⧸ nilradical E) = n0 :=
    unmixed_ringKrullDim (nil_isProjection_reduce hψ0) (nil_isTorsionFree_reduce htf0)
  have d3 : ringKrullDim (E ⧸ nilradical E) = F'.n :=
    unmixed_ringKrullDim F'.isProjection (unmixed_isTorsionFreeVia (nil_isProjection_reduce hψ0)
      (nil_isTorsionFree_reduce htf0) F'.isProjection)
  have hdim : ringKrullDim E = F'.n := d1.trans (d2.symm.trans d3)

  have hrad : maximalIdeal E ≤ (Ideal.span (Set.range t)).radical := by
    intro y hy
    have h1 : mk y ∈ maximalIdeal (E ⧸ nilradical E) := by
      rw [mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
      exact fun hu => hy (isUnit_of_map_unit mk _ hu)
    have h2 := LocalInvariant.improvement_maximalIdeal_le_radical F'.isProjection h1
    have hproj : projectionIdeal (E ⧸ nilradical E) F'.φ = (Ideal.span (Set.range t)).map mk := by
      have hf : (mk ∘ t) = fun i => F'.φ (MvPowerSeries.X i) := funext htmk
      rw [projectionIdeal, Ideal.map_span, ← Set.range_comp, hf]
    rw [hproj] at h2
    obtain ⟨k, hk⟩ := h2
    rw [← map_pow, Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective] at hk
    obtain ⟨z, hz, hzy⟩ := hk
    have h3 : y ^ k - z ∈ nilradical E := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hmk, ← hmk, hzy, sub_self]
    obtain ⟨l, hl⟩ := h3
    have h4 : y ^ k - z ∈ (Ideal.span (Set.range t)).radical :=
      ⟨l, hl ▸ (Ideal.span (Set.range t)).zero_mem⟩
    have h5 : y ^ k ∈ (Ideal.span (Set.range t)).radical := by
      have := Ideal.add_mem _ h4 (Ideal.le_radical hz)
      rwa [sub_add_cancel] at this
    exact Ideal.mem_radical_of_pow_mem h5
  obtain ⟨mm, xm, hxm⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (maximalIdeal E))
  have hspan : Ideal.span (Set.range xm ∪ Set.range t) = maximalIdeal E := by
    rw [Ideal.span_union]
    have hxm' : Ideal.span (Set.range xm) = maximalIdeal E := hxm
    rw [hxm']
    refine sup_eq_left.2 (Ideal.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact ht i
  have hnil : ∀ i, ∃ r : ℕ, xm i ^ r ∈ Ideal.span (Set.range t) := fun i =>
    hrad (hxm ▸ Submodule.subset_span ⟨i, rfl⟩ : xm i ∈ maximalIdeal E)
  obtain ⟨Φ, hΦC, hΦX, hΦ, -⟩ := Descent.liftProjection_exists_projection ι hι hdim t xm hspan hnil

  have hcomp : mk.comp Φ = F'.φ.comp s.toRingHom := by
    refine LocalInvariant.improvement_hom_ext (maximalIdeal (E ⧸ nilradical E)) _ _
      (RingHom.ext fun c => ?_) (fun i => ?_) (fun i => ?_)
    · show mk (Φ (MvPowerSeries.C c)) = F'.φ (s (MvPowerSeries.C c))
      rw [nilSeriesEquiv_C, show Φ (MvPowerSeries.C c) = ι c from RingHom.congr_fun hΦC c,
        show mk (ι c) = j c from RingHom.congr_fun hιj c]
      rfl
    · show mk (Φ (MvPowerSeries.X i)) = F'.φ (s (MvPowerSeries.X i))
      rw [hΦX, nilSeriesEquiv_X, htmk]
    · show mk (Φ (MvPowerSeries.X i)) ∈ _
      rw [hΦX, htmk]
      exact hXR i
  have hcomp' : ∀ b, mk (Φ b) = F'.φ (s b) := fun b => RingHom.congr_fun hcomp b

  let _ : Algebra (MvPowerSeries (Fin F'.n) (ResidueField E)) E := Φ.toAlgebra
  have hΦfin : Module.Finite (MvPowerSeries (Fin F'.n) (ResidueField E)) E := hΦ.finite
  have hnoeth : IsNoetherian (MvPowerSeries (Fin F'.n) (ResidueField E)) E := inferInstance
  obtain ⟨r, y, hy⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian
      ((nilradical E).restrictScalars (MvPowerSeries (Fin F'.n) (ResidueField E))))
  have hyN : ∀ k, y k ∈ nilradical E := fun k => by
    have h1 : y k ∈ (nilradical E).restrictScalars (MvPowerSeries (Fin F'.n) (ResidueField E)) :=
      hy ▸ Submodule.subset_span ⟨k, rfl⟩
    exact h1
  let xl : Fin F'.m → E := fun i => (Ideal.Quotient.mk_surjective (F'.x i)).choose
  have hxl : ∀ i, mk (xl i) = F'.x i := fun i =>
    (Ideal.Quotient.mk_surjective (F'.x i)).choose_spec
  let xE : Fin (F'.m + r) → E := Fin.append xl y
  have hxE_l : ∀ i, mk (xE (Fin.castAdd r i)) = F'.x i := fun i => by
    simp only [xE, Fin.append_left]
    exact hxl i
  have hxE_r : ∀ k, mk (xE (Fin.natAdd F'.m k)) = 0 := fun k => by
    simp only [xE, Fin.append_right]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hyN k)
  have hsurj : Function.Surjective (MvPolynomial.eval₂Hom Φ xE) := by
    intro e
    obtain ⟨P', hP'⟩ := F'.surjective_eval (mk e)
    let P0 : MvPolynomial (Fin (F'.m + r)) (MvPowerSeries (Fin F'.n) (ResidueField E)) :=
      MvPolynomial.rename (Fin.castAdd r) (MvPolynomial.map s.symm.toRingHom P')
    have h2 : (mk.comp Φ).comp s.symm.toRingHom = F'.φ := RingHom.ext fun a => by
      show mk (Φ (s.symm a)) = F'.φ a
      rw [hcomp', RingEquiv.apply_symm_apply]
    have h3 : (⇑mk ∘ xE) ∘ Fin.castAdd r = F'.x := funext hxE_l
    have h1 : mk (MvPolynomial.eval₂Hom Φ xE P0) = mk e := by
      rw [← hP', MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map, h2, h3]
    have hdiff : e - MvPolynomial.eval₂Hom Φ xE P0 ∈
        (nilradical E).restrictScalars (MvPowerSeries (Fin F'.n) (ResidueField E)) := by
      show _ ∈ nilradical E
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hmk, ← hmk, h1, sub_self]
    rw [← hy, Submodule.mem_span_range_iff_exists_fun] at hdiff
    obtain ⟨c, hc⟩ := hdiff
    have hc' : ∑ k, Φ (c k) * y k = e - MvPolynomial.eval₂Hom Φ xE P0 := by
      rw [← hc]
      exact Finset.sum_congr rfl fun k _ => (Algebra.smul_def (c k) (y k)).symm
    refine ⟨P0 + ∑ k, MvPolynomial.C (c k) * MvPolynomial.X (Fin.natAdd F'.m k), ?_⟩
    rw [map_add, map_sum]
    simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    have h4 : ∀ k, xE (Fin.natAdd F'.m k) = y k := fun k => Fin.append_right _ _ _
    simp only [h4]
    rw [hc']
    ring

  obtain ⟨fE, hfE⟩ := LocalInvariant.exists_isCharacteristicSystem hΦ xE
  let ψ : MvPowerSeries (Fin F'.n) (ResidueField (E ⧸ nilradical E)) →+* E :=
    Φ.comp s.symm.toRingHom
  have hψ : ψ.Finite := hΦ.finite.comp (RingHom.Finite.of_surjective _ s.symm.surjective)
  have hψs : ψ.comp s.toRingHom = Φ := RingHom.ext fun a => by simp [ψ]
  have hmkψ : mk.comp ψ = F'.φ := RingHom.ext fun a => by
    show mk (Φ (s.symm a)) = F'.φ a
    rw [hcomp', RingEquiv.apply_symm_apply]
  have hsys : ∀ i, ((fE.map s.toRingHom).f i).map (algebraMap _ (FractionRing _)) =
      nilCharpoly ψ (xE i) := fun i => by
    rw [MonicSystem.map_f]
    apply nil_charpoly_transport s ψ hψ
    rw [hψs, ← nil_projectionCharpoly_eq]
    exact hfE.map_eq i
  have hν : ∀ (g : MvPowerSeries (Fin F'.n) (ResidueField (E ⧸ nilradical E))) (a : ℝ), 0 ≤ a →
      (g ∈ (Centre.standard F'.w F'.w_nonneg).ideal a ↔ (a : WithTop ℝ) ≤
        LocalInvariant.rootIdealValuation (Centre.standard F'.w F'.w_nonneg)
          (algebraMap _ (AlgebraicClosure (FractionRing _)) g)) :=
    fun g a _ => (LocalInvariant.rootIdealValuation_algebraMap _ g a).symm
  have hF' := (F'.system.admissible_iff_roots 0 _ F'.admissible.1 _ hν).1 F'.admissible
  have hadm' : (fE.map s.toRingHom).Admissible 0 (Centre.standard F'.w F'.w_nonneg) := by
    rw [(fE.map s.toRingHom).admissible_iff_roots 0 _ F'.admissible.1 _ hν]
    intro i θ hθ
    rw [nil_mem_roots_iff ((fE.map s.toRingHom).monic i) (hsys i),
      nil_roots ψ hψ mk Ideal.Quotient.mk_surjective nil_ker_le _ (xE i) θ, hmkψ] at hθ
    revert hθ
    refine Fin.addCases (fun i hθ => ?_) (fun k hθ => ?_) i
    · rw [hxE_l] at hθ
      exact hF' i θ (by
        rw [nil_mem_roots_iff (F'.system.monic i) (F'.isCharacteristicSystem.map_eq i),
          nil_projectionCharpoly_eq]
        exact hθ)
    · rw [hxE_r] at hθ
      rw [nil_root_zero F'.φ F'.isProjection.finite _ θ hθ]
      simp
  rw [nilSeriesEquiv_toRingHom] at hadm'
  have hadm : fE.Admissible 0 (Centre.standard F'.w F'.w_nonneg) :=
    nil_admissible_comap (nilResidueEquiv (E := E)) fE F'.w F'.w_nonneg hadm'
  exact ⟨⟨F'.n, Φ, hΦ, F'.w, F'.w_nonneg, F'.m + r, xE, hsurj, fE, hfE, hadm⟩, fun g => rfl⟩

end Reduced

theorem logNil_inv {E : Type u} [CommRing E] [IsLocalRing E] {p : ℕ} (hp : p.Prime)
    (hpE : (p : E) = 0) (hE : IsClassDD E) [IsLocalRing (E ⧸ nilradical E)] {N : ℕ}
    (g : Gauge N) :
    IsClassDD (E ⧸ nilradical E) ∧ ClassDD.inv (E ⧸ nilradical E) g = ClassDD.inv E g := by
  refine ⟨nil_isClassDD hE, le_antisymm ?_ ?_⟩
  · refine le_iInf fun F => ?_
    obtain ⟨F', hF'⟩ := nil_exists_reduce F
    exact iInf_le_of_le F' (by rw [hF' g])
  · refine le_iInf fun F' => ?_
    obtain ⟨F, hF⟩ := nil_exists_lift hp hpE hE F'
    exact iInf_le_of_le F (by rw [hF g])

end LargeCharacteristic.Mixed

end
