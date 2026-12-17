import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.Foundations.FiniteAlgebraRank

noncomputable section

namespace LargeCharacteristic

namespace ClassDDTransport

open IsLocalRing
open scoped TensorProduct ENNReal

section Generic

variable {R R' E E' : Type*} [CommRing R] [CommRing R'] [CommRing E] [CommRing E']
  [Algebra R R'] [Algebra R E] [Algebra R' E'] [Algebra R E'] [IsScalarTower R R' E']

def baseChangeEquiv (h : Function.Bijective (algebraMap R R')) (β : E ≃ₐ[R] E') :
    R' ⊗[R] E ≃ₐ[R'] E' := by
  let Ψ : R' ⊗[R] E →ₐ[R'] E' :=
    Algebra.TensorProduct.lift (Algebra.ofId R' E') (β : E →ₐ[R] E') fun _ _ => Commute.all _ _
  have hΨ : ∀ r' x, Ψ (r' ⊗ₜ[R] x) = algebraMap R' E' r' * β x := fun r' x => by
    simp only [Ψ, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
    rfl
  refine AlgEquiv.ofBijective Ψ ⟨?_, fun y => ⟨1 ⊗ₜ[R] β.symm y, by rw [hΨ]; simp⟩⟩
  let inv : E' →+ R' ⊗[R] E :=
    { toFun := fun y => 1 ⊗ₜ[R] β.symm y
      map_zero' := by simp
      map_add' := fun a b => by simp [TensorProduct.tmul_add] }
  have hleft : ∀ z, inv (Ψ z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r' x =>
      show 1 ⊗ₜ[R] β.symm (Ψ (r' ⊗ₜ[R] x)) = r' ⊗ₜ[R] x
      obtain ⟨s, rfl⟩ := h.2 r'
      rw [hΨ, map_mul, AlgEquiv.symm_apply_apply, ← IsScalarTower.algebraMap_apply,
        AlgEquiv.commutes, ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one]
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  exact Function.LeftInverse.injective hleft

theorem baseChangeEquiv_tmul (h : Function.Bijective (algebraMap R R')) (β : E ≃ₐ[R] E')
    (x : E) : baseChangeEquiv h β ((1 : R') ⊗ₜ[R] x) = β x := by
  unfold baseChangeEquiv
  erw [AlgEquiv.ofBijective_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

theorem genericCharpoly_algEquiv {S A B : Type*} [CommRing S] [IsDomain S] [CommRing A]
    [CommRing B] [Algebra S A] [Algebra S B] [Module.Finite S A] [Module.Finite S B]
    (σ : A ≃ₐ[S] B) (x : A) : genericCharpoly S B (σ x) = genericCharpoly S A x := by
  unfold genericCharpoly
  let L : FractionRing S ⊗[S] A ≃ₐ[FractionRing S] FractionRing S ⊗[S] B :=
    Algebra.TensorProduct.congr AlgEquiv.refl σ
  have hc : L.toLinearEquiv.conj (Algebra.lmul (FractionRing S) (FractionRing S ⊗[S] A)
      ((1 : FractionRing S) ⊗ₜ[S] x)) =
      Algebra.lmul (FractionRing S) (FractionRing S ⊗[S] B) ((1 : FractionRing S) ⊗ₜ[S] σ x) := by
    refine LinearMap.ext fun z => ?_
    rw [LinearEquiv.conj_apply_apply]
    show L (((1 : FractionRing S) ⊗ₜ[S] x) * L.symm z) = ((1 : FractionRing S) ⊗ₜ[S] σ x) * z
    rw [map_mul, AlgEquiv.apply_symm_apply]
    congr 1
  rw [← hc, LinearEquiv.charpoly_conj]

def fracMap [IsDomain R] [IsDomain R'] (h : Function.Injective (algebraMap R R')) :
    FractionRing R →+* FractionRing R' :=
  IsFractionRing.lift (A := R) (K := FractionRing R)
    (g := (algebraMap R' (FractionRing R')).comp (algebraMap R R'))
    ((IsFractionRing.injective R' (FractionRing R')).comp h)

theorem fracMap_algebraMap [IsDomain R] [IsDomain R'] (h : Function.Injective (algebraMap R R'))
    (r : R) : fracMap h (algebraMap R (FractionRing R) r) =
      algebraMap R' (FractionRing R') (algebraMap R R' r) :=
  IsFractionRing.lift_algebraMap _ _

theorem genericRank_eq_of_bijective [IsDomain R] [IsDomain R']
    (h : Function.Bijective (algebraMap R R')) (β : E ≃ₐ[R] E') [Module.Finite R E] :
    genericRank R' E' = genericRank R E := by
  rw [← genericRank_baseChange h.1, finiteAlgebraRank_genericRank_eq_finrank,
    finiteAlgebraRank_genericRank_eq_finrank]
  exact ((baseChangeEquiv h β).toLinearEquiv.finrank_eq).symm

theorem genericCharpoly_eq_of_bijective [IsDomain R] [IsDomain R']
    (h : Function.Bijective (algebraMap R R')) (β : E ≃ₐ[R] E') [Module.Finite R E]
    [Module.Finite R' E'] (x : E) :
    genericCharpoly R' E' (β x) = (genericCharpoly R E x).map (fracMap h.1) := by
  rw [← baseChangeEquiv_tmul h β x, genericCharpoly_algEquiv, genericCharpoly_baseChange h.1]
  rfl

end Generic

section Transport

variable {D D' : Type*} [CommRing D] [IsLocalRing D] [CommRing D'] [IsLocalRing D'] (E : D ≃+* D')

def seriesEquiv (n : ℕ) :
    MvPowerSeries (Fin n) (ResidueField D) ≃+* MvPowerSeries (Fin n) (ResidueField D') where
  toFun := MvPowerSeries.map (ResidueField.mapEquiv E : ResidueField D →+* ResidueField D')
  invFun := MvPowerSeries.map ((ResidueField.mapEquiv E).symm : ResidueField D' →+* ResidueField D)
  left_inv f := by
    ext c
    simp [MvPowerSeries.coeff_map]
  right_inv f := by
    ext c
    simp [MvPowerSeries.coeff_map]
  map_mul' := map_mul _
  map_add' := map_add _

theorem seriesEquiv_apply (n : ℕ) (f : MvPowerSeries (Fin n) (ResidueField D)) :
    seriesEquiv E n f =
      MvPowerSeries.map (ResidueField.mapEquiv E : ResidueField D →+* ResidueField D') f :=
  rfl

theorem seriesEquiv_symm_apply (n : ℕ) (f : MvPowerSeries (Fin n) (ResidueField D')) :
    (seriesEquiv E n).symm f =
      MvPowerSeries.map ((ResidueField.mapEquiv E).symm : ResidueField D' →+* ResidueField D) f :=
  rfl

def transportProj {n : ℕ} (φ : MvPowerSeries (Fin n) (ResidueField D) →+* D) :
    MvPowerSeries (Fin n) (ResidueField D') →+* D' :=
  (E : D →+* D').comp (φ.comp ((seriesEquiv E n).symm : _ →+* _))

theorem transportProj_apply_seriesEquiv {n : ℕ} (φ : MvPowerSeries (Fin n) (ResidueField D) →+* D)
    (f : MvPowerSeries (Fin n) (ResidueField D)) :
    transportProj E φ (seriesEquiv E n f) = E (φ f) := by
  simp [transportProj]

theorem isProjection_transport {n : ℕ} {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D}
    (hφ : IsProjection D φ) : IsProjection D' (transportProj E φ) where
  injective := E.injective.comp (hφ.injective.comp (seriesEquiv E n).symm.injective)
  isLocalHom := by
    have := hφ.isLocalHom
    unfold transportProj
    infer_instance
  residue_apply_C := fun c => by
    simp only [transportProj, RingHom.comp_apply, RingHom.coe_coe, seriesEquiv_symm_apply,
      MvPowerSeries.map_C]
    have key : ∀ y : D, residue D' (E y) = ResidueField.mapEquiv E (residue D y) := fun y =>
      (ResidueField.map_residue (E : D →+* D') y).symm
    rw [key, hφ.residue_apply_C]
    exact (ResidueField.mapEquiv E).apply_symm_apply c
  finite := by
    unfold transportProj
    exact (RingHom.Finite.of_surjective _ E.surjective).comp
      (hφ.finite.comp (RingHom.Finite.of_surjective _ (seriesEquiv E n).symm.surjective))

end Transport

section Transport2

variable {D D' : Type*} [CommRing D] [IsLocalRing D] [CommRing D'] [IsLocalRing D'] (E : D ≃+* D')

def seriesFracMap (n : ℕ) : FractionRing (MvPowerSeries (Fin n) (ResidueField D)) →+*
    FractionRing (MvPowerSeries (Fin n) (ResidueField D')) :=
  haveI : IsDomain (MvPowerSeries (Fin n) (ResidueField D)) := NoZeroDivisors.to_isDomain _
  haveI : IsDomain (MvPowerSeries (Fin n) (ResidueField D')) := NoZeroDivisors.to_isDomain _
  IsFractionRing.lift (A := MvPowerSeries (Fin n) (ResidueField D)) (K := FractionRing _)
    (g := (algebraMap _ (FractionRing (MvPowerSeries (Fin n) (ResidueField D')))).comp
      (seriesEquiv E n).toRingHom)
    (fun _ _ h => (seriesEquiv E n).injective
      (IsFractionRing.injective _ (FractionRing (MvPowerSeries (Fin n) (ResidueField D'))) h))

theorem seriesFracMap_comp_algebraMap (n : ℕ) :
    (seriesFracMap E n).comp
        (algebraMap (MvPowerSeries (Fin n) (ResidueField D))
          (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) =
      (algebraMap (MvPowerSeries (Fin n) (ResidueField D'))
          (FractionRing (MvPowerSeries (Fin n) (ResidueField D')))).comp
        (seriesEquiv E n).toRingHom := by
  have : IsDomain (MvPowerSeries (Fin n) (ResidueField D)) := NoZeroDivisors.to_isDomain _
  have : IsDomain (MvPowerSeries (Fin n) (ResidueField D')) := NoZeroDivisors.to_isDomain _
  refine RingHom.ext fun a => ?_
  simp only [RingHom.comp_apply, seriesFracMap]
  exact IsFractionRing.lift_algebraMap _ _

theorem projectionRank_transport {n : ℕ} {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D}
    (hφ : IsProjection D φ) : projectionRank D' (transportProj E φ) = projectionRank D φ := by
  have : IsDomain (MvPowerSeries (Fin n) (ResidueField D)) := NoZeroDivisors.to_isDomain _
  have : IsDomain (MvPowerSeries (Fin n) (ResidueField D')) := NoZeroDivisors.to_isDomain _
  let : Algebra (MvPowerSeries (Fin n) (ResidueField D)) D := φ.toAlgebra
  let : Algebra (MvPowerSeries (Fin n) (ResidueField D')) D' := (transportProj E φ).toAlgebra
  let : Algebra (MvPowerSeries (Fin n) (ResidueField D))
      (MvPowerSeries (Fin n) (ResidueField D')) := (seriesEquiv E n).toRingHom.toAlgebra
  let : Algebra (MvPowerSeries (Fin n) (ResidueField D)) D' :=
    ((transportProj E φ).comp (seriesEquiv E n).toRingHom).toAlgebra
  have : IsScalarTower (MvPowerSeries (Fin n) (ResidueField D))
      (MvPowerSeries (Fin n) (ResidueField D')) D' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hφ.finite
  let β : D ≃ₐ[MvPowerSeries (Fin n) (ResidueField D)] D' :=
    { E with commutes' := fun a => (transportProj_apply_seriesEquiv E φ a).symm }
  exact genericRank_eq_of_bijective (seriesEquiv E n).bijective β

theorem projectionCharpoly_transport {n : ℕ} {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D}
    (hφ : IsProjection D φ) (x : D) :
    projectionCharpoly D' (transportProj E φ) (E x) =
      (projectionCharpoly D φ x).map (seriesFracMap E n) := by
  have : IsDomain (MvPowerSeries (Fin n) (ResidueField D)) := NoZeroDivisors.to_isDomain _
  have : IsDomain (MvPowerSeries (Fin n) (ResidueField D')) := NoZeroDivisors.to_isDomain _
  let : Algebra (MvPowerSeries (Fin n) (ResidueField D)) D := φ.toAlgebra
  let : Algebra (MvPowerSeries (Fin n) (ResidueField D')) D' := (transportProj E φ).toAlgebra
  let : Algebra (MvPowerSeries (Fin n) (ResidueField D))
      (MvPowerSeries (Fin n) (ResidueField D')) := (seriesEquiv E n).toRingHom.toAlgebra
  let : Algebra (MvPowerSeries (Fin n) (ResidueField D)) D' :=
    ((transportProj E φ).comp (seriesEquiv E n).toRingHom).toAlgebra
  have : IsScalarTower (MvPowerSeries (Fin n) (ResidueField D))
      (MvPowerSeries (Fin n) (ResidueField D')) D' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hA : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hφ.finite
  have hA' : Module.Finite (MvPowerSeries (Fin n) (ResidueField D')) D' :=
    (isProjection_transport E hφ).finite
  let β : D ≃ₐ[MvPowerSeries (Fin n) (ResidueField D)] D' :=
    { E with commutes' := fun a => (transportProj_apply_seriesEquiv E φ a).symm }
  rw [projectionCharpoly, projectionCharpoly, dif_pos hA', dif_pos hA]
  exact genericCharpoly_eq_of_bijective (seriesEquiv E n).bijective β x

end Transport2

section Invariants

theorem map_standard_ideal {n : ℕ} {κ κ' : Type*} [Field κ] [Field κ'] (r : κ →+* κ')
    (w : Fin n → ℝ) (hw : ∀ s, 0 ≤ w s) (a : ℝ) :
    ((Centre.standard (k := κ) w hw).ideal a).map (MvPowerSeries.map r) =
      (Centre.standard (k := κ') w hw).ideal a := by
  simp only [Centre.ideal, Ideal.map_span]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, by simp [familyMonomial, Centre.standard, map_prod, map_pow]⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨b, hb, rfl⟩, by simp [familyMonomial, Centre.standard, map_prod, map_pow]⟩

variable {D D' : Type*} [CommRing D] [IsLocalRing D] [CommRing D'] [IsLocalRing D'] (E : D ≃+* D')

def transportWP (F : WeightedProjection D) : WeightedProjection D' where
  n := F.n
  φ := transportProj E F.φ
  isProjection := isProjection_transport E F.isProjection
  w := F.w
  w_nonneg := F.w_nonneg
  m := F.m
  x := fun i => E (F.x i)
  surjective_eval := by
    intro y
    obtain ⟨P, hP⟩ := F.surjective_eval (E.symm y)
    refine ⟨MvPolynomial.map (seriesEquiv E F.n).toRingHom P, ?_⟩
    have h1 : (transportProj E F.φ).comp (seriesEquiv E F.n).toRingHom = (E : D →+* D').comp F.φ :=
      RingHom.ext fun f => transportProj_apply_seriesEquiv E F.φ f
    calc MvPolynomial.eval₂Hom (transportProj E F.φ) (fun i => E (F.x i))
          (MvPolynomial.map (seriesEquiv E F.n).toRingHom P)
        = MvPolynomial.eval₂ ((E : D →+* D').comp F.φ) ((E : D →+* D') ∘ F.x) P := by
          rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, h1]
          rfl
      _ = E (MvPolynomial.eval₂Hom F.φ F.x P) := (MvPolynomial.eval₂_comp_left _ _ _ _).symm
      _ = y := by rw [hP, RingEquiv.apply_symm_apply]
  system := F.system.map (seriesEquiv E F.n).toRingHom
  isCharacteristicSystem :=
    { deg_eq := by
        rw [MonicSystem.map_deg, F.isCharacteristicSystem.deg_eq,
          projectionRank_transport E F.isProjection]
      map_eq := fun i => by
        rw [MonicSystem.map_f, Polynomial.map_map, ← seriesFracMap_comp_algebraMap,
          ← Polynomial.map_map, F.isCharacteristicSystem.map_eq i]
        exact (projectionCharpoly_transport E F.isProjection (F.x i)).symm }
  admissible := by
    obtain ⟨h1, h2⟩ := F.admissible
    refine ⟨h1, fun i l hl1 hl2 => ?_⟩
    have h3 := h2 i l hl1 hl2
    simp only [Pi.zero_apply, Polynomial.taylor_zero] at h3 ⊢
    rw [MonicSystem.map_f, MonicSystem.map_deg, Polynomial.coeff_map]
    have h4 := Ideal.mem_map_of_mem
      (MvPowerSeries.map (ResidueField.mapEquiv E : ResidueField D →+* ResidueField D')) h3
    rw [map_standard_ideal] at h4
    exact h4

theorem transportWP_w (F : WeightedProjection D) : (transportWP E F).w = F.w :=
  rfl

theorem transportWP_ideal (F : WeightedProjection D) (a : ℝ) :
    (transportWP E F).ideal a = (F.ideal a).map (E : D →+* D') := by
  simp only [WeightedProjection.ideal, Ideal.map_sup, Ideal.map_span, Ideal.map_map]
  congr 1
  · congr 1
    ext y
    simp [transportWP, Set.mem_range]
  · show Ideal.map (transportProj E F.φ) ((Centre.standard F.w F.w_nonneg).ideal a) =
      Ideal.map ((E : D →+* D').comp F.φ) ((Centre.standard F.w F.w_nonneg).ideal a)
    rw [← map_standard_ideal (ResidueField.mapEquiv E : ResidueField D →+* ResidueField D')
      F.w F.w_nonneg a, Ideal.map_map]
    congr 1
    exact RingHom.ext fun f => transportProj_apply_seriesEquiv E F.φ f

include E in
theorem mu_eq : ClassDD.mu D' = ClassDD.mu D := by
  unfold ClassDD.mu
  congr 1
  ext r
  constructor
  · rintro ⟨n, φ', hφ', rfl⟩
    exact ⟨n, transportProj E.symm φ', isProjection_transport E.symm hφ',
      projectionRank_transport E.symm hφ'⟩
  · rintro ⟨n, φ, hφ, rfl⟩
    exact ⟨n, transportProj E φ, isProjection_transport E hφ, projectionRank_transport E hφ⟩

include E in
theorem inv_eq {N : ℕ} (g : Gauge N) : ClassDD.inv D' g = ClassDD.inv D g := by
  apply le_antisymm
  · exact le_iInf fun F => iInf_le (fun F' : WeightedProjection D' => ENNReal.ofReal (g.psi F'.w))
      (transportWP E F)
  · exact le_iInf fun F' => iInf_le (fun F : WeightedProjection D => ENNReal.ofReal (g.psi F.w))
      (transportWP E.symm F')

theorem map_map_symm (I : Ideal D') : (I.map (E.symm : D' →+* D)).map (E : D →+* D') = I := by
  rw [Ideal.map_map]
  have h : (E : D →+* D').comp (E.symm : D' →+* D) = RingHom.id D' :=
    RingHom.ext fun x => E.apply_symm_apply x
  rw [h, Ideal.map_id]

theorem map_dIdeal_le {N : ℕ} (g : Gauge N) (a : ℝ) :
    (ClassDD.dIdeal D g a).map (E : D →+* D') ≤ ClassDD.dIdeal D' g a := by
  refine le_iInf₂ fun F' hF' => ?_
  have hmem : ClassDD.dIdeal D g a ≤ (transportWP E.symm F').ideal a := by
    refine iInf₂_le (transportWP E.symm F') ?_
    rw [transportWP_w, inv_eq E.symm g]
    exact hF'
  refine (Ideal.map_mono hmem).trans (le_of_eq ?_)
  rw [transportWP_ideal, map_map_symm]

theorem dIdeal_eq {N : ℕ} (g : Gauge N) (a : ℝ) :
    ClassDD.dIdeal D' g a = (ClassDD.dIdeal D g a).map (E : D →+* D') := by
  refine le_antisymm ?_ (map_dIdeal_le E g a)
  have h := Ideal.map_mono (f := (E : D →+* D')) (map_dIdeal_le E.symm g a)
  rwa [map_map_symm] at h

theorem pStar_eq {N : ℕ} (g : Gauge N) :
    ClassDD.pStar D' g = (ClassDD.pStar D g).map (E : D →+* D') := by
  unfold ClassDD.pStar
  rw [dIdeal_eq E, Ideal.map_comap_of_equiv, Ideal.map_comap_of_equiv, Ideal.comap_radical]

end Invariants

end ClassDDTransport

end LargeCharacteristic

end
