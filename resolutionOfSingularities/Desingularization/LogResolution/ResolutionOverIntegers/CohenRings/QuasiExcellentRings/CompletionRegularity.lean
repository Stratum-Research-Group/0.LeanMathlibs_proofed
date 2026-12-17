import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.RegularityUnderCompletion

lemma isNoetherianRing_and_isRegularLocalRing_of_ringEquiv {T T' : Type u} [CommRing T] [CommRing T'] (φ : T ≃+* T')
    (h : IsNoetherianRing T ∧ ∀ (Q : Ideal T) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) :
    IsNoetherianRing T' ∧ ∀ (Q : Ideal T') [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨isNoetherianRing_of_ringEquiv T φ, fun Q _ => ?_⟩
  have hQ : (Q.comap (φ : T →+* T')).IsPrime := Ideal.comap_isPrime _ _
  have := h2 (Q.comap (φ : T →+* T'))
  refine IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
    (M := (Q.comap (φ : T →+* T')).primeCompl) (T := Q.primeCompl)
    (Localization.AtPrime (Q.comap (φ : T →+* T'))) (Localization.AtPrime Q) φ ?_)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨φ.symm y, by simpa [Ideal.primeCompl, Ideal.mem_comap] using hy, by simp⟩

lemma flat_of_ringEquiv {A A' B B' : Type u} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A' B'] (e : A ≃+* A') (f : B ≃+* B')
    (hc : ∀ a, f (algebraMap A B a) = algebraMap A' B' (e a)) (h : Module.Flat A B) :
    Module.Flat A' B' := by
  rw [← RingHom.flat_algebraMap_iff] at h ⊢
  have : algebraMap A' B' = ((f : B →+* B').comp (algebraMap A B)).comp (e.symm : A' →+* A) := by
    ext a'
    simp [hc]
  rw [this]
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective e.symm.bijective)
    (RingHom.Flat.comp h (RingHom.Flat.of_bijective f.bijective))

lemma hasGeometricallyRegularFibers_of_algEquiv {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A B'] (f : B ≃ₐ[A] B') (h : HasNoetherianGeometricallyRegularFibers A B) : HasNoetherianGeometricallyRegularFibers A B' := by
  intro P _ K _ _ _ _ hK
  exact isNoetherianRing_and_isRegularLocalRing_of_ringEquiv (Algebra.TensorProduct.congr f AlgEquiv.refl).toRingEquiv (h P K hK)

lemma nonempty_tensorProduct_ringEquiv_of_baseEquiv {A A' B' K : Type u} [CommRing A] [CommRing A'] [CommRing B'] [CommRing K]
    [Algebra A' B'] [Algebra A B'] [Algebra A' K] [Algebra A K] (e : A ≃+* A')
    (hB : ∀ a, algebraMap A B' a = algebraMap A' B' (e a))
    (hK : ∀ a, algebraMap A K a = algebraMap A' K (e a)) :
    Nonempty (B' ⊗[A] K ≃+* B' ⊗[A'] K) := by
  let fL : B' →ₐ[A] B' ⊗[A'] K :=
    { Algebra.TensorProduct.includeLeftRingHom with
      commutes' := fun a => by simp }
  let gK : K →ₐ[A] B' ⊗[A'] K :=
    { (Algebra.TensorProduct.includeRight : K →ₐ[A'] B' ⊗[A'] K).toRingHom with
      commutes' := fun a => by
        show (1 : B') ⊗ₜ[A'] algebraMap A K a = algebraMap A (B' ⊗[A'] K) a
        rw [Algebra.TensorProduct.algebraMap_apply, hB, hK,
          ← Algebra.TensorProduct.algebraMap_apply' (A := B'), Algebra.TensorProduct.algebraMap_apply] }
  let fL' : B' →ₐ[A'] B' ⊗[A] K :=
    { Algebra.TensorProduct.includeLeftRingHom with
      commutes' := fun a => by simp }
  let gK' : K →ₐ[A'] B' ⊗[A] K :=
    { (Algebra.TensorProduct.includeRight : K →ₐ[A] B' ⊗[A] K).toRingHom with
      commutes' := fun a' => by
        obtain ⟨a, rfl⟩ := e.surjective a'
        show (1 : B') ⊗ₜ[A] algebraMap A' K (e a) = algebraMap A' (B' ⊗[A] K) (e a)
        rw [Algebra.TensorProduct.algebraMap_apply, ← hB, ← hK,
          ← Algebra.TensorProduct.algebraMap_apply' (A := B'), Algebra.TensorProduct.algebraMap_apply] }
  let Φ := (Algebra.TensorProduct.lift fL gK (fun _ _ => Commute.all _ _)).toRingHom
  let Ψ := (Algebra.TensorProduct.lift fL' gK' (fun _ _ => Commute.all _ _)).toRingHom
  have hΦ : ∀ (b : B') (k : K), Φ (b ⊗ₜ[A] k) = b ⊗ₜ[A'] k := by
    intro b k
    show (Algebra.TensorProduct.lift fL gK _) (b ⊗ₜ k) = _
    rw [Algebra.TensorProduct.lift_tmul]
    show (b ⊗ₜ[A'] (1 : K)) * ((1 : B') ⊗ₜ[A'] k) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hΨ : ∀ (b : B') (k : K), Ψ (b ⊗ₜ[A'] k) = b ⊗ₜ[A] k := by
    intro b k
    show (Algebra.TensorProduct.lift fL' gK' _) (b ⊗ₜ k) = _
    rw [Algebra.TensorProduct.lift_tmul]
    show (b ⊗ₜ[A] (1 : K)) * ((1 : B') ⊗ₜ[A] k) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine ⟨RingEquiv.ofRingHom Φ Ψ ?_ ?_⟩
  · refine RingHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b k => rw [RingHom.comp_apply, hΨ, hΦ, RingHom.id_apply]
    | add x y hx hy => simp only [RingHom.comp_apply, map_add, RingHom.id_apply] at hx hy ⊢; rw [hx, hy]
  · refine RingHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b k => rw [RingHom.comp_apply, hΦ, hΨ, RingHom.id_apply]
    | add x y hx hy => simp only [RingHom.comp_apply, map_add, RingHom.id_apply] at hx hy ⊢; rw [hx, hy]

lemma hasGeometricallyRegularFibers_of_ringEquiv_base {A A' B' : Type u} [CommRing A] [CommRing A'] [CommRing B']
    [Algebra A' B'] [Algebra A B'] (e : A ≃+* A') (hB : ∀ a, algebraMap A B' a = algebraMap A' B' (e a))
    (h : HasNoetherianGeometricallyRegularFibers A B') : HasNoetherianGeometricallyRegularFibers A' B' := by
  intro P' _ K _ _ _ _ hK
  have hP : (P'.comap (e : A →+* A')).IsPrime := Ideal.comap_isPrime _ _
  let iAK : Algebra A K := ((algebraMap A' K).comp (e : A →+* A')).toAlgebra
  let ρ : (P'.comap (e : A →+* A')).ResidueField →+* P'.ResidueField :=
    Ideal.ResidueField.map (P'.comap (e : A →+* A')) P' (e : A →+* A') rfl
  have hρ : Function.Surjective ρ := (RingHom.SurjectiveOnStalks.residueFieldMap_bijective
    (RingHom.surjectiveOnStalks_of_surjective e.surjective) _ P' rfl).2
  let iPK : Algebra (P'.comap (e : A →+* A')).ResidueField K :=
    ((algebraMap P'.ResidueField K).comp ρ).toAlgebra
  have : IsScalarTower A (P'.comap (e : A →+* A')).ResidueField K :=
    IsScalarTower.of_algebraMap_eq fun a => by
      simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ρ, Ideal.ResidueField.map_algebraMap]
      rw [← IsScalarTower.algebraMap_apply]
  have hK' : (⊤ : IntermediateField (P'.comap (e : A →+* A')).ResidueField K).FG := by
    obtain ⟨s, hs⟩ := hK
    refine ⟨s, ?_⟩
    let L := IntermediateField.adjoin (P'.comap (e : A →+* A')).ResidueField (s : Set K)
    let L' : IntermediateField P'.ResidueField K :=
      { L.toSubfield with
        algebraMap_mem' := fun y => by
          obtain ⟨x, rfl⟩ := hρ y
          exact L.algebraMap_mem x }
    have hle : IntermediateField.adjoin P'.ResidueField (s : Set K) ≤ L' :=
      IntermediateField.adjoin_le_iff.mpr
        (IntermediateField.subset_adjoin (P'.comap (e : A →+* A')).ResidueField (s : Set K))
    rw [hs] at hle
    exact eq_top_iff.mpr fun k _ => hle (IntermediateField.mem_top (F := P'.ResidueField))
  obtain ⟨φ⟩ := nonempty_tensorProduct_ringEquiv_of_baseEquiv (K := K) e hB (fun a => rfl)
  exact isNoetherianRing_and_isRegularLocalRing_of_ringEquiv φ (h (P'.comap (e : A →+* A')) K hK')

theorem isRegularAlgebra_of_ringEquiv {A A' B B' : Type u} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A' B'] (e : A ≃+* A') (f : B ≃+* B')
    (hc : ∀ a, f (algebraMap A B a) = algebraMap A' B' (e a)) (h : IsRegularAlgebra A B) :
    IsRegularAlgebra A' B' := by
  refine ⟨flat_of_ringEquiv e f hc h.1, ?_⟩
  let : Algebra A B' := ((algebraMap A' B').comp (e : A →+* A')).toAlgebra
  have h1 : HasNoetherianGeometricallyRegularFibers A B' :=
    hasGeometricallyRegularFibers_of_algEquiv (AlgEquiv.ofRingEquiv (f := f) (fun a => by rw [hc]; rfl)) h.2
  exact hasGeometricallyRegularFibers_of_ringEquiv_base e (fun a => rfl) h1

lemma factorPow_evalAlgHom {A : Type u} [CommRing A] (I : Ideal A) {m n : ℕ} (hle : m ≤ n)
    (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I A x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
    AdicCompletion.Ideal.mk_eq_mk (I := I) hle c]

lemma pow_le_comap_pow {A A' : Type u} [CommRing A] [CommRing A'] {I : Ideal A} {I' : Ideal A'}
    (φ : A →+* A') (h : I.map φ ≤ I') (n : ℕ) : I ^ n ≤ (I' ^ n).comap φ :=
  Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono h n)

noncomputable def adicCompletionMapLevel {A A' : Type u} [CommRing A] [CommRing A'] (I : Ideal A) (I' : Ideal A')
    (φ : A →+* A') (h : I.map φ ≤ I') (n : ℕ) : AdicCompletion I A →+* A' ⧸ I' ^ n :=
  (Ideal.quotientMap (I' ^ n) φ (pow_le_comap_pow φ h n)).comp (AdicCompletion.evalₐ I n).toRingHom

lemma factorPow_comp_adicCompletionMapLevel {A A' : Type u} [CommRing A] [CommRing A'] (I : Ideal A) (I' : Ideal A')
    (φ : A →+* A') (h : I.map φ ≤ I') {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow I' hle).comp (adicCompletionMapLevel I I' φ h n) = adicCompletionMapLevel I I' φ h m := by
  refine RingHom.ext fun x => ?_
  simp only [adicCompletionMapLevel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← factorPow_evalAlgHom I hle x]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← hy]
  simp [Ideal.quotientMap_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]

noncomputable def adicCompletionMap {A A' : Type u} [CommRing A] [CommRing A'] (I : Ideal A) (I' : Ideal A')
    (φ : A →+* A') (h : I.map φ ≤ I') : AdicCompletion I A →+* AdicCompletion I' A' :=
  AdicCompletion.liftRingHom I' (adicCompletionMapLevel I I' φ h) (fun hle => factorPow_comp_adicCompletionMapLevel I I' φ h hle)

lemma evalAlgHom_adicCompletionMap {A A' : Type u} [CommRing A] [CommRing A'] (I : Ideal A) (I' : Ideal A')
    (φ : A →+* A') (h : I.map φ ≤ I') (n : ℕ) (x : AdicCompletion I A) :
    AdicCompletion.evalₐ I' n (adicCompletionMap I I' φ h x) =
      Ideal.quotientMap (I' ^ n) φ (pow_le_comap_pow φ h n) (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_liftRingHom I' (adicCompletionMapLevel I I' φ h) (fun hle => factorPow_comp_adicCompletionMapLevel I I' φ h hle) n x

lemma adicCompletionMap_adicCompletionMap {A A' A'' : Type u} [CommRing A] [CommRing A'] [CommRing A''] (I : Ideal A) (I' : Ideal A')
    (I'' : Ideal A'') (φ : A →+* A') (ψ : A' →+* A'') (h : I.map φ ≤ I') (h' : I'.map ψ ≤ I'')
    (h'' : I.map (ψ.comp φ) ≤ I'') (x : AdicCompletion I A) :
    adicCompletionMap I' I'' ψ h' (adicCompletionMap I I' φ h x) = adicCompletionMap I I'' (ψ.comp φ) h'' x := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalAlgHom_adicCompletionMap, evalAlgHom_adicCompletionMap, evalAlgHom_adicCompletionMap]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← hy]
  simp [Ideal.quotientMap_mk]

lemma adicCompletionMap_id {A : Type u} [CommRing A] (I : Ideal A) (h : I.map (RingHom.id A) ≤ I)
    (x : AdicCompletion I A) : adicCompletionMap I I (RingHom.id A) h x = x := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalAlgHom_adicCompletionMap]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← hy]
  simp [Ideal.quotientMap_mk]

lemma adicCompletionMap_algebraMap {A A' : Type u} [CommRing A] [CommRing A'] (I : Ideal A) (I' : Ideal A')
    (φ : A →+* A') (h : I.map φ ≤ I') (a : A) :
    adicCompletionMap I I' φ h (algebraMap A (AdicCompletion I A) a) = algebraMap A' (AdicCompletion I' A') (φ a) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalAlgHom_adicCompletionMap]
  simp [AdicCompletion.algebraMap_apply, Ideal.quotientMap_mk]

lemma map_maximalIdeal_le {A A' : Type u} [CommRing A] [CommRing A'] [IsLocalRing A] [IsLocalRing A']
    (e : A ≃+* A') : (maximalIdeal A).map (e : A →+* A') ≤ maximalIdeal A' := by
  have := map_ringEquiv_maximalIdeal e
  exact le_of_eq (by rw [← this]; rfl)

noncomputable def completionRingEquiv {A A' : Type u} [CommRing A] [CommRing A'] [IsLocalRing A] [IsLocalRing A']
    (e : A ≃+* A') : LocalCompletion A ≃+* LocalCompletion A' :=
  RingEquiv.ofRingHom (adicCompletionMap _ _ (e : A →+* A') (map_maximalIdeal_le e))
    (adicCompletionMap _ _ (e.symm : A' →+* A) (map_maximalIdeal_le e.symm))
    (RingHom.ext fun x => by
      rw [RingHom.comp_apply, adicCompletionMap_adicCompletionMap _ _ _ _ _ _ _ (by simp), RingHom.id_apply]
      convert adicCompletionMap_id _ (by simp) x
      ext; simp)
    (RingHom.ext fun x => by
      rw [RingHom.comp_apply, adicCompletionMap_adicCompletionMap _ _ _ _ _ _ _ (by simp), RingHom.id_apply]
      convert adicCompletionMap_id _ (by simp) x
      ext; simp)

lemma completionRingEquiv_algebraMap {A A' : Type u} [CommRing A] [CommRing A'] [IsLocalRing A] [IsLocalRing A']
    (e : A ≃+* A') (a : A) :
    completionRingEquiv e (algebraMap A (LocalCompletion A) a) = algebraMap A' (LocalCompletion A') (e a) :=
  adicCompletionMap_algebraMap _ _ _ (map_maximalIdeal_le e) a

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.RegularityUnderCompletion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open AlgebraicGeometry

theorem stalkToCompletionIsRegular : StalkToCompletionIsRegular.{u} := by
  intro X hX x
  obtain ⟨U, hxU, hexc⟩ := hX x
  let : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hxU).hom.toAlgebra
  have := U.2.isLocalization_stalk ⟨x, hxU⟩
  let e : Localization.AtPrime (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal ≃+* X.presheaf.stalk x :=
    (IsLocalization.algEquiv (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (Localization.AtPrime (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal) (X.presheaf.stalk x)).toRingEquiv
  exact RegularityUnderCompletion.isRegularAlgebra_of_ringEquiv e (RegularityUnderCompletion.completionRingEquiv e) (RegularityUnderCompletion.completionRingEquiv_algebraMap e)
    (hexc.2.1 (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
