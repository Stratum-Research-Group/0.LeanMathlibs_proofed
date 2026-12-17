import Desingularization.FunctorialResolution.SmoothPairIndependence.SmoothMapPair.SmoothMapPair
import Desingularization.FunctorialResolution.SingularLocusIdeal.Canonicity
import Desingularization.FunctorialResolution.GenericBasePoints.BaseAtGenericPoint
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement

open AlgebraicGeometry CategoryTheory Desingularization.Functorial Desingularization.FunctorialResolution
open scoped TensorProduct

universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

variable {k : Type u} [Field k]

attribute [local instance] globalSectionsAlgebra

theorem finiteType_base (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] : Algebra.FiniteType k Γ(W.scheme, ⊤) := by
  have h1 : (Scheme.Hom.appTop W.structureMap).hom.FiniteType :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) W.structureMap W.locally_of_finite_type
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2
  exact h1.comp h2

theorem isReduced_base (W : Desingularization.Functorial.Variety k) : IsReduced Γ(W.scheme, ⊤) := by
  have := W.reduced
  infer_instance

theorem isNoetherianRing_base (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] : IsNoetherianRing Γ(W.scheme, ⊤) := by
  have := finiteType_base W
  exact Algebra.FiniteType.isNoetherianRing k _

noncomputable def baseAlgHom {W Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y W) : Γ(W.scheme, ⊤) →ₐ[k] Γ(Y.scheme, ⊤) :=
  { b.f.appTop.hom with
    commutes' := fun c => by
      have h := congrArg (fun g : Y.scheme ⟶ Spec (CommRingCat.of k) =>
        g.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) b.overK
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h }

@[simp] lemma baseAlgHom_apply {W Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y W) (x : Γ(W.scheme, ⊤)) : baseAlgHom b x = b.f.appTop.hom x := by
  rfl

lemma baseAlgHom_toRingHom {W Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y W) : (baseAlgHom b : Γ(W.scheme, ⊤) →+* Γ(Y.scheme, ⊤)) = b.f.appTop.hom := by
  rfl

lemma mem_primeAt_iff (W : Desingularization.Functorial.Variety k) (hW : IsAffine W.scheme) (w : W.scheme) (f : Γ(W.scheme, ⊤)) :
    f ∈ (primeOfPoint W hW w).asIdeal ↔ w ∉ W.scheme.basicOpen f := by
  have hU : IsAffineOpen (⊤ : W.scheme.Opens) := @isAffineOpen_top W.scheme hW
  have h1 : primeOfPoint W hW w = hU.primeIdealOf ⟨w, trivial⟩ := rfl
  have h2 := hU.fromSpec_primeIdealOf ⟨w, trivial⟩
  have h3 := hU.fromSpec_preimage_basicOpen f
  rw [← not_iff_not, not_not, h1, ← PrimeSpectrum.mem_basicOpen, ← h3]
  change hU.fromSpec (hU.primeIdealOf ⟨w, trivial⟩) ∈ W.scheme.basicOpen f ↔ _
  rw [h2]

theorem comap_primeAt {W Y : Desingularization.Functorial.Variety k} (hW : IsAffine W.scheme) (hY : IsAffine Y.scheme) (b : SmoothMorphism Y W) (y : Y.scheme) :
    (primeOfPoint Y hY y).asIdeal.comap b.f.appTop.hom = (primeOfPoint W hW (b.f y)).asIdeal := by
  ext f
  rw [Ideal.mem_comap, mem_primeAt_iff, mem_primeAt_iff, not_iff_not]
  show y ∈ Y.scheme.basicOpen _ ↔ y ∈ b.f ⁻¹ᵁ W.scheme.basicOpen f
  rw [Scheme.preimage_basicOpen]
  exact Iff.rfl

lemma toSpecΓ_eq (W : Desingularization.Functorial.Variety k) (hW : IsAffine W.scheme) (w : W.scheme) : W.scheme.toSpecΓ w = primeOfPoint W hW w := by
  apply PrimeSpectrum.ext
  ext f
  rw [mem_primeAt_iff, ← Scheme.toSpecΓ_preimage_basicOpen]
  exact not_not.symm

private lemma ISj_eq {j : ℕ} (R : FunctorialBlowupTower k j) (Y : Desingularization.Functorial.Variety k) :
    singularLocusIdeal R Y = PrimeSpectrum.vanishingIdeal (Y.scheme.toSpecΓ '' R.singularImage Y) := by
  have key : ∀ f : Γ(Y.scheme, ⊤), R.singularImage Y ⊆ Y.scheme.zeroLocus {f} ↔
      f ∈ PrimeSpectrum.vanishingIdeal (Y.scheme.toSpecΓ '' R.singularImage Y) := by
    intro f
    rw [PrimeSpectrum.mem_vanishingIdeal]
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      have hx' := (Scheme.mem_zeroLocus_iff _ _ _).1 (h hx) f (Set.mem_singleton f)
      by_contra hf
      apply hx'
      rw [← Scheme.toSpecΓ_preimage_basicOpen]
      exact hf
    · intro h x hx
      rw [Scheme.mem_zeroLocus_iff]
      rintro g hg hxg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      rw [← Scheme.toSpecΓ_preimage_basicOpen] at hxg
      exact hxg (h _ ⟨x, hx, rfl⟩)
  have hset : {f : Γ(Y.scheme, ⊤) | R.singularImage Y ⊆ Y.scheme.zeroLocus {f}} =
      (PrimeSpectrum.vanishingIdeal (Y.scheme.toSpecΓ '' R.singularImage Y) : Set Γ(Y.scheme, ⊤)) := Set.ext key
  unfold singularLocusIdeal
  rw [hset, Ideal.span_eq]

theorem zeroLocus_towerIdeal [PerfectField k] {j : ℕ} (R : FunctorialBlowupTower k j) (Y : Desingularization.Functorial.Variety k) [IsAffine Y.scheme] :
    PrimeSpectrum.zeroLocus (singularLocusIdeal R Y : Set Γ(Y.scheme, ⊤)) = Y.scheme.toSpecΓ '' R.singularImage Y := by
  rw [ISj_eq, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  exact IsClosed.closure_eq ((Scheme.homeoOfIso (asIso Y.scheme.toSpecΓ)).isClosedMap _ (SmoothBaseChangeOfTower.singularLocus_closed R Y))

theorem isRadical_towerIdeal {j : ℕ} (R : FunctorialBlowupTower k j) (Y : Desingularization.Functorial.Variety k) : (singularLocusIdeal R Y).IsRadical := by
  rw [ISj_eq]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

theorem minimal_of_generators [PerfectField k] {j : ℕ} (R : FunctorialBlowupTower k j) (Y : Desingularization.Functorial.Variety k) (hY : IsAffine Y.scheme) (y : Y.scheme)
    (hy : R.IsGenericSingularPoint Y y) : (primeOfPoint Y hY y).asIdeal ∈ (singularLocusIdeal R Y).minimalPrimes := by
  rw [← toSpecΓ_eq]
  refine ⟨⟨(Y.scheme.toSpecΓ y).isPrime, ?_⟩, ?_⟩
  · rw [ISj_eq]
    intro f hf
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).1 hf _ ⟨y, hy.1, rfl⟩
  · rintro q ⟨hq, hIq⟩ hqP
    have hz : (⟨q, hq⟩ : PrimeSpectrum Γ(Y.scheme, ⊤)) ∈ PrimeSpectrum.zeroLocus (singularLocusIdeal R Y : Set Γ(Y.scheme, ⊤)) := hIq
    rw [zeroLocus_towerIdeal] at hz
    obtain ⟨x, hx, hxq⟩ := hz
    have hsp : Y.scheme.toSpecΓ x ⤳ Y.scheme.toSpecΓ y := by
      rw [hxq]
      exact (PrimeSpectrum.le_iff_specializes _ _).1 hqP
    have hxy : x = y := hy.2 x hx ((Scheme.homeoOfIso (asIso Y.scheme.toSpecΓ)).isInducing.specializes_iff.1 hsp)
    subst hxy
    rw [hxq]

section

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

theorem exists_mul_pow_mem {I P : Ideal R} (hp : P ∈ I.minimalPrimes) {x : R} (hx : x ∈ P) :
    ∃ y ∉ P, ∃ n : ℕ, (x * y) ^ n ∈ I := by
  classical
  by_contra h
  simp only [not_exists, not_and] at h
  have h1 : (1 : R) ∉ P := P.ne_top_iff_one.1 hp.1.1.ne_top
  let S : Submonoid R :=
    { carrier := {z | ∃ n : ℕ, ∃ y ∉ P, z = x ^ n * y}
      one_mem' := ⟨0, 1, h1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, y, hy, rfl⟩ ⟨b, y', hy', rfl⟩
        exact ⟨a + b, y * y', fun h' => (hp.1.1.mem_or_mem h').elim hy hy', by ring⟩ }
  have hdisj : Disjoint (I : Set R) S := by
    rw [Set.disjoint_left]
    rintro z hzI ⟨n, y, hy, rfl⟩
    rcases n with _ | n
    · exact hy (hp.1.2 (by simpa using hzI))
    · apply h y hy (n + 1)
      have e : (x * y) ^ (n + 1) = (x ^ (n + 1) * y) * y ^ n := by ring
      rw [e]
      exact I.mul_mem_right _ hzI
  obtain ⟨Q, hQ, hIQ, hQS⟩ := Ideal.exists_le_prime_disjoint I S hdisj
  have hQP : Q ≤ P := by
    intro z hz
    by_contra hzP
    exact Set.disjoint_left.1 hQS hz (show z ∈ (S : Set R) by exact ⟨0, z, hzP, by simp⟩)
  have hPQ := hp.2 ⟨hQ, hIQ⟩ hQP
  exact Set.disjoint_left.1 hQS (hPQ hx) (show x ∈ (S : Set R) by exact ⟨1, 1, h1, by simp⟩)

theorem exists_mul_mem {I P : Ideal R} (hI : I.IsRadical) (hp : P ∈ I.minimalPrimes) {x : R} (hx : x ∈ P) :
    ∃ y ∉ P, y * x ∈ I := by
  obtain ⟨y, hy, n, hn⟩ := exists_mul_pow_mem hp hx
  exact ⟨y, hy, by rw [mul_comm]; exact hI ⟨n, hn⟩⟩

end

section

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B]
  [IsScalarTower R A B]

theorem mapBaseChange_injective [Algebra.FormallySmooth A B] :
    Function.Injective (KaehlerDifferential.mapBaseChange R A B) := by
  refine (injective_iff_map_eq_zero (KaehlerDifferential.mapBaseChange R A B)).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B x).1 hx
  rw [Subsingleton.elim z 0, map_zero]

private theorem split_equiv [Algebra.FormallySmooth A B] :
    ∃ e : Ω[B⁄R] ≃ₗ[B] (B ⊗[A] Ω[A⁄R]) × Ω[B⁄A],
      KaehlerDifferential.mapBaseChange R A B = e.symm.toLinearMap ∘ₗ LinearMap.inl B _ _ := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (KaehlerDifferential.map R A B B) LinearMap.id
    (KaehlerDifferential.map_surjective R A B)
  obtain ⟨e, he, -⟩ := (KaehlerDifferential.exact_mapBaseChange_map R A B).splitSurjectiveEquiv
    (mapBaseChange_injective R A B) ⟨s, hs⟩
  exact ⟨e, he⟩

theorem exists_retraction [Algebra.FormallySmooth A B] :
    ∃ l : Ω[B⁄R] →ₗ[B] B ⊗[A] Ω[A⁄R], l ∘ₗ KaehlerDifferential.mapBaseChange R A B = LinearMap.id := by
  obtain ⟨e, he⟩ := split_equiv R A B
  refine ⟨LinearMap.fst B _ _ ∘ₗ e.toLinearMap, ?_⟩
  rw [he]
  exact LinearMap.ext fun x => by simp

theorem finrank_add [Algebra.FormallySmooth A B] (κ : Type u) [Field κ] [Algebra B κ]
    [FiniteDimensional κ (κ ⊗[B] Ω[B⁄R])] :
    Module.finrank κ (κ ⊗[B] Ω[B⁄R]) =
      Module.finrank κ (κ ⊗[B] (B ⊗[A] Ω[A⁄R])) + Module.finrank κ (κ ⊗[B] Ω[B⁄A]) := by
  obtain ⟨e, -⟩ := split_equiv R A B
  let f : κ ⊗[B] Ω[B⁄R] ≃ₗ[κ] (κ ⊗[B] (B ⊗[A] Ω[A⁄R])) × (κ ⊗[B] Ω[B⁄A]) :=
    (LinearEquiv.baseChange B κ _ _ e).trans (TensorProduct.prodRight B κ κ _ _)
  have : Module.Finite κ ((κ ⊗[B] (B ⊗[A] Ω[A⁄R])) × (κ ⊗[B] Ω[B⁄A])) := Module.Finite.equiv f
  have : Module.Finite κ (κ ⊗[B] (B ⊗[A] Ω[A⁄R])) :=
    Module.Finite.of_surjective (LinearMap.fst κ (κ ⊗[B] (B ⊗[A] Ω[A⁄R])) (κ ⊗[B] Ω[B⁄A])) LinearMap.fst_surjective
  have : Module.Finite κ (κ ⊗[B] Ω[B⁄A]) :=
    Module.Finite.of_surjective (LinearMap.snd κ (κ ⊗[B] (B ⊗[A] Ω[A⁄R])) (κ ⊗[B] Ω[B⁄A])) LinearMap.snd_surjective
  rw [f.finrank_eq, Module.finrank_prod]

theorem finrank_tower (K L : Type u) [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L]
    [IsScalarTower A K L] (M : Type u) [AddCommGroup M] [Module A M] :
    Module.finrank L (L ⊗[A] M) = Module.finrank K (K ⊗[A] M) := by
  rw [← (TensorProduct.AlgebraTensorModule.cancelBaseChange A K L L M).finrank_eq, Module.finrank_baseChange]

theorem finrank_residue [Algebra.FormallySmooth A B] [Algebra.FiniteType R B] (P : Ideal B) [P.IsPrime] :
    Module.finrank P.ResidueField (P.ResidueField ⊗[B] Ω[B⁄R]) =
      Module.finrank (P.comap (algebraMap A B)).ResidueField
          ((P.comap (algebraMap A B)).ResidueField ⊗[A] Ω[A⁄R]) +
        Module.finrank P.ResidueField (P.ResidueField ⊗[B] Ω[B⁄A]) := by
  let φ := Ideal.ResidueField.mapₐ (P.comap (algebraMap A B)) P (Algebra.ofId A B) rfl
  let _ : Algebra (P.comap (algebraMap A B)).ResidueField P.ResidueField := φ.toRingHom.toAlgebra
  have : IsScalarTower A (P.comap (algebraMap A B)).ResidueField P.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  rw [finrank_add R A B P.ResidueField,
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A B P.ResidueField P.ResidueField Ω[A⁄R]).finrank_eq,
    finrank_tower A (P.comap (algebraMap A B)).ResidueField P.ResidueField Ω[A⁄R]]

theorem kaehler_residue_subsingleton {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (P : Ideal B) [P.IsPrime]
    (hP : ∀ b ∈ P, ∃ u ∉ P, u * b ∈ (P.comap (algebraMap A B)).map (algebraMap A B))
    [Finite P.ResidueField] : Subsingleton (P.ResidueField ⊗[B] Ω[B⁄A]) := by
  classical
  let _i : Fintype P.ResidueField := Fintype.ofFinite _
  have hsmul : ∀ (c : B) (m : Ω[B⁄A]),
      (1 : P.ResidueField) ⊗ₜ[B] (c • m) = algebraMap B P.ResidueField c • ((1 : P.ResidueField) ⊗ₜ[B] m) := by
    intro c m
    rw [TensorProduct.tmul_smul, algebraMap_smul]
  have hmul : ∀ x y : B, (1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (x * y) =
      algebraMap B P.ResidueField x • ((1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B y) +
        algebraMap B P.ResidueField y • ((1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B x) := by
    intro x y
    rw [Derivation.leibniz, TensorProduct.tmul_add, hsmul, hsmul]
  have hzero : ∀ x ∈ P, algebraMap B P.ResidueField x = 0 := fun x hx =>
    Ideal.algebraMap_residueField_eq_zero.mpr hx
  have hmap : ∀ x ∈ (P.comap (algebraMap A B)).map (algebraMap A B),
      (1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B x = 0 := by
    intro x hx
    change x ∈ Submodule.span B (algebraMap A B '' (P.comap (algebraMap A B) : Set A)) at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, -, rfl⟩ := hy
      rw [Derivation.map_algebraMap, TensorProduct.tmul_zero]
    | zero => rw [map_zero, TensorProduct.tmul_zero]
    | add y z _ _ hy hz => rw [map_add, TensorProduct.tmul_add, hy, hz, add_zero]
    | smul c y hy' hy =>
      rw [smul_eq_mul, hmul, hy, hzero y (Ideal.map_comap_le hy'), smul_zero, zero_smul, add_zero]
  have hDP : ∀ b ∈ P, (1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B b = 0 := by
    intro b hb
    obtain ⟨u, hu, hub⟩ := hP b hb
    have h1 := hmap _ hub
    rw [hmul, hzero b hb, zero_smul, add_zero] at h1
    have hu' : algebraMap B P.ResidueField u ≠ 0 := fun h => hu (Ideal.algebraMap_residueField_eq_zero.mp h)
    exact (smul_eq_zero.mp h1).resolve_left hu'
  have hq : ∀ b : B,
      (1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (b ^ Fintype.card P.ResidueField) = 0 := by
    intro b
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul B, hsmul, map_natCast,
      FiniteField.cast_card_eq_zero, zero_smul]
  have hall : ∀ b : B, (1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B b = 0 := by
    intro b
    have h1 : b ^ Fintype.card P.ResidueField - b ∈ P := by
      rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, map_pow, FiniteField.pow_card, sub_self]
    have h2 := hDP _ h1
    rw [map_sub, TensorProduct.tmul_sub, hq b, zero_sub, neg_eq_zero] at h2
    exact h2
  have hone : ∀ m : Ω[B⁄A], (1 : P.ResidueField) ⊗ₜ[B] m = 0 := by
    intro m
    have hm : m ∈ Submodule.span B (Set.range (KaehlerDifferential.D A B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact hall b
    | zero => exact TensorProduct.tmul_zero _ _
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add, hx, hy, add_zero]
    | smul c x _ hx => rw [hsmul, hx, smul_zero]
  refine subsingleton_of_forall_eq 0 fun v => ?_
  induction v using TensorProduct.induction_on with
  | zero => rfl
  | tmul x m => rw [← mul_one x, ← smul_eq_mul, ← TensorProduct.smul_tmul', hone, smul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

end

section

variable {B M : Type u} [CommRing B] [AddCommGroup M] [Module B M]

theorem free_of_away (r : B) (T : Type u) [CommRing T] [Nontrivial T] [Algebra B T] [Algebra (Localization.Away r) T]
    [IsScalarTower B (Localization.Away r) T] [Module.Free (Localization.Away r) (LocalizedModule.Away r M)] :
    Module.Free T (T ⊗[B] M) ∧
      Module.finrank T (T ⊗[B] M) = Module.finrank (Localization.Away r) (LocalizedModule.Away r M) := by
  have : Nontrivial (Localization.Away r) := (algebraMap (Localization.Away r) T).domain_nontrivial
  let e₁ : Localization.Away r ⊗[B] M ≃ₗ[Localization.Away r] LocalizedModule.Away r M :=
    (IsLocalizedModule.isBaseChange (Submonoid.powers r) (Localization.Away r)
      (LocalizedModule.mkLinearMap (Submonoid.powers r) M)).equiv
  let e : T ⊗[B] M ≃ₗ[T] T ⊗[Localization.Away r] LocalizedModule.Away r M :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange B (Localization.Away r) T T M).symm.trans
      (LinearEquiv.baseChange (Localization.Away r) T _ _ e₁)
  exact ⟨Module.Free.of_equiv e.symm, by rw [e.finrank_eq, Module.finrank_baseChange]⟩

theorem exists_free_away (P : Ideal B) [P.IsPrime] [Module.Finite B M] [Module.Projective B M] :
    ∃ r ∉ P, Module.Free (Localization.Away r) (LocalizedModule.Away r M) ∧
      Module.finrank (Localization.Away r) (LocalizedModule.Away r M) =
        Module.finrank P.ResidueField (P.ResidueField ⊗[B] M) := by
  let e₁ : Localization.AtPrime P ⊗[B] M ≃ₗ[Localization.AtPrime P] LocalizedModule P.primeCompl M :=
    (IsLocalizedModule.isBaseChange P.primeCompl (Localization.AtPrime P)
      (LocalizedModule.mkLinearMap P.primeCompl M)).equiv
  have : Module.Finite (Localization.AtPrime P) (LocalizedModule P.primeCompl M) := Module.Finite.equiv e₁
  have : Module.Projective (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
    Module.Projective.of_equiv e₁
  have : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
    Module.free_of_flat_of_isLocalRing
  have : Module.FinitePresentation B M := Module.finitePresentation_of_projective B M
  obtain ⟨r, hr, hF, hrk⟩ := Module.FinitePresentation.exists_free_localizedModule_powers P.primeCompl
    (LocalizedModule.mkLinearMap P.primeCompl M) (Localization.AtPrime P)
  refine ⟨r, hr, hF, hrk.trans ?_⟩
  let e : P.ResidueField ⊗[B] M ≃ₗ[P.ResidueField] P.ResidueField ⊗[Localization.AtPrime P] LocalizedModule P.primeCompl M :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange B (Localization.AtPrime P) P.ResidueField P.ResidueField M).symm.trans
      (LinearEquiv.baseChange (Localization.AtPrime P) P.ResidueField _ _ e₁)
  rw [e.finrank_eq, Module.finrank_baseChange]

end

theorem nontrivial_away_base {B : Type u} [CommRing B] (P : Ideal B) [P.IsPrime] {s : B} (hs : s ∉ P) :
    Nontrivial (Localization.Away s) := by
  let f : Localization.Away s →+* Localization.AtPrime P :=
    IsLocalization.Away.lift s (IsLocalization.map_units (Localization.AtPrime P) (⟨s, hs⟩ : P.primeCompl))
  exact f.domain_nontrivial

theorem exists_generators_per_map {A B T : Type u} [CommRing A] [CommRing B] [CommRing T] (iAB : Algebra A B) [Algebra B T]
    (iAT : Algebra A T) (hAT : algebraMap A T = (algebraMap B T).comp (algebraMap A B)) (r s : B)
    [IsLocalization.Away s T] [Nontrivial T] [Algebra (Localization.Away r) T]
    [IsScalarTower B (Localization.Away r) T] (hA : Algebra.Smooth A B) (l : ℕ)
    (hfree : Module.Free (Localization.Away r) (LocalizedModule.Away r Ω[B⁄A]) ∧
      Module.finrank (Localization.Away r) (LocalizedModule.Away r Ω[B⁄A]) = l) :
    Algebra.Smooth A T ∧ Module.Free T Ω[T⁄A] ∧ Module.finrank T Ω[T⁄A] = l := by
  have : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq' hAT
  have : Algebra.FormallyEtale B T := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers s)
  have : Algebra.FinitePresentation B T := IsLocalization.Away.finitePresentation s
  have : Algebra.Smooth B T := ⟨inferInstance, inferInstance⟩
  obtain ⟨hF, hr⟩ := hfree
  obtain ⟨hF2, hr2⟩ := free_of_away r T (M := Ω[B⁄A])
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A B T
  exact ⟨Algebra.Smooth.comp A B T, Module.Free.of_equiv e, by rw [← e.finrank_eq, hr2, hr]⟩

lemma finrank_congr_prime {A : Type u} [CommRing A] (M : Type u) [AddCommGroup M] [Module A M] (Q Q' : Ideal A)
    [Q.IsPrime] [Q'.IsPrime] (h : Q = Q') :
    Module.finrank Q.ResidueField (Q.ResidueField ⊗[A] M) = Module.finrank Q'.ResidueField (Q'.ResidueField ⊗[A] M) := by
  subst h; rfl

private lemma map_isRadical {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : φ.Smooth) (I : Ideal A)
    (hI : I.IsRadical) : (I.map φ).IsRadical := by
  let _ := φ.toAlgebra
  have : Algebra.Smooth A B := hφ
  have : IsReduced (A ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).1 hI
  have : IsReduced ((A ⧸ I) ⊗[A] B) := ReducednessUnderSmoothMaps.isReduced_of_smooth (A := A ⧸ I)
  let e : B ⧸ I.map (algebraMap A B) ≃+* (A ⧸ I) ⊗[A] B :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toRingEquiv.trans
      (Algebra.TensorProduct.comm A B (A ⧸ I)).toRingEquiv
  have : IsReduced (B ⧸ I.map (algebraMap A B)) := isReduced_of_injective e.toRingHom e.injective
  exact (Ideal.isRadical_iff_quotient_reduced _).2 this

private lemma ISj_map_eq [PerfectField k] {j : ℕ} (R : FunctorialBlowupTower k j) (W Y : Desingularization.Functorial.Variety k) [IsAffine W.scheme] [IsAffine Y.scheme]
    (b : SmoothMorphism Y W) : (singularLocusIdeal R W).map b.f.appTop.hom = singularLocusIdeal R Y := by
  have hW : IsAffine W.scheme := inferInstance
  have hY : IsAffine Y.scheme := inferInstance
  have hsing := singularLocus_eq_preimage_smooth R b
  have hnat : ∀ q : Y.scheme, (Y.scheme.toSpecΓ q).asIdeal.comap b.f.appTop.hom = (W.scheme.toSpecΓ (b.f q)).asIdeal := by
    intro q
    rw [toSpecΓ_eq Y hY, toSpecΓ_eq W hW]
    exact comap_primeAt hW hY b q
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, ISj_eq, PrimeSpectrum.mem_vanishingIdeal]
    rintro _ ⟨q, hq, rfl⟩
    show f ∈ (Y.scheme.toSpecΓ q).asIdeal.comap b.f.appTop.hom
    rw [hnat]
    rw [ISj_eq, PrimeSpectrum.mem_vanishingIdeal] at hf
    have hq' : b.f q ∈ R.singularImage W := by
      rw [hsing] at hq
      exact hq
    exact hf _ ⟨b.f q, hq', rfl⟩
  · have hrad : ((singularLocusIdeal R W).map b.f.appTop.hom).IsRadical :=
      map_isRadical _ (HasRingHomProperty.appTop (P := @Smooth) b.f b.smooth) _ (isRadical_towerIdeal R W)
    rw [ISj_eq R Y, ← hrad.radical, ← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
    apply PrimeSpectrum.vanishingIdeal_anti_mono
    intro Q hQ
    obtain ⟨q, rfl⟩ := (Scheme.homeoOfIso (asIso Y.scheme.toSpecΓ)).surjective Q
    refine ⟨q, ?_, rfl⟩
    rw [hsing]
    have := (Y.scheme.toSpecΓ q).isPrime
    have h1 : (⟨(Y.scheme.toSpecΓ q).asIdeal.comap b.f.appTop.hom, inferInstance⟩ : PrimeSpectrum Γ(W.scheme, ⊤)) ∈
        PrimeSpectrum.zeroLocus (singularLocusIdeal R W : Set Γ(W.scheme, ⊤)) := by
      rw [PrimeSpectrum.mem_zeroLocus]
      intro f hf
      exact Ideal.mem_comap.2 ((PrimeSpectrum.mem_zeroLocus _ _).1 hQ (Ideal.mem_map_of_mem _ hf))
    rw [zeroLocus_towerIdeal] at h1
    obtain ⟨x, hx, hxe⟩ := h1
    have hxq : x = b.f q := by
      apply (Scheme.homeoOfIso (asIso W.scheme.toSpecΓ)).injective
      show W.scheme.toSpecΓ x = W.scheme.toSpecΓ (b.f q)
      apply PrimeSpectrum.ext
      rw [← hnat]
      exact congrArg PrimeSpectrum.asIdeal hxe
    show b.f q ∈ R.singularImage W
    rw [← hxq]
    exact hx

private lemma per_map [PerfectField k] {j : ℕ} (R : FunctorialBlowupTower k j) (W Y : Desingularization.Functorial.Variety k) (w : W.scheme) (hW : IsAffine W.scheme)
    (hIS : singularLocusIdeal R W = (primeOfPoint W hW w).asIdeal) (hY : IsAffine Y.scheme) (y : Y.scheme) (hy : R.IsGenericSingularPoint Y y)
    (b : SmoothMorphism Y W) (hb : b.f y = w) (hmapI : (singularLocusIdeal R W).map b.f.appTop.hom = singularLocusIdeal R Y) :
    ∃ r ∉ (primeOfPoint Y hY y).asIdeal, ∃ l : ℕ,
      (letI := b.f.appTop.hom.toAlgebra
       Module.Free (Localization.Away r) (LocalizedModule.Away r Ω[Γ(Y.scheme, ⊤)⁄Γ(W.scheme, ⊤)]) ∧
       Module.finrank (Localization.Away r) (LocalizedModule.Away r Ω[Γ(Y.scheme, ⊤)⁄Γ(W.scheme, ⊤)]) = l) ∧
      Module.finrank (primeOfPoint Y hY y).asIdeal.ResidueField
          ((primeOfPoint Y hY y).asIdeal.ResidueField ⊗[Γ(Y.scheme, ⊤)] Ω[Γ(Y.scheme, ⊤)⁄k]) =
        Module.finrank (primeOfPoint W hW w).asIdeal.ResidueField
          ((primeOfPoint W hW w).asIdeal.ResidueField ⊗[Γ(W.scheme, ⊤)] Ω[Γ(W.scheme, ⊤)⁄k]) + l ∧
      (Finite (primeOfPoint Y hY y).asIdeal.ResidueField → l = 0) := by
  let _ := b.f.appTop.hom.toAlgebra
  have : IsAffine W.scheme := hW
  have : IsAffine Y.scheme := hY
  have : Algebra.Smooth Γ(W.scheme, ⊤) Γ(Y.scheme, ⊤) := HasRingHomProperty.appTop (P := @Smooth) b.f b.smooth
  have : IsScalarTower k Γ(W.scheme, ⊤) Γ(Y.scheme, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun c => ((baseAlgHom b).commutes c).symm
  have : Algebra.FiniteType k Γ(Y.scheme, ⊤) := finiteType_base Y
  have hcomap : ((primeOfPoint Y hY y).asIdeal).comap (algebraMap Γ(W.scheme, ⊤) Γ(Y.scheme, ⊤)) =
      (primeOfPoint W hW w).asIdeal := by
    rw [← hb]
    exact comap_primeAt hW hY b y
  obtain ⟨r, hr, hF, hrk⟩ := exists_free_away (M := Ω[Γ(Y.scheme, ⊤)⁄Γ(W.scheme, ⊤)]) (primeOfPoint Y hY y).asIdeal
  refine ⟨r, hr, _, ⟨hF, hrk⟩, ?_, ?_⟩
  · rw [finrank_residue k Γ(W.scheme, ⊤) Γ(Y.scheme, ⊤) (primeOfPoint Y hY y).asIdeal,
      finrank_congr_prime _ _ _ hcomap]
  · intro hfin
    have : Subsingleton ((primeOfPoint Y hY y).asIdeal.ResidueField ⊗[Γ(Y.scheme, ⊤)] Ω[Γ(Y.scheme, ⊤)⁄Γ(W.scheme, ⊤)]) := by
      refine kaehler_residue_subsingleton (primeOfPoint Y hY y).asIdeal fun x hx => ?_
      rw [hcomap, ← hIS]
      change ∃ u ∉ (primeOfPoint Y hY y).asIdeal, u * x ∈ (singularLocusIdeal R W).map b.f.appTop.hom
      rw [hmapI]
      exact exists_mul_mem (isRadical_towerIdeal R Y) (minimal_of_generators R Y hY y hy) hx
    exact Module.finrank_zero_of_subsingleton

private lemma per_map_gen [PerfectField k] (W Y : Desingularization.Functorial.Variety k) (hW : IsAffine W.scheme) (y : Y.scheme) (hY : IsAffine Y.scheme) (b : SmoothMorphism Y W)
    (r s : Γ(Y.scheme, ⊤)) (hs : s ∉ (primeOfPoint Y hY y).asIdeal) (l : ℕ)
    [Algebra (Localization.Away r) (Localization.Away s)]
    [IsScalarTower Γ(Y.scheme, ⊤) (Localization.Away r) (Localization.Away s)]
    (hfree : letI := b.f.appTop.hom.toAlgebra
      Module.Free (Localization.Away r) (LocalizedModule.Away r Ω[Γ(Y.scheme, ⊤)⁄Γ(W.scheme, ⊤)]) ∧
      Module.finrank (Localization.Away r) (LocalizedModule.Away r Ω[Γ(Y.scheme, ⊤)⁄Γ(W.scheme, ⊤)]) = l) :
    letI : Algebra Γ(W.scheme, ⊤) (Localization.Away s) :=
      ((algebraMap Γ(Y.scheme, ⊤) (Localization.Away s)).comp b.f.appTop.hom).toAlgebra
    Algebra.Smooth Γ(W.scheme, ⊤) (Localization.Away s) ∧ Module.Free (Localization.Away s) Ω[Localization.Away s⁄Γ(W.scheme, ⊤)] ∧
      Module.finrank (Localization.Away s) Ω[Localization.Away s⁄Γ(W.scheme, ⊤)] = l := by
  have : IsAffine W.scheme := hW
  have : IsAffine Y.scheme := hY
  have : Nontrivial (Localization.Away s) := nontrivial_away_base (primeOfPoint Y hY y).asIdeal hs
  exact exists_generators_per_map b.f.appTop.hom.toAlgebra
    ((algebraMap Γ(Y.scheme, ⊤) (Localization.Away s)).comp b.f.appTop.hom).toAlgebra rfl r s
    (HasRingHomProperty.appTop (P := @Smooth) b.f b.smooth) l hfree

theorem base_data_of_smooth_pair : CommonSmoothChartOfSmoothPair.{u} := by
  unfold CommonSmoothChartOfSmoothPair
  intro k _ _ p _ _ j R W w hW hw hIS Y hY y hy b₁ b₂ h₁ h₂
  have : IsAffine W.scheme := hW
  have : IsAffine Y.scheme := hY
  obtain ⟨r₁, hr₁, l₁, hf₁, hs₁, hz₁⟩ := per_map R W Y w hW hIS hY y hy b₁ h₁ (ISj_map_eq R W Y b₁)
  obtain ⟨r₂, hr₂, l₂, hf₂, hs₂, hz₂⟩ := per_map R W Y w hW hIS hY y hy b₂ h₂ (ISj_map_eq R W Y b₂)
  have hl : l₂ = l₁ := by omega
  have hs : r₁ * r₂ ∉ (primeOfPoint Y hY y).asIdeal := fun h =>
    ((primeOfPoint Y hY y).isPrime.mem_or_mem h).elim hr₁ hr₂
  refine ⟨finiteType_base Y, isReduced_base Y, ⟨baseAlgHom b₁, baseAlgHom b₂, baseAlgHom_toRingHom b₁, baseAlgHom_toRingHom b₂⟩, r₁ * r₂, l₁, hs, ?_, ?_⟩
  · by_cases hfin : Finite (primeOfPoint Y hY y).asIdeal.ResidueField
    · exact Or.inl (hz₁ hfin)
    · exact Or.inr (not_finite_iff_infinite.mp hfin)
  · intro b hb
    rcases hb with rfl | rfl
    · let _ : Algebra (Localization.Away r₁) (Localization.Away (r₁ * r₂)) :=
        (IsLocalization.Away.awayToAwayRight r₁ r₂).toAlgebra
      have : IsScalarTower Γ(Y.scheme, ⊤) (Localization.Away r₁) (Localization.Away (r₁ * r₂)) :=
        IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.awayToAwayRight_eq r₁ r₂ x).symm
      exact per_map_gen W Y hW y hY b r₁ (r₁ * r₂) hs l₁ hf₁
    · let _ : Algebra (Localization.Away r₂) (Localization.Away (r₁ * r₂)) :=
        (IsLocalization.Away.awayToAwayLeft r₂ r₁).toAlgebra
      have : IsScalarTower Γ(Y.scheme, ⊤) (Localization.Away r₂) (Localization.Away (r₁ * r₂)) :=
        IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.awayToAwayLeft_eq r₂ r₁ x).symm
      rw [← hl]
      exact per_map_gen W Y hW y hY b r₂ (r₁ * r₂) hs l₂ hf₂

end Desingularization.FunctorialResolution.SmoothPairIndependence
