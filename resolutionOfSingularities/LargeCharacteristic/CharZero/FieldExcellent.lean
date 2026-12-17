import LargeCharacteristic.Excellent.FieldExcellent
import LargeCharacteristic.Excellent.RegularLocus
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.Foundations.FiniteAlgebraProduct
import LargeCharacteristic.CharZero.FieldExcellentFibre
import LargeCharacteristic.CharZero.FieldExcellentRegular

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology IsLocalRing

namespace LargeCharacteristic.CharZero

private lemma fieldExcellent_isRegularLocalRing_comap {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (Y : Ideal S) [Y.IsPrime]
    (h : IsRegularLocalRing (Localization.AtPrime (Y.comap e))) :
    IsRegularLocalRing (Localization.AtPrime Y) := by
  have hM : (Y.comap e).primeCompl.map e.toMonoidHom = Y.primeCompl := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hs
      refine ⟨e.symm s, ?_, by simp⟩
      show e.symm s ∉ Y.comap e
      rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
      exact hs
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (Y.comap e))
      (Localization.AtPrime Y) e hM)

private lemma fieldExcellent_isRegularRing_of_isLocalization {E T : Type*} [CommRing E]
    [CommRing T] [Algebra E T] [IsNoetherianRing E] (M : Submonoid E) [IsLocalization M T]
    (h : ∀ (Y : Ideal E) [Y.IsPrime], Disjoint (M : Set E) (Y : Set E) →
      IsRegularLocalRing (Localization.AtPrime Y)) : IsRegularRing T := by
  have : IsNoetherianRing T := IsLocalization.isNoetherianRing M T inferInstance
  rw [isRegularRing_iff]
  intro Y' _
  obtain ⟨hY, hd⟩ := (IsLocalization.isPrime_iff_isPrime_disjoint (M := M) (S := T) Y').mp ‹_›
  have hreg := h (Y'.comap (algebraMap E T)) hd
  have : IsLocalization.AtPrime (Localization.AtPrime Y') (Y'.comap (algebraMap E T)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := M) (p := Y') _
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv
    (Y'.comap (algebraMap E T)).primeCompl (Localization.AtPrime (Y'.comap (algebraMap E T)))
    (Localization.AtPrime Y')).toRingEquiv

set_option maxHeartbeats 1000000 in

private lemma fieldExcellent_regular_core {k O B : Type*} [Field k] [CharZero k] [CommRing O]
    [IsLocalRing O] [IsNoetherianRing O] [CommRing B] [IsDomain B] [Algebra O B]
    [Module.Finite O B] [Algebra k B] [Algebra.EssFiniteType k B]
    (Y : Ideal (TensorProduct O (AdicCompletion (maximalIdeal O) O) B)) [Y.IsPrime]
    (hY : ∀ b : B, (1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] b ∈ Y → b = 0) :
    IsRegularLocalRing (Localization.AtPrime Y) := by
  classical
  obtain ⟨n, hn, hYn⟩ := Ideal.exists_le_maximal Y (Ideal.IsPrime.ne_top ‹_›)
  obtain ⟨φ, hφ⟩ := finiteAlgebra_localization_equiv_adicCompletion (V₀ := O) (E₀ := B) ⟨n, hn⟩
  set n₀ : Ideal B := n.comap (Algebra.TensorProduct.includeRight :
    B →ₐ[O] TensorProduct O (AdicCompletion (maximalIdeal O) O) B).toRingHom with hn₀
  have hdisj : Disjoint (n.primeCompl : Set (TensorProduct O (AdicCompletion (maximalIdeal O) O) B))
      (Y : Set _) := by
    rw [Set.disjoint_left]
    intro s hs hsY
    exact hs (hYn hsY)
  have hY₁ : (Y.map (algebraMap _ (Localization.AtPrime n))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint n.primeCompl _ Y ‹_› hdisj
  have hc₁ : (Y.map (algebraMap _ (Localization.AtPrime n))).comap
      (algebraMap _ (Localization.AtPrime n)) = Y :=
    IsLocalization.under_map_of_isPrime_disjoint n.primeCompl _ ‹_› hdisj

  have hy : ((Y.map (algebraMap _ (Localization.AtPrime n))).comap
      (φ.symm : AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀)
        →+* Localization.AtPrime n)).comap
      (algebraMap (Localization.AtPrime n₀)
        (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀))) = ⊥ := by
    refine le_bot_iff.mp fun o ho => ?_
    obtain ⟨⟨e₀, s⟩, rfl⟩ := IsLocalization.mk'_surjective n₀.primeCompl o
    dsimp only at ho ⊢
    have h1 : algebraMap (Localization.AtPrime n₀)
        (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀))
        (algebraMap B (Localization.AtPrime n₀) e₀) ∈ (Y.map (algebraMap _ (Localization.AtPrime n))).comap
          (φ.symm : AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀)
            →+* Localization.AtPrime n) := by
      rw [← IsLocalization.mk'_spec (Localization.AtPrime n₀) e₀ s, map_mul]
      exact Ideal.mul_mem_right _ _ ho
    have h2 : algebraMap (Localization.AtPrime n₀)
        (AdicCompletion (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀))
        (algebraMap B (Localization.AtPrime n₀) e₀) =
        φ (algebraMap _ (Localization.AtPrime n) ((1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] e₀)) :=
      (hφ e₀).symm
    rw [h2, Ideal.mem_comap, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, ← Ideal.mem_comap,
      hc₁] at h1
    rw [hY e₀ h1, IsLocalization.mk'_zero]
    exact Ideal.zero_mem _
  have hreg := fieldExcellentFibre_isRegularLocalRing (k := k) (O := Localization.AtPrime n₀) ⊥ _ hy
  rw [Ideal.map_bot] at hreg
  have hreg' : IsRegularLocalRing (Localization.AtPrime ((Y.map (algebraMap _
      (Localization.AtPrime n))).comap (φ.symm : AdicCompletion (maximalIdeal (Localization.AtPrime n₀))
        (Localization.AtPrime n₀) →+* Localization.AtPrime n))) := by
    have := hreg
    exact IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot _)
  have hreg'' := fieldExcellent_isRegularLocalRing_comap φ.symm _ hreg'
  have hreg''' := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization n.primeCompl
      (Y.map (algebraMap _ (Localization.AtPrime n)))).symm.toRingEquiv
  have key : ∀ (I : Ideal (TensorProduct O (AdicCompletion (maximalIdeal O) O) B)) [I.IsPrime],
      I = Y → IsRegularLocalRing (Localization.AtPrime I) →
      IsRegularLocalRing (Localization.AtPrime Y) := by
    intro I _ hI
    subst hI
    exact id
  exact key _ hc₁ hreg'''

set_option maxHeartbeats 1000000 in

private lemma fieldExcellent_gRing_local {k O : Type u} [Field k] [CharZero k] [CommRing O]
    [IsLocalRing O] [Algebra k O] [Algebra.EssFiniteType k O] (P : Ideal O) [P.IsPrime]
    (L : Type u) [Field L] [Algebra O L] [Algebra P.ResidueField L]
    [IsScalarTower O P.ResidueField L] [FiniteDimensional P.ResidueField L] :
    IsRegularRing (TensorProduct O (AdicCompletion (maximalIdeal O) O) L) := by
  classical
  have : IsNoetherianRing O := Algebra.EssFiniteType.isNoetherianRing k O
  let : Algebra (O ⧸ P) L :=
    ((algebraMap P.ResidueField L).comp (algebraMap (O ⧸ P) P.ResidueField)).toAlgebra
  have : IsScalarTower (O ⧸ P) P.ResidueField L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower O (O ⧸ P) L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply O P.ResidueField L,
      IsScalarTower.algebraMap_apply O (O ⧸ P) P.ResidueField]
    rfl
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral (O ⧸ P) P.ResidueField L
  have : Algebra.IsIntegral O (O ⧸ P) :=
    Algebra.isIntegral_of_surjective Ideal.Quotient.mk_surjective
  have hbO : ∀ i, IsIntegral O (b i) := fun i => isIntegral_trans (b i) (hb i)

  set B : Subalgebra O L := Algebra.adjoin O (Set.range b) with hB
  have : Module.Finite O B := by
    have hfg := fg_adjoin_of_finite (Set.finite_range b) (by rintro _ ⟨i, rfl⟩; exact hbO i)
    exact Module.Finite.iff_fg.mpr hfg
  have hbB : ∀ i, b i ∈ B := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).mpr Subtype.val_injective
  have hfr : IsFractionRing B L := by
    refine IsFractionRing.of_field B L fun z => ?_
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (O ⧸ P))
      (Finset.univ : Finset s) (fun i => b.repr z i)
    choose a ha using fun i => hd i (Finset.mem_univ i)
    obtain ⟨d', hd'⟩ := Ideal.Quotient.mk_surjective (d : O ⧸ P)
    have hd'' : algebraMap O (O ⧸ P) d' = d := hd'
    have e1 : algebraMap O L d' =
        algebraMap P.ResidueField L (algebraMap (O ⧸ P) P.ResidueField d) := by
      rw [IsScalarTower.algebraMap_apply O P.ResidueField L,
        IsScalarTower.algebraMap_apply O (O ⧸ P) P.ResidueField, hd'']
    have hdne : algebraMap O L d' ≠ 0 := by
      rw [e1]
      refine (map_ne_zero_iff _ (algebraMap P.ResidueField L).injective).mpr ?_
      exact (map_ne_zero_iff _ (IsFractionRing.injective (O ⧸ P) P.ResidueField)).mpr
        (nonZeroDivisors.coe_ne_zero d)
    have hmem : algebraMap O L d' * z ∈ B := by
      rw [← b.sum_repr z, Finset.mul_sum]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (a i)
      have ha'' : algebraMap O (O ⧸ P) a' = a i := ha'
      have e2 : algebraMap O L a' =
          algebraMap P.ResidueField L (algebraMap (O ⧸ P) P.ResidueField (a i)) := by
        rw [IsScalarTower.algebraMap_apply O P.ResidueField L,
          IsScalarTower.algebraMap_apply O (O ⧸ P) P.ResidueField, ha'']
      have : algebraMap O L d' * (b.repr z i • b i) = a' • b i := by
        rw [Algebra.smul_def (b.repr z i) (b i), Algebra.smul_def a' (b i), ← mul_assoc, e1, e2, ha i,
          Algebra.smul_def, map_mul]
      rw [this]
      exact Subalgebra.smul_mem _ (hbB i) a'
    refine ⟨⟨_, hmem⟩, ⟨algebraMap O L d', B.algebraMap_mem d'⟩, ?_⟩
    show z = (algebraMap O L d' * z) / algebraMap O L d'
    rw [mul_div_cancel_left₀ _ hdne]

  let : Algebra k B := ((algebraMap O B).comp (algebraMap k O)).toAlgebra
  have : IsScalarTower k O B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType k B := Algebra.EssFiniteType.comp k O B

  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := Excellent.completionFacts_isNoetherianRing O
  have : IsNoetherianRing (TensorProduct O (AdicCompletion (maximalIdeal O) O) B) :=
    Algebra.FiniteType.isNoetherianRing (AdicCompletion (maximalIdeal O) O) _
  let eE : TensorProduct O (AdicCompletion (maximalIdeal O) O) B ≃+*
      TensorProduct O B (AdicCompletion (maximalIdeal O) O) :=
    (Algebra.TensorProduct.comm O (AdicCompletion (maximalIdeal O) O) B).toRingEquiv
  have : IsNoetherianRing (TensorProduct O B (AdicCompletion (maximalIdeal O) O)) :=
    isNoetherianRing_of_ringEquiv _ eE
  have hT : IsRegularRing
      (TensorProduct B (TensorProduct O B (AdicCompletion (maximalIdeal O) O)) L) := by
    have hloc := IsLocalization.tensor (R := B)
      (S := TensorProduct O B (AdicCompletion (maximalIdeal O) O)) (A := L) (nonZeroDivisors B)
    refine fieldExcellent_isRegularRing_of_isLocalization
      (Algebra.algebraMapSubmonoid (TensorProduct O B (AdicCompletion (maximalIdeal O) O))
        (nonZeroDivisors B)) fun Y _ hdisj => ?_
    refine fieldExcellent_isRegularLocalRing_comap eE Y
      (fieldExcellent_regular_core (k := k) (Y.comap eE) fun x hx => ?_)
    by_contra hx0
    rw [Ideal.mem_comap] at hx
    have hx' : eE ((1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] x) =
        algebraMap B (TensorProduct O B (AdicCompletion (maximalIdeal O) O)) x := rfl
    rw [hx'] at hx
    exact Set.disjoint_left.mp hdisj
      (Algebra.mem_algebraMapSubmonoid_of_mem (⟨x, mem_nonZeroDivisors_of_ne_zero hx0⟩ :
        nonZeroDivisors B)) hx
  exact IsRegularRing.of_ringEquiv
    ((Algebra.TensorProduct.comm B (TensorProduct O B (AdicCompletion (maximalIdeal O) O)) L).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange O B B L (AdicCompletion (maximalIdeal O) O)).toRingEquiv.trans
        (Algebra.TensorProduct.comm O L (AdicCompletion (maximalIdeal O) O)).toRingEquiv))

theorem fieldExcellent_isGRing {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : IsGRing A := by
  intro x _ P _ L _ _ _ _ _
  have : Algebra.EssFiniteType A (Localization.AtPrime x) :=
    Algebra.EssFiniteType.of_isLocalization _ x.primeCompl
  have : Algebra.EssFiniteType k (Localization.AtPrime x) :=
    Algebra.EssFiniteType.comp k A (Localization.AtPrime x)
  exact fieldExcellent_gRing_local (k := k) P L

theorem fieldExcellent_isJTwoRing {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : IsJTwoRing A := by
  intro B _ _ _
  let : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) inferInstance
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k B)
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨b, hbz, hb⟩ := fieldExcellentRegular_away (k := k) f.toRingHom hf z.asIdeal hz
  exact ⟨PrimeSpectrum.basicOpen b, fun y hy => hb y.asIdeal hy, PrimeSpectrum.isOpen_basicOpen,
    hbz⟩

theorem isExcellentRing_of_finiteType_field {k A : Type u} [Field k] [CharZero k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] : IsExcellentRing A :=
  ⟨Algebra.FiniteType.isNoetherianRing k A, fieldExcellent_isGRing (k := k),
    fieldExcellent_isJTwoRing (k := k), Excellent.fieldExcellent_isUniversallyCatenaryRing (k := k)⟩

theorem isExcellentScheme_of_locallyOfFiniteType {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] :
    IsExcellentScheme X := by
  intro x
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := (⊤ : X.Opens)) trivial
  let : Algebra k Γ(X, V) := (baseRingHom f ⟨V, hV⟩).toAlgebra
  have : Algebra.FiniteType k Γ(X, V) := finiteType_affineOpen f inferInstance ⟨V, hV⟩
  exact ⟨⟨V, hV⟩, hxV, isExcellentRing_of_finiteType_field (k := k)⟩

theorem isOpen_regularLocus {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] :
    IsOpen {x : X | IsRegularLocalRing (X.presheaf.stalk x)} :=
  Excellent.isOpen_regularLocus_of_isExcellentScheme (isExcellentScheme_of_locallyOfFiniteType f)

end LargeCharacteristic.CharZero

end
