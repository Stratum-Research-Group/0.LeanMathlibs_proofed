import Desingularization.Statements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization

def HasFFiniteResidueFields (A : Type u) [CommRing A] : Prop :=
  ∀ (P : Ideal A) [P.IsPrime] (p : ℕ) [Fact p.Prime] [CharP P.ResidueField p],
    (frobenius P.ResidueField p).Finite

def FiniteTypeQuasiExcellentTheorem : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B],
    IsQuasiExcellentRing A → HasFFiniteResidueFields A → IsQuasiExcellentRing B

def ResidueFieldFiniteGenerationTheorem : Prop :=
  ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X),
    letI := (f.residueFieldMap x).hom.toAlgebra
    (⊤ : IntermediateField (Y.residueField (f x)) (X.residueField x)).FG

def FFiniteFiniteGenerationTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type u) [Field k] [Field K] [CharP k p] [CharP K p] [Algebra k K],
    (⊤ : IntermediateField k K).FG → (frobenius k p).Finite → (frobenius K p).Finite

def SingularLocusClosedTheorem : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], IsQuasiExcellent X → IsClosed (singularLocus X)

theorem frobenius_finite_of_ringEquiv {p : ℕ} [Fact p.Prime] {K L : Type u} [Field K] [Field L] [CharP K p]
    [CharP L p] (e : K ≃+* L) (h : (frobenius K p).Finite) : (frobenius L p).Finite := by
  have he : frobenius L p = ((e : K →+* L).comp (frobenius K p)).comp (e.symm : L →+* K) := by
    ext y
    simp [frobenius_def, map_pow]
  rw [he]
  exact ((RingHom.Finite.of_surjective _ e.surjective).comp h).comp
    (RingHom.Finite.of_surjective _ e.symm.surjective)

theorem hasFFiniteResidueFields_of_spec (R : Type u) [CommRing R]
    (h : ∀ x : Spec (CommRingCat.of R), HasFFiniteResidueFieldAt _ x) : HasFFiniteResidueFields R := by
  intro P _ p _ _
  let x : Spec (CommRingCat.of R) := ⟨P, inferInstance⟩
  let e := (Scheme.Spec.residueFieldIso (CommRingCat.of R) x).commRingCatIsoToRingEquiv
  have : CharP ((Spec (CommRingCat.of R)).residueField x) p := (e : _ →+* P.ResidueField).charP e.injective p
  exact frobenius_finite_of_ringEquiv e (h x p)

theorem hasFFiniteResidueFieldAt_of_lft (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u}) {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hY : ∀ y : Y, HasFFiniteResidueFieldAt Y y) (x : X) : HasFFiniteResidueFieldAt X x := by
  intro p _ _
  have : CharP (Y.residueField (f x)) p :=
    (f.residueFieldMap x).hom.charP (f.residueFieldMap x).hom.injective p
  let _ := (f.residueFieldMap x).hom.toAlgebra
  exact hF p _ _ (hG X Y f x) (hY (f x) p)

theorem hasFFiniteResidueFieldAt_spec_field (K : Type u) [Field K]
    (hK : ∀ (p : ℕ) [Fact p.Prime] [CharP K p], (frobenius K p).Finite) (x : Spec (CommRingCat.of K)) :
    HasFFiniteResidueFieldAt _ x := by
  intro p _ _
  have : x.asIdeal.IsPrime := x.isPrime
  have : x.asIdeal.IsMaximal := by rw [x.asIdeal.eq_bot_of_prime]; exact Ideal.bot_isMaximal
  let e := (Scheme.Spec.residueFieldIso (CommRingCat.of K) x).commRingCatIsoToRingEquiv
  let g : K →+* (Spec (CommRingCat.of K)).residueField x :=
    (e.symm : x.asIdeal.ResidueField →+* _).comp (algebraMap K x.asIdeal.ResidueField)
  have hg : Function.Bijective g :=
    ⟨g.injective, e.symm.surjective.comp x.asIdeal.algebraMap_residueField_surjective⟩
  have : CharP K p := g.charP g.injective p
  exact frobenius_finite_of_ringEquiv (RingEquiv.ofBijective g hg) (hK p)

theorem isNoetherian_of_lft {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f] : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact {}

theorem isQuasiExcellent_of_lft (hQ : FiniteTypeQuasiExcellentTheorem.{u}) {R : Type u} [CommRing R]
    (hR : IsQuasiExcellentRing R) (hF : HasFFiniteResidueFields R) {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] : IsQuasiExcellent X := by
  intro x
  obtain ⟨V, hV, hxV, -⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) (show x ∈ (⊤ : X.Opens) from trivial)
  refine ⟨⟨V, hV⟩, hxV, ?_⟩
  have hft := HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ (fun _ _ => trivial)
  let e := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm
  let φ : R →+* Γ(X, V) := (f.appLE ⊤ V (fun _ _ => trivial)).hom.comp (e : R →+* _)
  have hφ : φ.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _ e.surjective)
  let _ := φ.toAlgebra
  have : Algebra.FiniteType R Γ(X, V) := hφ
  exact hQ R Γ(X, V) hR hF

theorem interior_singularLocus_eq_empty (X : Scheme.{u}) [IsReduced X] : interior (singularLocus X) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have hZ := irreducibleComponent_mem_irreducibleComponents x
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have hgen := hirr.isGenericPoint_genericPoint_closure
  rw [isClosed_irreducibleComponent.closure_eq] at hgen
  have hsp : hirr.genericPoint ⤳ x := hgen.specializes mem_irreducibleComponent
  have hη : hirr.genericPoint ∈ interior (singularLocus X) := hsp.mem_open isOpen_interior hx
  have hF : IsField (X.presheaf.stalk hirr.genericPoint) :=
    isField_stalk_of_closure_mem_irreducibleComponents X _ (by rw [isGenericPoint_def.mp hgen]; exact hZ)
  let _ := hF.toField
  exact interior_subset hη inferInstance

theorem logResolutionOver_of (hS : StrictLogResolutionTheorem.{u}) (hQ : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hF : FFiniteFiniteGenerationTheorem.{u})
    (R : Type u) [CommRing R] (hR : IsQuasiExcellentRing R)
    (hRF : ∀ x : Spec (CommRingCat.of R), HasFFiniteResidueFieldAt _ x) : LogResolutionOver R := by
  intro X f _ _ _ _ B hSB hB
  have : IsNoetherianRing R := hR.1
  have : IsNoetherian X := isNoetherian_of_lft f
  obtain ⟨J, W, π, h⟩ := hS X (isQuasiExcellent_of_lft hQ hR (hasFFiniteResidueFields_of_spec R hRF) f)
    inferInstance B hSB hB (fun x _ => hasFFiniteResidueFieldAt_of_lft hG hF f hRF x)
  exact ⟨J, W, π, h⟩

theorem resolutionOver_of (hS : StrictLogResolutionTheorem.{u}) (hQ : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hF : FFiniteFiniteGenerationTheorem.{u})
    (hC : SingularLocusClosedTheorem.{u}) (R : Type u) [CommRing R] (hR : IsQuasiExcellentRing R)
    (hRF : ∀ x : Spec (CommRingCat.of R), HasFFiniteResidueFieldAt _ x) : ResolutionOver R := by
  intro X f _ _ _ _
  have : IsNoetherianRing R := hR.1
  have : IsNoetherian X := isNoetherian_of_lft f
  let S : TopologicalSpace.Closeds X :=
    ⟨singularLocus X, hC X (isQuasiExcellent_of_lft hQ hR (hasFFiniteResidueFields_of_spec R hRF) f)⟩
  obtain ⟨J, W, π, h⟩ :=
    logResolutionOver_of hS hQ hG hF R hR hRF X f S (fun _ h => h) (interior_singularLocus_eq_empty X)
  exact ⟨S, J, W, π, rfl, h⟩

theorem logResolutionOverQuasiExcellent_of (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u}) : LogResolutionOverQuasiExcellent.{u} :=
  fun R _ hR hRF => logResolutionOver_of hS hQ hG hF R hR hRF

theorem logResolutionOver_of_finiteType {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : φ.FiniteType) (h : LogResolutionOver R) : LogResolutionOver S := by
  intro X f _ _ _ _ B hSB hB
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φ)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hφ
  exact h X (f ≫ Spec.map (CommRingCat.ofHom φ)) B hSB hB

theorem resolutionOver_of_finiteType {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : φ.FiniteType) (h : ResolutionOver R) : ResolutionOver S := by
  intro X f _ _ _ _
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φ)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hφ
  exact h X (f ≫ Spec.map (CommRingCat.ofHom φ))

private theorem hasFFiniteResidueFieldAt_spec_perfectField (K : Type u) [Field K] [PerfectField K]
    (x : Spec (CommRingCat.of K)) : HasFFiniteResidueFieldAt _ x :=
  hasFFiniteResidueFieldAt_spec_field K (fun q _ _ => RingHom.Finite.of_surjective _ (bijective_frobenius K q).2) x

theorem logResolutionPerfectCharP_of (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u})
    (hk : ∀ (K : Type u) [Field K] [PerfectField K], IsQuasiExcellentRing K) : LogResolutionPerfectCharP.{u} :=
  fun k _ _ _ _ _ => logResolutionOver_of hS hQ hG hF k (hk k) (hasFFiniteResidueFieldAt_spec_perfectField k)

theorem resolutionPerfectCharP_of (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u}) (hC : SingularLocusClosedTheorem.{u})
    (hk : ∀ (K : Type u) [Field K] [PerfectField K], IsQuasiExcellentRing K) : ResolutionPerfectCharP.{u} :=
  fun k _ _ _ _ _ => resolutionOver_of hS hQ hG hF hC k (hk k) (hasFFiniteResidueFieldAt_spec_perfectField k)

theorem logResolutionCharZeroField_of (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u})
    (hk : ∀ (K : Type u) [Field K] [PerfectField K], IsQuasiExcellentRing K) : LogResolutionCharZeroField.{u} :=
  fun k _ _ => logResolutionOver_of hS hQ hG hF k (hk k) (hasFFiniteResidueFieldAt_spec_perfectField k)

theorem resolutionCharZeroField_of (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u}) (hC : SingularLocusClosedTheorem.{u})
    (hk : ∀ (K : Type u) [Field K] [PerfectField K], IsQuasiExcellentRing K) : ResolutionCharZeroField.{u} :=
  fun k _ _ => resolutionOver_of hS hQ hG hF hC k (hk k) (hasFFiniteResidueFieldAt_spec_perfectField k)

theorem logResolutionNumberField_of_charZeroField (h : LogResolutionCharZeroField.{u}) :
    LogResolutionNumberField.{u} :=
  fun K _ _ => h K

theorem resolutionNumberField_of_charZeroField (h : ResolutionCharZeroField.{u}) : ResolutionNumberField.{u} :=
  fun K _ _ => h K

theorem hasFFiniteResidueFieldAt_spec_fFinite (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]
    (hK : (frobenius K p).Finite) (x : Spec (CommRingCat.of K)) : HasFFiniteResidueFieldAt _ x := by
  refine hasFFiniteResidueFieldAt_spec_field K (fun q _ _ => ?_) x
  obtain rfl := CharP.eq K ‹CharP K p› ‹CharP K q›
  exact hK

theorem logResolutionFFiniteField_of (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u})
    (hk : ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p], (frobenius K p).Finite →
      IsQuasiExcellentRing K) : LogResolutionFFiniteField.{u} :=
  fun k _ p _ _ h => logResolutionOver_of hS hQ hG hF k (hk p k h) (hasFFiniteResidueFieldAt_spec_fFinite p k h)

theorem resolutionFFiniteField_of (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u}) (hC : SingularLocusClosedTheorem.{u})
    (hk : ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p], (frobenius K p).Finite →
      IsQuasiExcellentRing K) : ResolutionFFiniteField.{u} :=
  fun k _ p _ _ h => resolutionOver_of hS hQ hG hF hC k (hk p k h) (hasFFiniteResidueFieldAt_spec_fFinite p k h)

theorem logResolutionInt_of (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u}) (hZ : IsQuasiExcellentRing (ULift.{u} ℤ))
    (hZF : ∀ x : Spec (CommRingCat.of (ULift.{u} ℤ)), HasFFiniteResidueFieldAt _ x) : LogResolutionInt.{u} :=
  logResolutionOver_of hS hQ hG hF _ hZ hZF

theorem resolutionInt_of (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u}) (hC : SingularLocusClosedTheorem.{u})
    (hZ : IsQuasiExcellentRing (ULift.{u} ℤ))
    (hZF : ∀ x : Spec (CommRingCat.of (ULift.{u} ℤ)), HasFFiniteResidueFieldAt _ x) : ResolutionInt.{u} :=
  resolutionOver_of hS hQ hG hF hC _ hZ hZF

theorem ringOfIntegers_finiteType (K : Type u) [Field K] [NumberField K] :
    ((algebraMap ℤ (NumberField.RingOfIntegers K)).comp
      (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom).FiniteType :=
  (RingHom.finiteType_algebraMap.mpr inferInstance).comp
    (RingHom.FiniteType.of_surjective _ ULift.ringEquiv.surjective)

theorem logResolutionRingOfIntegers_of_int (h : LogResolutionInt.{u}) : LogResolutionRingOfIntegers.{u} :=
  fun K _ _ => logResolutionOver_of_finiteType _ (ringOfIntegers_finiteType K) h

theorem resolutionRingOfIntegers_of_int (h : ResolutionInt.{u}) : ResolutionRingOfIntegers.{u} :=
  fun K _ _ => resolutionOver_of_finiteType _ (ringOfIntegers_finiteType K) h

def CompleteDVRQuasiExcellentTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CharP (IsLocalRing.ResidueField O) p], IsAdicComplete (IsLocalRing.maximalIdeal O) O →
    (frobenius (IsLocalRing.ResidueField O) p).Finite →
    ∀ (B : Type u) [CommRing B] [Algebra O B] [Algebra.FiniteType O B], IsQuasiExcellentRing B

section

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

theorem wittVector_maximalIdeal :
    IsLocalRing.maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p)

omit [PerfectRing k p] in
theorem wittVector_charZero : CharZero (WittVector p k) := by
  rcases CharP.char_is_prime_or_zero (WittVector p k) (ringChar (WittVector p k)) with hq | hq
  · exfalso
    have h0 : ((ringChar (WittVector p k) : ℕ) : WittVector p k) = 0 := ringChar.Nat.cast_ringChar
    have h1 : ((ringChar (WittVector p k) : ℕ) : k) = 0 := by
      rw [← map_natCast (WittVector.constantCoeff (p := p) (R := k)), h0, map_zero]
    have hpq : p = ringChar (WittVector p k) :=
      (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq).mp ((CharP.cast_eq_zero_iff k p _).mp h1)
    rw [← hpq] at h0
    exact (WittVector.irreducible p (k := k)).ne_zero h0
  · have : CharP (WittVector p k) 0 := ringChar.of_eq hq
    exact CharP.charP_to_charZero _

noncomputable def wittVectorQuotientEquiv (P : Ideal (WittVector p k))
    (hP : P = Ideal.span {(p : WittVector p k)}) : WittVector p k ⧸ P ≃+* k :=
  (Ideal.quotEquivOfEq hP).trans WittVector.quotientPEquiv

noncomputable def wittVectorResidueFieldEquiv : IsLocalRing.ResidueField (WittVector p k) ≃+* k :=
  wittVectorQuotientEquiv p k _ (wittVector_maximalIdeal p k)

theorem isQuasiExcellentRing_wittVector (hO : CompleteDVRQuasiExcellentTheorem.{u}) :
    IsQuasiExcellentRing (WittVector p k) := by
  have := wittVector_charZero p k
  let e := wittVectorResidueFieldEquiv p k
  have : CharP (IsLocalRing.ResidueField (WittVector p k)) p := (e : _ →+* k).charP e.injective p
  have hc : IsAdicComplete (IsLocalRing.maximalIdeal (WittVector p k)) (WittVector p k) := by
    rw [wittVector_maximalIdeal]
    infer_instance
  exact hO p (WittVector p k) hc
    (frobenius_finite_of_ringEquiv e.symm (RingHom.Finite.of_surjective _ (bijective_frobenius k p).2))
    (WittVector p k)

theorem hasFFiniteResidueFieldAt_spec_wittVector (x : Spec (CommRingCat.of (WittVector p k))) :
    HasFFiniteResidueFieldAt _ x := by
  intro q _ _
  have : x.asIdeal.IsPrime := x.isPrime
  let eS : (Spec (CommRingCat.of (WittVector p k))).residueField x ≃+* x.asIdeal.ResidueField :=
    (Scheme.Spec.residueFieldIso (CommRingCat.of (WittVector p k)) x).commRingCatIsoToRingEquiv
  have hq : (q : WittVector p k) ∈ x.asIdeal := by
    rw [← Ideal.algebraMap_residueField_eq_zero, map_natCast, ← map_natCast eS.toRingHom,
      CharP.cast_eq_zero, map_zero]
  have hne : x.asIdeal ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hq
    have := wittVector_charZero p k
    exact (Fact.out : q.Prime).ne_zero (by exact_mod_cast hq)
  have hmax : x.asIdeal.IsMaximal := IsPrime.to_maximal_ideal hne
  have hP : x.asIdeal = Ideal.span {(p : WittVector p k)} := by
    rw [← wittVector_maximalIdeal]
    exact IsLocalRing.eq_maximalIdeal hmax
  let e1 : WittVector p k ⧸ x.asIdeal ≃+* x.asIdeal.ResidueField :=
    (Ideal.quotEquivOfEq (Ideal.ker_algebraMap_residueField x.asIdeal).symm).trans
      (RingHom.quotientKerEquivOfSurjective x.asIdeal.algebraMap_residueField_surjective)
  let e : k ≃+* (Spec (CommRingCat.of (WittVector p k))).residueField x :=
    ((wittVectorQuotientEquiv p k x.asIdeal hP).symm.trans e1).trans eS.symm
  have : CharP k q := (RingEquiv.toRingHom e).charP e.injective q
  obtain rfl := CharP.eq k ‹CharP k p› ‹CharP k q›
  exact frobenius_finite_of_ringEquiv e (RingHom.Finite.of_surjective _ (bijective_frobenius k p).2)

end

theorem logResolutionWittVectors_of (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u}) (hO : CompleteDVRQuasiExcellentTheorem.{u}) :
    LogResolutionWittVectors.{u} :=
  fun p _ k _ _ _ => logResolutionOver_of hS hQ hG hF _ (isQuasiExcellentRing_wittVector p k hO)
    (hasFFiniteResidueFieldAt_spec_wittVector p k)

theorem resolutionWittVectors_of (hS : StrictLogResolutionTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u}) (hC : SingularLocusClosedTheorem.{u})
    (hO : CompleteDVRQuasiExcellentTheorem.{u}) : ResolutionWittVectors.{u} :=
  fun p _ k _ _ _ => resolutionOver_of hS hQ hG hF hC _ (isQuasiExcellentRing_wittVector p k hO)
    (hasFFiniteResidueFieldAt_spec_wittVector p k)

end Desingularization
