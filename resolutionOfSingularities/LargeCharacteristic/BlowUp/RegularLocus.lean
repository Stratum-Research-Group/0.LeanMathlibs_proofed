import Mathlib
import LargeCharacteristic.PBasisExistence
import LargeCharacteristic.Foundations.PBasisCompletion
import LargeCharacteristic.Foundations.PBasisFiniteType

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic.BlowUp

theorem dense_regularLocus (X : Scheme.{u}) [IsReduced X] [IsLocallyNoetherian X] :
    Dense {x : X | IsRegularLocalRing (X.presheaf.stalk x)} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hxU⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxU hU
  have hVa : IsAffineOpen V := hV
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hVa⟩
  obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal Γ(X, V)))
    (J := (hVa.primeIdealOf ⟨x, hxV⟩).asIdeal) bot_le
  have hqp : q.IsPrime := hq.1.1
  let y : PrimeSpectrum Γ(X, V) := ⟨q, hqp⟩
  have hyV : hVa.fromSpec y ∈ V := by
    exact hVa.range_fromSpec.subset (Set.mem_range_self (f := hVa.fromSpec) y)
  refine ⟨hVa.fromSpec y, hVU hyV, ?_⟩
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hVa.fromSpec y, hyV⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (hVa.fromSpec y)) q :=
    hVa.isLocalization_stalk' y hyV
  have : Ring.KrullDimLE 0 (X.presheaf.stalk (hVa.fromSpec y)) :=
    Ring.KrullDimLE.of_isLocalization q hq _
  have hF : IsField (X.presheaf.stalk (hVa.fromSpec y)) := Ring.KrullDimLE.isField_of_isReduced
  show IsRegularLocalRing (X.presheaf.stalk (hVa.fromSpec y))
  rw [isRegularLocalRing_iff, IsLocalRing.isField_iff_maximalIdeal_eq.mp hF,
    Submodule.spanFinrank_bot, ringKrullDim_eq_zero_of_isField hF]
  rfl

private theorem isOpen_regularLocus_of_algebra {X : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    (H : ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (q : Ideal A)
      [q.IsPrime], IsRegularLocalRing (Localization.AtPrime q) →
      ∃ g ∉ q, ∀ (q' : Ideal A) [q'.IsPrime], g ∉ q' →
        IsRegularLocalRing (Localization.AtPrime q')) :
    IsOpen {x : X | IsRegularLocalRing (X.presheaf.stalk x)} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := (⊤ : X.Opens)) trivial

  let φ : k →+* Γ(X, V) :=
    (f.appLE ⊤ V (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let : Algebra k Γ(X, V) := φ.toAlgebra
  have : Algebra.FiniteType k Γ(X, V) := by
    have h1 := f.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hV (by simp)
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2
    exact RingHom.FiniteType.comp h1 h2

  have hloc : ∀ y : V, IsRegularLocalRing (X.presheaf.stalk (y : X)) ↔
      IsRegularLocalRing (Localization.AtPrime (hV.primeIdealOf y).asIdeal) := by
    intro y
    let := X.presheaf.algebra_section_stalk y
    have := hV.isLocalization_stalk y
    let e := IsLocalization.algEquiv (hV.primeIdealOf y).asIdeal.primeCompl
      (X.presheaf.stalk (y : X)) (Localization.AtPrime (hV.primeIdealOf y).asIdeal)
    exact ⟨fun h => IsRegularLocalRing.of_ringEquiv e.toRingEquiv,
      fun h => IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv⟩
  have hmem : ∀ (y : V) (g : Γ(X, V)), (y : X) ∈ X.basicOpen g ↔
      g ∉ (hV.primeIdealOf y).asIdeal := by
    intro y g
    let := X.presheaf.algebra_section_stalk y
    have := hV.isLocalization_stalk y
    rw [Scheme.mem_basicOpen X g y y.2]
    exact IsLocalization.AtPrime.isUnit_to_map_iff _ (hV.primeIdealOf y).asIdeal g
  obtain ⟨g, hgq, hg⟩ := H Γ(X, V) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
    ((hloc ⟨x, hxV⟩).mp hx)
  refine ⟨X.basicOpen g, fun y hy => ?_, (X.basicOpen g).2, (hmem ⟨x, hxV⟩ g).mpr hgq⟩
  have hyV : y ∈ V := X.basicOpen_le g hy
  exact (hloc ⟨y, hyV⟩).mpr (hg _ ((hmem ⟨y, hyV⟩ g).mp hy))

private theorem regularLocus_away_of_regular {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (q : Ideal A)
    [q.IsPrime] (hq : IsRegularLocalRing (Localization.AtPrime q)) :
    ∃ g ∉ q, ∀ (q' : Ideal A) [q'.IsPrime], g ∉ q' →
      IsRegularLocalRing (Localization.AtPrime q') := by
  obtain ⟨B, hB⟩ := PBasis.exists_isPBasis k (p := p)
  obtain ⟨g, hgq, hdom, B₀, e, h, s, z, hbasis, -, -⟩ :=
    hB.exists_isPBasis_away_of_isRegularLocalRing q hq
  refine ⟨g, hgq, fun q' _ hgq' => ?_⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : CharP (Localization.Away g) p :=
    charP_of_injective_algebraMap (algebraMap k (Localization.Away g)).injective p
  have hdisj : Disjoint (Submonoid.powers g : Set A) (q' : Set A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hgq' (‹q'.IsPrime›.mem_of_pow_mem n hn)
  let Q := q'.map (algebraMap A (Localization.Away g))
  have hQ : Q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) (Localization.Away g) q'
      ‹_› hdisj
  have hreg := hbasis.isRegularLocalRing Q
  have hcomap : Q.comap (algebraMap A (Localization.Away g)) = q' :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) (Localization.Away g)
      ‹_› hdisj
  have hreg' := IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime Q)
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers g)
      Q).symm.toRingEquiv
  have key : ∀ (I I' : Ideal A) [I.IsPrime] [I'.IsPrime], I = I' →
      IsRegularLocalRing (Localization.AtPrime I) → IsRegularLocalRing (Localization.AtPrime I') := by
    intro I I' _ _ hII'
    subst hII'
    exact id
  exact key _ _ hcomap hreg'

theorem isOpen_regularLocus {X : Scheme.{u}} {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] :
    IsOpen {x : X | IsRegularLocalRing (X.presheaf.stalk x)} :=
  isOpen_regularLocus_of_algebra f fun A _ _ _ q _ hq => regularLocus_away_of_regular (k := k) p A q hq

end LargeCharacteristic.BlowUp
