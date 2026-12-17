import LargeCharacteristic.Excellent.FiniteTypeStable
import LargeCharacteristic.Excellent.GRingTransport

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

namespace Excellent

theorem isExcellentRing_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    (h : IsExcellentRing R) : IsExcellentRing S := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hft : ∀ (B : Type u) [CommRing B] [Algebra S B] [Algebra.FiniteType S B],
      let _ : Algebra R B := ((algebraMap S B).comp (e : R →+* S)).toAlgebra
      Algebra.FiniteType R B := by
    intro B _ _ _
    let _ : Algebra R B := ((algebraMap S B).comp (e : R →+* S)).toAlgebra
    let _ : Algebra R S := (e : R →+* S).toAlgebra
    have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.FiniteType R S := RingHom.FiniteType.of_surjective _ e.surjective
    exact Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  refine ⟨isNoetherianRing_of_ringEquiv R e, gRingStable_ringEquiv e h2, ?_, ?_⟩
  · intro B _ _ _
    let _ : Algebra R B := ((algebraMap S B).comp (e : R →+* S)).toAlgebra
    have := hft B
    exact h3 B
  · intro B _ _ _
    let _ : Algebra R B := ((algebraMap S B).comp (e : R →+* S)).toAlgebra
    have := hft B
    exact h4 B

theorem localOnSpec_exists_not_mem {R : Type u} [CommRing R] (s : Finset R)
    (hs : Ideal.span (s : Set R) = ⊤) (x : Ideal R) [x.IsPrime] : ∃ f ∈ s, f ∉ x := by
  by_contra hc
  have : Ideal.span (s : Set R) ≤ x := Ideal.span_le.2 fun f hf => by
    by_contra h
    exact hc ⟨f, hf, h⟩
  rw [hs] at this
  exact (‹x.IsPrime›.ne_top) (top_le_iff.1 this)

theorem localOnSpec_disjoint {B : Type u} [CommRing B] (g : B) (p : Ideal B) [p.IsPrime]
    (hg : g ∉ p) : Disjoint (Submonoid.powers g : Set B) (p : Set B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨n, rfl⟩ hn
  exact hg (‹p.IsPrime›.mem_of_pow_mem n hn)

theorem localOnSpec_gCondition_congr {B : Type u} [CommRing B] (I J : Ideal B) [I.IsPrime]
    [J.IsPrime] (hIJ : I = J) :
    GRingTransportCondition (Localization.AtPrime I) →
      GRingTransportCondition (Localization.AtPrime J) := by
  subst hIJ
  exact id

def localOnSpec_atPrimeEquiv {B : Type u} [CommRing B] (g : B)
    (y : Ideal (Localization.Away g)) [y.IsPrime] :
    Localization.AtPrime (y.comap (algebraMap B (Localization.Away g))) ≃+*
      Localization.AtPrime y :=
  (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers g) y).toRingEquiv

theorem localOnSpec_isGRing {R : Type u} [CommRing R] (s : Finset R)
    (hs : Ideal.span (s : Set R) = ⊤) (h : ∀ f ∈ s, IsGRing (Localization.Away f)) :
    IsGRing R := by
  rw [isGRing_iff_gRingTransportCondition]
  intro x _
  obtain ⟨f, hf, hfx⟩ := localOnSpec_exists_not_mem s hs x
  have hd := localOnSpec_disjoint f x hfx
  let y : Ideal (Localization.Away f) := x.map (algebraMap R (Localization.Away f))
  have : y.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) _ x ‹_› hd
  have hy : y.comap (algebraMap R (Localization.Away f)) = x :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) _ ‹_› hd
  have h1 : GRingTransportCondition (Localization.AtPrime y) :=
    (isGRing_iff_gRingTransportCondition _).1 (h f hf) y
  have h2 := gRingTransport_condition_ringEquiv (localOnSpec_atPrimeEquiv f y).symm h1
  exact localOnSpec_gCondition_congr _ _ hy h2

theorem localOnSpec_away_property {R : Type u} [CommRing R] (f : R) (B : Type u) [CommRing B]
    [Algebra R B] [Algebra.FiniteType R B] (Q : (T : Type u) → [CommRing T] → Prop)
    (hQ : ∀ (T : Type u) [CommRing T] [Algebra (Localization.Away f) T]
      [Algebra.FiniteType (Localization.Away f) T], Q T) :
    Q (Localization.Away (algebraMap R B f)) := by
  let _ : Algebra (Localization.Away f) (Localization.Away (algebraMap R B f)) :=
    (Localization.awayMap (algebraMap R B) f).toAlgebra
  have : IsScalarTower R (Localization.Away f) (Localization.Away (algebraMap R B f)) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap R (Localization.Away (algebraMap R B f)) r =
        Localization.awayMap (algebraMap R B) f (algebraMap R (Localization.Away f) r)
      rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
        IsScalarTower.algebraMap_apply R B (Localization.Away (algebraMap R B f))]
  have : Algebra.FinitePresentation B (Localization.Away (algebraMap R B f)) :=
    IsLocalization.Away.finitePresentation (algebraMap R B f)
  have : Algebra.FiniteType R (Localization.Away (algebraMap R B f)) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have : Algebra.FiniteType (Localization.Away f) (Localization.Away (algebraMap R B f)) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  exact hQ _

theorem localOnSpec_regular_iff {B : Type u} [CommRing B] (g : B)
    (y : PrimeSpectrum (Localization.Away g)) :
    IsRegularLocalRing (Localization.AtPrime
        (PrimeSpectrum.comap (algebraMap B (Localization.Away g)) y).asIdeal) ↔
      IsRegularLocalRing (Localization.AtPrime y.asIdeal) := by
  let e := localOnSpec_atPrimeEquiv g y.asIdeal
  constructor
  · intro h
    have : IsRegularLocalRing
        (Localization.AtPrime (y.asIdeal.comap (algebraMap B (Localization.Away g)))) := h
    exact IsRegularLocalRing.of_ringEquiv e
  · intro h
    exact IsRegularLocalRing.of_ringEquiv e.symm

theorem localOnSpec_isJTwoRing {R : Type u} [CommRing R] (s : Finset R)
    (hs : Ideal.span (s : Set R) = ⊤) (h : ∀ f ∈ s, IsJTwoRing (Localization.Away f)) :
    IsJTwoRing R := by
  intro B _ _ _
  have key : ∀ f ∈ s, IsOpen {z : PrimeSpectrum (Localization.Away (algebraMap R B f)) |
      IsRegularLocalRing (Localization.AtPrime z.asIdeal)} := fun f hf =>
    localOnSpec_away_property f B (fun T _ => IsOpen {z : PrimeSpectrum T |
      IsRegularLocalRing (Localization.AtPrime z.asIdeal)}) (h f hf)
  have heq : {z : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime z.asIdeal)} =
      ⋃ f ∈ s, PrimeSpectrum.comap (algebraMap B (Localization.Away (algebraMap R B f))) ''
        {z | IsRegularLocalRing (Localization.AtPrime z.asIdeal)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hz
      obtain ⟨f, hf, hfz⟩ := localOnSpec_exists_not_mem s hs (z.asIdeal.comap (algebraMap R B))
      have hmem : z ∈ Set.range
          (PrimeSpectrum.comap (algebraMap B (Localization.Away (algebraMap R B f)))) := by
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (algebraMap R B f))
          (algebraMap R B f)]
        exact hfz
      obtain ⟨y, rfl⟩ := hmem
      exact ⟨f, hf, y, (localOnSpec_regular_iff _ y).1 hz, rfl⟩
    · rintro ⟨f, hf, y, hy, rfl⟩
      exact (localOnSpec_regular_iff _ y).2 hy
  rw [heq]
  exact isOpen_iUnion fun f => isOpen_iUnion fun hf =>
    (PrimeSpectrum.localization_away_isOpenEmbedding (Localization.Away (algebraMap R B f))
      (algebraMap R B f)).isOpenMap _ (key f hf)

theorem localOnSpec_catenary_of_away {B : Type u} [CommRing B] (g : B)
    (hcat : IsCatenaryRing (Localization.Away g)) (a b : LTSeries (PrimeSpectrum B))
    (hh : a.head = b.head) (hl : a.last = b.last)
    (ha : ∀ i : Fin a.length, a i.castSucc ⋖ a i.succ)
    (hb : ∀ i : Fin b.length, b i.castSucc ⋖ b i.succ) (hg : g ∉ a.last.asIdeal) :
    a.length = b.length := by
  let C := PrimeSpectrum.comap (algebraMap B (Localization.Away g))
  let lift : (p : PrimeSpectrum B) → g ∉ p.asIdeal → PrimeSpectrum (Localization.Away g) :=
    fun p hp => ⟨p.asIdeal.map (algebraMap B (Localization.Away g)),
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) _ p.asIdeal p.2
        (localOnSpec_disjoint g p.asIdeal hp)⟩
  have hcomap : ∀ p hp, C (lift p hp) = p := fun p hp =>
    PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) _ p.2
      (localOnSpec_disjoint g p.asIdeal hp))
  have hmap : ∀ c, (C c).asIdeal.map (algebraMap B (Localization.Away g)) = c.asIdeal := fun c =>
    IsLocalization.map_under (Submonoid.powers g) _ c.asIdeal
  have hCmono : ∀ c d, c ≤ d → C c ≤ C d := fun c d hcd =>
    show c.asIdeal.comap _ ≤ d.asIdeal.comap _ from Ideal.comap_mono hcd
  have hcongr : ∀ p q hp hq, p = q → lift p hp = lift q hq := by
    rintro p q hp hq rfl
    rfl
  have hliftC : ∀ c hc, lift (C c) hc = c := fun c hc => PrimeSpectrum.ext (hmap c)
  have hmono : ∀ p q hp hq, p ≤ q → lift p hp ≤ lift q hq := fun p q hp hq hpq =>
    show p.asIdeal.map _ ≤ q.asIdeal.map _ from Ideal.map_mono hpq
  have hstrict : ∀ p q hp hq, p < q → lift p hp < lift q hq := by
    intro p q hp hq hpq
    refine lt_of_le_of_ne (hmono p q hp hq hpq.le) fun he => hpq.ne ?_
    rw [← hcomap p hp, ← hcomap q hq, he]
  have hcov : ∀ p q hp hq, p ⋖ q → lift p hp ⋖ lift q hq := by
    intro p q hp hq hpq
    refine ⟨hstrict p q hp hq hpq.1, fun c hpc hcq => ?_⟩
    have hc : g ∉ (C c).asIdeal := fun hgc => hq ((hcomap q hq ▸ hCmono _ _ hcq.le) hgc)
    have h1 : p < C c := by
      refine lt_of_le_of_ne (hcomap p hp ▸ hCmono _ _ hpc.le) fun he => hpc.ne ?_
      exact (hcongr p (C c) hp hc he).trans (hliftC c hc)
    have h2 : C c < q := by
      refine lt_of_le_of_ne (hcomap q hq ▸ hCmono _ _ hcq.le) fun he => hcq.ne ?_
      exact (hliftC c hc).symm.trans (hcongr (C c) q hc hq he)
    exact hpq.2 h1 h2
  have hA : ∀ i, g ∉ (a i).asIdeal := fun i hi => hg (a.monotone (Fin.le_last i) hi)
  have hg' : g ∉ b.last.asIdeal := hl ▸ hg
  have hB : ∀ i, g ∉ (b i).asIdeal := fun i hi => hg' (b.monotone (Fin.le_last i) hi)
  let a' : LTSeries (PrimeSpectrum (Localization.Away g)) :=
    { length := a.length
      toFun := fun i => lift (a i) (hA i)
      step := fun i => hstrict _ _ (hA _) (hA _) (a.step i) }
  let b' : LTSeries (PrimeSpectrum (Localization.Away g)) :=
    { length := b.length
      toFun := fun i => lift (b i) (hB i)
      step := fun i => hstrict _ _ (hB _) (hB _) (b.step i) }
  exact hcat a' b' (hcongr _ _ (hA _) (hB _) hh) (hcongr _ _ (hA _) (hB _) hl)
    (fun i => hcov _ _ (hA _) (hA _) (ha i)) (fun i => hcov _ _ (hB _) (hB _) (hb i))

theorem localOnSpec_isUniversallyCatenaryRing {R : Type u} [CommRing R] (s : Finset R)
    (hs : Ideal.span (s : Set R) = ⊤)
    (h : ∀ f ∈ s, IsUniversallyCatenaryRing (Localization.Away f)) :
    IsUniversallyCatenaryRing R := by
  intro B _ _ _ a b hh hl ha hb
  obtain ⟨f, hf, hfz⟩ := localOnSpec_exists_not_mem s hs (a.last.asIdeal.comap (algebraMap R B))
  have hcat : IsCatenaryRing (Localization.Away (algebraMap R B f)) :=
    localOnSpec_away_property f B (fun T _ => IsCatenaryRing T) (h f hf)
  exact localOnSpec_catenary_of_away (algebraMap R B f) hcat a b hh hl ha hb hfz

theorem isExcellentRing_of_span_eq_top {R : Type u} [CommRing R] (s : Finset R)
    (hs : Ideal.span (s : Set R) = ⊤) (h : ∀ f ∈ s, IsExcellentRing (Localization.Away f)) :
    IsExcellentRing R :=
  ⟨AlgebraicGeometry.isNoetherianRing_of_away s hs fun f => (h f f.2).1,
    localOnSpec_isGRing s hs fun f hf => (h f hf).2.1,
    localOnSpec_isJTwoRing s hs fun f hf => (h f hf).2.2.1,
    localOnSpec_isUniversallyCatenaryRing s hs fun f hf => (h f hf).2.2.2⟩

theorem isExcellentRing_affineOpen {X : Scheme.{u}} (hX : IsExcellentScheme X)
    (U : X.affineOpens) : IsExcellentRing Γ(X, U) := by
  choose V hxV hV using hX
  have hsup : (⨆ x, (V x : X.Opens)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxV x⟩
  refine AlgebraicGeometry.of_affine_open_cover V hsup U ?_ ?_ hV
  · intro W f hW
    have := W.2.isLocalization_basicOpen f
    exact isExcellentRing_localization (Submonoid.powers f) Γ(X, X.basicOpen f) hW
  · intro W s hs H
    refine isExcellentRing_of_span_eq_top s hs fun f hf => ?_
    have := W.2.isLocalization_basicOpen f
    exact isExcellentRing_of_ringEquiv (IsLocalization.algEquiv (Submonoid.powers f)
      Γ(X, X.basicOpen f) (Localization.Away f)).toRingEquiv (H ⟨f, hf⟩)

theorem isNoetherianRing_affineOpen_of_excellent {X : Scheme.{u}} (hX : IsExcellentScheme X)
    (U : X.affineOpens) : IsNoetherianRing Γ(X, U) :=
  (isExcellentRing_affineOpen hX U).1

end Excellent

end LargeCharacteristic

end
