import Desingularization.FunctorialResolution.CartierPullback.ComapIdeal
import Desingularization.FunctorialResolution.IntegralClosurePowers.NormalSchemesAndIntegralEquations
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution.CartierPullback

theorem app_bijective_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) (D : Y.Opens) [IsIso (f ∣_ D)] :
    Function.Bijective (f.app D).hom := by
  have key : ∀ V : Y.Opens, V = D → IsIso (f.app V) → Function.Bijective (f.app D).hom := by
    rintro V rfl h
    exact ConcreteCategory.bijective_of_isIso (f.app V)
  refine key _ (Scheme.Opens.ι_image_top D) ?_
  have h := morphismRestrict_appTop f D
  have h0 : IsIso ((f ∣_ D).app ⊤) := inferInstance
  have : IsIso (f.app (D.ι ''ᵁ ⊤) ≫ X.presheaf.map (eqToHom (image_morphismRestrict_preimage f D ⊤)).op) := by
    rw [← h]; exact h0
  exact IsIso.of_isIso_comp_right (f.app (D.ι ''ᵁ ⊤))
    (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f D ⊤)).op)

private theorem exists_algebraMap_eq_of_isIntegral_away {A S : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing S] [Algebra A S] (g : A) (hg : g ≠ 0) [IsLocalization.Away g S]
    (e : S) (he : IsIntegral A e) : ∃ a, algebraMap A S a = e := by
  let K := FractionRing A
  have hg' : algebraMap A K g ≠ 0 := by
    simpa using (IsFractionRing.injective A K).ne hg
  have hu : IsUnit ((Algebra.ofId A K) g) := by
    rw [Algebra.ofId_apply]
    exact hg'.isUnit
  let f : S →ₐ[A] K := IsLocalization.Away.liftAlgHom g hu
  have hinjS : Function.Injective (algebraMap A S) :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  have hf : Function.Injective f := by
    change Function.Injective (f : S →+* K)
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers g) (f : S →+* K)]
    intro x y
    simp only [AlgHom.coe_toRingHom, AlgHom.commutes]
    exact ⟨fun h => by rw [hinjS h], fun h => by rw [(IsFractionRing.injective A K) h]⟩
  have : IsIntegrallyClosedIn A S :=
    AlgHom.isIntegrallyClosedIn f hf ((isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance)
  exact IsIntegrallyClosedIn.isIntegral_iff.mp he

theorem app_surjective_of_integral {X W : Scheme.{u}} (π : W ⟶ X) [QuasiCompact π] [IsReduced W]
    (D : X.Opens) (hD : IsAffineOpen D) [IsDomain Γ(X, D)] [IsIntegrallyClosed Γ(X, D)]
    (hint : (π.app D).hom.IsIntegral) (hirr : IsIrreducible (D : Set X))
    (V : X.Opens) [IsIso (π ∣_ V)] (hV : Dense (V : Set X)) (hpre : Dense ((π ⁻¹ᵁ V : W.Opens) : Set W))
    (c : Γ(W, π ⁻¹ᵁ D)) : ∃ a₀, (π.app D).hom a₀ = c := by
  classical
  obtain ⟨x₀, hx₀⟩ := hirr.nonempty
  obtain ⟨x, hxD, hxV⟩ := hV.inter_open_nonempty (D : Set X) D.isOpen ⟨x₀, hx₀⟩
  obtain ⟨g, hgV, hxg⟩ := hD.exists_basicOpen_le ⟨x, hxV⟩ hxD
  have hgD : X.basicOpen g ≤ D := X.basicOpen_le g
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hxg
  haveI : IsIso (π ∣_ X.basicOpen g) := Composition.isIso_restrict_of_le π V hgV
  have hbij := app_bijective_of_isIso π (X.basicOpen g)
  let ρX : Γ(X, D) ⟶ Γ(X, X.basicOpen g) := X.presheaf.map (homOfLE hgD).op
  let ρW : Γ(W, π ⁻¹ᵁ D) ⟶ Γ(W, π ⁻¹ᵁ X.basicOpen g) :=
    W.presheaf.map ((Opens.map π.base).map (homOfLE hgD)).op
  have hnat : ρX ≫ π.app (X.basicOpen g) = π.app D ≫ ρW := π.naturality _
  have hnat' : ∀ a, (π.app (X.basicOpen g)).hom (ρX.hom a) = ρW.hom ((π.app D).hom a) := fun a => by
    rw [← CommRingCat.comp_apply, hnat, CommRingCat.comp_apply]
  obtain ⟨e, he⟩ := hbij.2 (ρW.hom c)
  letI : Algebra Γ(X, D) Γ(X, X.basicOpen g) := ρX.hom.toAlgebra
  haveI : IsLocalization.Away g Γ(X, X.basicOpen g) := hD.isLocalization_basicOpen g
  have hei : IsIntegral Γ(X, D) e := by
    obtain ⟨p, hpm, hp⟩ := hint c
    refine ⟨p, hpm, hbij.1 ?_⟩
    have hcomp : (π.app (X.basicOpen g)).hom.comp ρX.hom = ρW.hom.comp (π.app D).hom :=
      RingHom.ext hnat'
    rw [map_zero, RingHom.algebraMap_toAlgebra, Polynomial.hom_eval₂, he, hcomp,
      ← Polynomial.hom_eval₂, hp, map_zero]
  obtain ⟨a₀, ha₀⟩ := exists_algebraMap_eq_of_isIntegral_away g hg0 e hei
  refine ⟨a₀, ?_⟩
  have hd : ρW.hom ((π.app D).hom a₀ - c) = 0 := by
    rw [map_sub, ← hnat', ← he, ← ha₀, RingHom.algebraMap_toAlgebra, sub_self]
  rw [← sub_eq_zero, ← basicOpen_eq_bot_iff]
  have hres := W.basicOpen_res ((π.app D).hom a₀ - c) ((Opens.map π.base).map (homOfLE hgD)).op
  change W.basicOpen (ρW.hom ((π.app D).hom a₀ - c)) = _ at hres
  rw [hd, Scheme.basicOpen_zero] at hres
  by_contra hne
  have hne' := (Opens.ne_bot_iff_nonempty _).mp hne
  have hPne := hpre.inter_open_nonempty _ (W.basicOpen ((π.app D).hom a₀ - c)).isOpen hne'
  have hPopen : IsOpen ((W.basicOpen ((π.app D).hom a₀ - c) : Set W) ∩ ((π ⁻¹ᵁ V : W.Opens) : Set W)) :=
    (W.basicOpen _).isOpen.inter (π ⁻¹ᵁ V).isOpen
  have himg := Composition.isOpen_image_of_isIso_restrict π V hPopen Set.inter_subset_right
  have hsub : ∀ p ∈ (W.basicOpen ((π.app D).hom a₀ - c) : Set W) ∩ ((π ⁻¹ᵁ V : W.Opens) : Set W),
      π p ∈ (D : Set X) := fun p hp => W.basicOpen_le _ hp.1
  obtain ⟨z, -, ⟨p, hp, rfl⟩, hzg⟩ := hirr.2 _ _ himg (X.basicOpen g).isOpen
    ⟨_, hsub _ hPne.some_mem, Set.mem_image_of_mem _ hPne.some_mem⟩ ⟨x, hxD, hxg⟩
  have hmem : p ∈ (π ⁻¹ᵁ X.basicOpen g) ⊓ W.basicOpen ((π.app D).hom a₀ - c) := ⟨hzg, hp.1⟩
  rw [← hres] at hmem
  exact hmem

section

variable {R : Type u} [CommRing R]

theorem exists_mem_other_minimalPrimes (hQ : (minimalPrimes R).Finite) {q P : Ideal R} (hq : q ∈ minimalPrimes R)
    [hP : P.IsPrime] (h : ∀ q' ∈ minimalPrimes R, q' ≤ P → q' = q) :
    ∃ a, a ∉ P ∧ ∀ q' ∈ minimalPrimes R, q' ≠ q → a ∈ q' := by
  classical
  have hnot : ¬ (hQ.toFinset.filter (fun q' => q' ≠ q)).inf id ≤ P := by
    intro hle
    obtain ⟨q', hq's, hq'P⟩ := (Ideal.IsPrime.inf_le' hP).1 hle
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hq's
    exact hq's.2 (h q' hq's.1 hq'P)
  obtain ⟨a, ha, haP⟩ := SetLike.not_le_iff_exists.1 hnot
  refine ⟨a, haP, fun q' hq' hne => ?_⟩
  have hle : (hQ.toFinset.filter (fun q' => q' ≠ q)).inf id ≤ q' :=
    Finset.inf_le (f := id) (by rw [Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨hq', hne⟩)
  exact hle ha

theorem eq_zero_of_mem_minimalPrimes [IsReduced R] {a : R} (h : ∀ q ∈ minimalPrimes R, a ∈ q) : a = 0 := by
  have ha : a ∈ sInf (minimalPrimes R) := Ideal.mem_sInf.2 fun q hq => h q hq
  rw [minimalPrimes, Ideal.sInf_minimalPrimes] at ha
  obtain ⟨n, hn⟩ := ha
  exact IsReduced.eq_zero a ⟨n, by simpa using hn⟩

theorem minimalPrimes_le_eq {r : Ideal R} (hr : r ∈ minimalPrimes R) :
    ∀ q' ∈ minimalPrimes R, q' ≤ r → q' = r := by
  intro q' hq' hle
  exact le_antisymm hle (hr.2 hq'.1 hle)

theorem exists_away_isDomain [IsNoetherianRing R] [IsReduced R] (p : Ideal R) [hp : p.IsPrime]
    [IsDomain (Localization.AtPrime p)] (f : R) (hf : f ∉ p) :
    ∃ t, f * t ∉ p ∧ IsDomain (Localization.Away (f * t)) := by
  classical
  let K : Ideal R := (⊥ : Ideal (Localization.AtPrime p)).comap (algebraMap R (Localization.AtPrime p))
  have hKprime : K.IsPrime := Ideal.comap_isPrime _ _
  have hKle : ∀ q' : Ideal R, q'.IsPrime → q' ≤ p → K ≤ q' := by
    intro q' hq' hq'p x hx
    have hx0 : algebraMap R (Localization.AtPrime p) x = 0 := by
      simpa [K] using hx
    obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ x).1 hx0
    have hsx' : s * x ∈ q' := by
      rw [show s * x = 0 from hsx]
      exact q'.zero_mem
    rcases hq'.mem_or_mem hsx' with h1 | h1
    · exact absurd (hq'p h1) hs
    · exact h1
  obtain ⟨q, hq, hqK⟩ := Ideal.exists_minimalPrimes_le (J := K) (bot_le : (⊥ : Ideal R) ≤ K)
  have hKp : K ≤ p := hKle p hp le_rfl
  have hqp : q ≤ p := hqK.trans hKp
  have hmin : ∀ q' ∈ minimalPrimes R, q' ≤ p → q' = K := fun q' hq' hq'p =>
    le_antisymm (hq'.2 ⟨hKprime, bot_le⟩ (hKle q' hq'.1.1 hq'p)) (hKle q' hq'.1.1 hq'p)
  have huniq : ∀ q' ∈ minimalPrimes R, q' ≤ p → q' = q := fun q' hq' hq'p =>
    (hmin q' hq' hq'p).trans (hmin q hq hqp).symm
  obtain ⟨a, haP, ha⟩ :=
    exists_mem_other_minimalPrimes (minimalPrimes.finite_of_isNoetherianRing R) hq huniq
  have hfa : f * a ∉ p := fun h => (hp.mem_or_mem h).elim hf haP
  refine ⟨a, hfa, ?_⟩
  have hdisj : Disjoint (Submonoid.powers (f * a) : Set R) (q : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hfa (hqp ((hq.1.1).mem_of_pow_mem n hn))
  have hprime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (f * a))
    (Localization.Away (f * a)) q hq.1.1 hdisj
  have hbot : Ideal.map (algebraMap R (Localization.Away (f * a))) q = ⊥ := by
    rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    have hax : a * x = 0 := eq_zero_of_mem_minimalPrimes fun q' hq' => by
      by_cases hqq : q' = q
      · rw [hqq]; exact q.mul_mem_left a hx
      · exact q'.mul_mem_right x (ha q' hq' hqq)
    rw [Ideal.mem_comap, Ideal.mem_bot]
    refine (IsLocalization.map_eq_zero_iff (Submonoid.powers (f * a)) _ x).2
      ⟨⟨f * a, Submonoid.mem_powers _⟩, ?_⟩
    show f * a * x = 0
    rw [mul_assoc, hax, mul_zero]
  rw [hbot] at hprime
  exact IsDomain.of_bot_isPrime _

end

theorem basicOpen_subset_compl_support {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    {f : Γ(X, U.1)} (hf : f ∈ I.ideal U) : ∀ z ∈ X.basicOpen f, z ∉ I.support := by
  intro z hz hzI
  have hzU : z ∈ U.1 := X.basicOpen_le f hz
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hzU, Scheme.mem_zeroLocus_iff] at hzI
  exact hzI f hf hz

theorem fromSpec_mem_basicOpen_iff {X : Scheme.{u}} (U : X.affineOpens) (y : PrimeSpectrum Γ(X, U.1))
    (g : Γ(X, U.1)) : U.2.fromSpec y ∈ X.basicOpen g ↔ g ∉ y.asIdeal := by
  change y ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen g ↔ _
  rw [U.2.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen _ _

theorem fromSpec_mem {X : Scheme.{u}} (U : X.affineOpens) (y : PrimeSpectrum Γ(X, U.1)) :
    U.2.fromSpec y ∈ U.1 := by
  have : U.2.fromSpec y ∈ Set.range U.2.fromSpec := ⟨y, rfl⟩
  rwa [U.2.range_fromSpec] at this

private theorem nonempty_ringEquiv_localization_stalk {X : Scheme.{u}} (V : X.affineOpens)
    (q : PrimeSpectrum Γ(X, V.1)) :
    Nonempty (Localization.AtPrime q.asIdeal ≃+* X.presheaf.stalk (V.2.fromSpec q)) := by
  letI : Algebra Γ(X, V.1) (X.presheaf.stalk (V.2.fromSpec q)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨_, fromSpec_mem V q⟩
  haveI : IsLocalization.AtPrime (X.presheaf.stalk (V.2.fromSpec q)) q.asIdeal :=
    V.2.isLocalization_stalk' q (fromSpec_mem V q)
  exact ⟨(IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal)
    (X.presheaf.stalk (V.2.fromSpec q))).toRingEquiv⟩

theorem exists_normal_basicOpen_nbhd {X : Scheme.{u}} [IsNoetherian X] [IsReduced X] (I : X.IdealSheafData)
    (hnorm : ∀ x : X, x ∉ I.support → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.affineOpens) (y : PrimeSpectrum Γ(X, U.1)) {f : Γ(X, U.1)} (hfI : f ∈ I.ideal U)
    (hfy : f ∉ y.asIdeal) :
    ∃ u : Γ(X, U.1), u ∉ y.asIdeal ∧ X.basicOpen u ≤ X.basicOpen f ∧ IsDomain Γ(X, X.basicOpen u) ∧
      IsIntegrallyClosed Γ(X, X.basicOpen u) := by
  have hx : U.2.fromSpec y ∈ X.basicOpen f := (fromSpec_mem_basicOpen_iff U y f).2 hfy
  obtain ⟨hdom, -⟩ := hnorm _ (basicOpen_subset_compl_support I U hfI _ hx)
  obtain ⟨e⟩ := nonempty_ringEquiv_localization_stalk U y
  haveI : IsDomain (Localization.AtPrime y.asIdeal) := MulEquiv.isDomain _ e.toMulEquiv
  haveI : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨t, hft, hdomt⟩ := exists_away_isDomain y.asIdeal f hfy
  have hle : X.basicOpen (f * t) ≤ X.basicOpen f := by
    rw [Scheme.basicOpen_mul]; exact inf_le_left
  haveI := U.2.isLocalization_basicOpen (f * t)
  haveI hS : IsDomain Γ(X, X.basicOpen (f * t)) :=
    MulEquiv.isDomain _ (IsLocalization.algEquiv (Submonoid.powers (f * t))
      Γ(X, X.basicOpen (f * t)) (Localization.Away (f * t))).toMulEquiv
  refine ⟨f * t, hft, hle, hS, ?_⟩
  let D : X.affineOpens := ⟨X.basicOpen (f * t), U.2.basicOpen _⟩
  change IsIntegrallyClosed Γ(X, D.1)
  haveI : IsDomain Γ(X, D.1) := hS
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
  let q : PrimeSpectrum Γ(X, D.1) := ⟨p, hp.isPrime⟩
  have hz : D.2.fromSpec q ∈ X.basicOpen f := hle (fromSpec_mem D q)
  obtain ⟨-, hic⟩ := hnorm _ (basicOpen_subset_compl_support I U hfI _ hz)
  obtain ⟨e'⟩ := nonempty_ringEquiv_localization_stalk D q
  exact IsIntegrallyClosed.of_equiv e'.symm

theorem app_isIntegral_of_finite_blowup {X W B : Scheme.{u}} (ν : W ⟶ B) (b : B ⟶ X) [IsFinite ν] (I : X.IdealSheafData)
    (hb : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong b I) (D : X.Opens) (hD : IsAffineOpen D) (hDS : ∀ z ∈ D, z ∉ I.support) :
    ((ν ≫ b).app D).hom.IsIntegral := by
  have hb' : Desingularization.Blowup.IsBlowupAlongIdealSheaf b I := hb
  haveI hV : IsIso (b ∣_ I.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter X B b I hb'
  have hle : D ≤ I.support.compl := fun z hz => hDS z hz
  haveI : IsIso (b ∣_ D) :=
    Desingularization.FunctorialResolution.Composition.isIso_restrict_of_le b I.support.compl hle
  haveI : IsAffine D := hD
  have hpre : IsAffineOpen (b ⁻¹ᵁ D) := IsAffine.of_isIso (b ∣_ D)
  change ((ν.app (b ⁻¹ᵁ D)).hom.comp (b.app D).hom).IsIntegral
  refine RingHom.IsIntegral.trans _ _ ?_ (ν.isIntegral_app _ hpre)
  exact RingHom.isIntegral_of_surjective _ (app_bijective_of_isIso b D).2

theorem isIrreducible_of_isDomain {X : Scheme.{u}} {D : X.Opens} (hD : IsAffineOpen D) [IsDomain Γ(X, D)] :
    IsIrreducible (D : Set X) := by
  haveI : IrreducibleSpace (Spec Γ(X, D)) := inferInstanceAs (IrreducibleSpace (PrimeSpectrum Γ(X, D)))
  have hirr : IsIrreducible (Set.univ : Set (Spec Γ(X, D))) :=
    IrreducibleSpace.isIrreducible_univ _
  have := hirr.image hD.fromSpec.base hD.fromSpec.base.hom.continuous.continuousOn
  rw [← hD.range_fromSpec, ← Set.image_univ]
  exact this

theorem exists_pow_mul_mem_range {X W : Scheme.{u}} [IsNoetherian X] [IsReduced X] (π : W ⟶ X) [IsProper π]
    (I : X.IdealSheafData) (hN : Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π I) (hI : IsNowhereDense (I.support : Set X))
    (hnorm : ∀ x : X, x ∉ I.support → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.affineOpens) (s : Γ(W, π ⁻¹ᵁ U.1)) :
    ∃ m : ℕ, ∀ y ∈ I.ideal U ^ m, ∃ r, (π.app U.1).hom y * s = (π.app U.1).hom r := by
  classical
  obtain ⟨V, hVi, hVd, hVpd, -⟩ :=
    Desingularization.FunctorialResolution.Composition.exists_dense_isIso_open_of_isNormalizedBlowup hN
      (Desingularization.FunctorialResolution.Composition.dense_compl_support_of_isNowhereDense I hI)
  obtain ⟨B, b, ν, hb, hνb, hνfin, hWnorm, -⟩ := hN
  haveI hWred : IsReduced W :=
    Desingularization.FunctorialResolution.IntegralClosurePowers.isReduced_of_isNormalScheme hWnorm
  haveI : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let T : Ideal Γ(X, U.1) :=
    { carrier := {a | ∃ r, (π.app U.1).hom a * s = (π.app U.1).hom r}
      add_mem' := by
        rintro a c ⟨r, hr⟩ ⟨r', hr'⟩
        exact ⟨r + r', by simp only [map_add, add_mul, hr, hr']⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨r, hr⟩
        exact ⟨c * r, by simp only [smul_eq_mul, map_mul, mul_assoc, hr]⟩ }
  have hT : ∀ a, a ∈ T ↔ ∃ r, (π.app U.1).hom a * s = (π.app U.1).hom r := fun a => Iff.rfl
  have key : I.ideal U ≤ T.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hTP, hP⟩
    by_contra hle
    obtain ⟨f, hfI, hfP⟩ := Set.not_subset.mp hle
    obtain ⟨u, huy, hle', hdom, hic⟩ := exists_normal_basicOpen_nbhd I hnorm U ⟨P, hP⟩ hfI hfP
    suffices h : ∃ k, u ^ k ∈ T by
      obtain ⟨k, hk⟩ := h
      exact huy (hP.mem_of_pow_mem k (hTP hk))
    haveI := hdom
    haveI := hic
    have hD : IsAffineOpen (X.basicOpen u) := U.2.basicOpen u
    have hDU : X.basicOpen u ≤ U.1 := X.basicOpen_le u
    have hDS : ∀ z ∈ X.basicOpen u, z ∉ I.support := fun z hz =>
      basicOpen_subset_compl_support I U hfI z (hle' hz)
    have hint := app_isIntegral_of_finite_blowup ν b I hb (X.basicOpen u) hD hDS
    rw [hνb] at hint
    have hirr := isIrreducible_of_isDomain hD
    have hPD : π ⁻¹ᵁ X.basicOpen u ≤ π ⁻¹ᵁ U.1 := (TopologicalSpace.Opens.map π.base).monotone hDU
    obtain ⟨a₀, ha₀⟩ := app_surjective_of_integral π (X.basicOpen u) hD hint hirr V hVd hVpd
      (W.presheaf.map (homOfLE hPD).op s)
    letI : Algebra Γ(X, U.1) Γ(X, X.basicOpen u) := (X.presheaf.map (homOfLE hDU).op).hom.toAlgebra
    haveI := U.2.isLocalization_basicOpen u
    obtain ⟨⟨a, _, ⟨n, rfl⟩⟩, han⟩ := IsLocalization.surj (Submonoid.powers u) a₀
    have nat : ∀ x, W.presheaf.map (homOfLE hPD).op ((π.app U.1).hom x) =
        (π.app (X.basicOpen u)).hom (X.presheaf.map (homOfLE hDU).op x) := fun x => by
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.naturality]
      rfl
    set e := (π.app U.1).hom (u ^ n) * s - (π.app U.1).hom a with he
    have hres : W.presheaf.map (homOfLE hPD).op e = 0 := by
      rw [he, map_sub, map_mul, nat, nat, ← ha₀, ← map_mul, ← map_sub]
      have h0 : X.presheaf.map (homOfLE hDU).op (u ^ n) * a₀ - X.presheaf.map (homOfLE hDU).op a = 0 := by
        rw [sub_eq_zero, mul_comm]
        exact han
      rw [h0, map_zero]
    have hpre : π ⁻¹ᵁ X.basicOpen u = W.basicOpen ((π.app U.1).hom u) := Scheme.preimage_basicOpen π u
    have hcpt : IsCompact ((π ⁻¹ᵁ U.1 : W.Opens) : Set W) :=
      QuasiCompact.isCompact_preimage (f := π) _ U.1.2 U.2.isCompact
    have hO : ∀ (O : W.Opens) (h : O ≤ π ⁻¹ᵁ U.1), O = π ⁻¹ᵁ X.basicOpen u →
        W.presheaf.map (homOfLE h).op e = 0 := by
      rintro O h rfl
      exact hres
    have H : W.presheaf.map (homOfLE (W.basicOpen_le ((π.app U.1).hom u))).op e = 0 :=
      hO _ _ hpre.symm
    obtain ⟨k, hk⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact W hcpt e _ H
    refine ⟨k + n, u ^ k * a, ?_⟩
    simp only [he, map_pow, map_mul] at hk ⊢
    linear_combination hk
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg key (IsNoetherian.noetherian _)
  exact ⟨m, fun y hy => (hT y).1 (hm hy)⟩

end Desingularization.FunctorialResolution.CartierPullback
