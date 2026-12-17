import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowers.ReducedNormal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCoverComap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupSectionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_app_apply_eq_of_isIntegrallyClosed {X W : Scheme.{u}} (π : W ⟶ X) [QuasiCompact π] [IsReduced W]
    (D : X.Opens) (hD : IsAffineOpen D) [IsDomain Γ(X, D)] [IsIntegrallyClosed Γ(X, D)]
    (hint : (π.app D).hom.IsIntegral) (hirr : IsIrreducible (D : Set X))
    (V : X.Opens) [IsIso (π ∣_ V)] (hV : Dense (V : Set X)) (hpre : Dense ((π ⁻¹ᵁ V : W.Opens) : Set W))
    (c : Γ(W, π ⁻¹ᵁ D)) : ∃ a₀, (π.app D).hom a₀ = c := by
  obtain ⟨y, hyD, hyV⟩ := hV.inter_open_nonempty (D : Set X) D.2 hirr.nonempty
  obtain ⟨v, hvV, hyv⟩ := hD.exists_basicOpen_le (V := V) ⟨y, hyV⟩ hyD
  have hvD : X.basicOpen v ≤ D := X.basicOpen_le v
  have : IsIso (π ∣_ X.basicOpen v) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le π V hvV
  have hbij := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.app_bijective_of_isIso_restrict π (X.basicOpen v)
  have hTv : π ⁻¹ᵁ X.basicOpen v ≤ π ⁻¹ᵁ D := fun w hw => hvD hw
  have hres_inj : ∀ c : Γ(W, π ⁻¹ᵁ D), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hTv c = 0 → c = 0 := by
    intro c hc
    rw [← basicOpen_eq_bot_iff]
    by_contra hne
    have hex : ∃ w, w ∈ W.basicOpen c := by
      by_contra h
      push Not at h
      exact hne (eq_bot_iff.2 fun w hw => (h w hw).elim)
    obtain ⟨w, hw⟩ := hex
    have hΩ : W.basicOpen c ≤ π ⁻¹ᵁ D := W.basicOpen_le c
    obtain ⟨w₁, hw₁Ω, hw₁V⟩ := hpre.inter_open_nonempty _ (W.basicOpen c).2 ⟨w, hw⟩
    have hopen := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isOpen_image_of_isIso_restrict π V
      (P := (W.basicOpen c : Set W) ∩ ((π ⁻¹ᵁ V : W.Opens) : Set W))
      ((W.basicOpen c).2.inter (π ⁻¹ᵁ V).2) Set.inter_subset_right
    obtain ⟨z, -, hzimg, hzv⟩ := hirr.2 _ _ hopen (X.basicOpen v).2
      ⟨π w₁, hΩ hw₁Ω, ⟨w₁, ⟨hw₁Ω, hw₁V⟩, rfl⟩⟩ ⟨y, hyD, hyv⟩
    obtain ⟨w₂, ⟨hw₂Ω, -⟩, rfl⟩ := hzimg
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.germ_restrict hTv w₂ hzv c
    rw [hc, map_zero] at h1
    have hu := (W.mem_basicOpen c w₂ (hΩ hw₂Ω)).1 hw₂Ω
    rw [← h1] at hu
    exact not_isUnit_zero hu
  have hres_inj' : ∀ c c' : Γ(W, π ⁻¹ᵁ D), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hTv c = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hTv c' → c = c' := fun c c' h =>
    sub_eq_zero.1 (hres_inj _ (by rw [map_sub, h, sub_self]))
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [Scheme.basicOpen_zero] at hyv
    exact hyv
  have := hD.isLocalization_basicOpen v
  have hunit : ∀ t : Submonoid.powers v, IsUnit (algebraMap Γ(X, D) (FractionRing Γ(X, D)) t) := by
    rintro ⟨_, n, rfl⟩
    exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (pow_mem (mem_nonZeroDivisors_of_ne_zero hv0) n)).isUnit
  let Lf : Γ(X, X.basicOpen v) →+* FractionRing Γ(X, D) :=
    IsLocalization.lift (M := Submonoid.powers v) hunit
  let e := RingEquiv.ofBijective (π.app (X.basicOpen v)).hom hbij
  let ι : Γ(W, π ⁻¹ᵁ D) →+* FractionRing Γ(X, D) := Lf.comp (e.symm.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hTv))
  have hnat : ∀ z, (π.app (X.basicOpen v)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hvD z) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hTv ((π.app D).hom z) := fun z =>
    congrArg (fun g => g.hom z) (π.naturality (homOfLE hvD).op)
  have hιφ : ∀ z, ι ((π.app D).hom z) = algebraMap Γ(X, D) (FractionRing Γ(X, D)) z := by
    intro z
    simp only [ι, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [← hnat]
    have : e.symm ((π.app (X.basicOpen v)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hvD z)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hvD z := e.symm_apply_apply _
    rw [this]
    exact IsLocalization.lift_eq (M := Submonoid.powers v) hunit z
  have hLinj : Function.Injective Lf := by
    rw [IsLocalization.lift_injective_iff]
    intro x x'
    rw [(IsLocalization.injective (M := Submonoid.powers v) Γ(X, X.basicOpen v)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hv0)).eq_iff,
      (IsFractionRing.injective Γ(X, D) (FractionRing Γ(X, D))).eq_iff]
  have hιinj : Function.Injective ι := fun c c' h => hres_inj' c c' (e.symm.injective (hLinj h))
  obtain ⟨P, hPm, hP⟩ := hint c
  have hιc : IsIntegral Γ(X, D) (ι c) := ⟨P, hPm, by
    have hcomp : ι.comp (π.app D).hom = algebraMap Γ(X, D) (FractionRing Γ(X, D)) := RingHom.ext hιφ
    rw [← hcomp, ← Polynomial.hom_eval₂, hP, map_zero]⟩
  obtain ⟨a₀, ha₀⟩ := IsIntegrallyClosed.isIntegral_iff.1 hιc
  exact ⟨a₀, hιinj (by rw [hιφ, ha₀])⟩

section

variable {R : Type u} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_notMem_mem_other_minimalPrimes (hQ : (minimalPrimes R).Finite) {q P : Ideal R} (hq : q ∈ minimalPrimes R)
    [hP : P.IsPrime] (h : ∀ q' ∈ minimalPrimes R, q' ≤ P → q' = q) :
    ∃ a, a ∉ P ∧ ∀ q' ∈ minimalPrimes R, q' ≠ q → a ∈ q' := by
  classical
  by_cases hJ : (hQ.toFinset.erase q).inf id ≤ P
  · obtain ⟨q', hq's, hq'P⟩ := hP.inf_le'.1 hJ
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hq's
    exact absurd (h q' hq's.2 hq'P) hq's.1
  · obtain ⟨a, haJ, haP⟩ := SetLike.not_le_iff_exists.1 hJ
    refine ⟨a, haP, fun q' hq' hne => ?_⟩
    have hs : q' ∈ hQ.toFinset.erase q := by
      rw [Finset.mem_erase, Set.Finite.mem_toFinset]
      exact ⟨hne, hq'⟩
    exact Finset.inf_le (f := id) hs haJ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.eq_zero_of_mem_minimalPrimes [IsReduced R] {a : R} (h : ∀ q ∈ minimalPrimes R, a ∈ q) : a = 0 := by
  have ha : a ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.2 h
  rw [minimalPrimes, Ideal.sInf_minimalPrimes] at ha
  obtain ⟨n, hn⟩ : ∃ n, a ^ n ∈ (⊥ : Ideal R) := ha
  exact IsReduced.eq_zero a ⟨n, Ideal.mem_bot.1 hn⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.eq_of_le_of_mem_minimalPrimes {r : Ideal R} (hr : r ∈ minimalPrimes R) :
    ∀ q' ∈ minimalPrimes R, q' ≤ r → q' = r := fun q' hq' hle =>
  le_antisymm hle (hr.2 hq'.1 hle)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_mul_notMem_isDomain_away [IsNoetherianRing R] [IsReduced R] (p : Ideal R) [hp : p.IsPrime]
    [IsDomain (Localization.AtPrime p)] (f : R) (hf : f ∉ p) :
    ∃ t, f * t ∉ p ∧ IsDomain (Localization.Away (f * t)) := by
  have hQ := minimalPrimes.finite_of_isNoetherianRing R
  obtain ⟨q₀, hq₀, hq₀p⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := p) bot_le
  have hq₀P : q₀.IsPrime := hq₀.1.1
  have huniq : ∀ q ∈ minimalPrimes R, q ≤ p → q = q₀ := by
    intro q hq hqp
    by_contra hne
    have hqP : q.IsPrime := hq.1.1
    obtain ⟨a, ha₀, ha⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_notMem_mem_other_minimalPrimes hQ hq₀ (P := q₀) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.eq_of_le_of_mem_minimalPrimes hq₀)
    obtain ⟨b, hb, hb'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_notMem_mem_other_minimalPrimes hQ hq (P := q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.eq_of_le_of_mem_minimalPrimes hq)
    have hab : a * b = 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.eq_zero_of_mem_minimalPrimes fun q' hq' => by
      by_cases h : q' = q₀
      · subst h
        exact Ideal.mul_mem_left _ _ (hb' _ hq' (Ne.symm hne))
      · exact Ideal.mul_mem_right _ _ (ha q' hq' h)
    have h0 : algebraMap R (Localization.AtPrime p) a * algebraMap R (Localization.AtPrime p) b = 0 := by
      rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.1 h0 with h | h
    · obtain ⟨⟨m, hm⟩, hma⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ _).1 h
      rcases hq₀P.mem_or_mem (show m * a ∈ q₀ by rw [hma]; exact q₀.zero_mem) with h' | h'
      · exact hm (hq₀p h')
      · exact ha₀ h'
    · obtain ⟨⟨m, hm⟩, hmb⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ _).1 h
      rcases hqP.mem_or_mem (show m * b ∈ q by rw [hmb]; exact q.zero_mem) with h' | h'
      · exact hm (hqp h')
      · exact hb h'
  obtain ⟨t, htp, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_notMem_mem_other_minimalPrimes hQ hq₀ (P := p) huniq
  have hup : f * t ∉ p := fun h => (hp.mem_or_mem h).elim hf htp
  refine ⟨t, hup, ?_⟩
  have hdisj : Disjoint (Submonoid.powers (f * t) : Set R) (q₀ : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hup (hq₀p (hq₀P.mem_of_pow_mem n hn))
  have hprime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (f * t))
    (Localization.Away (f * t)) q₀ hq₀P hdisj
  have hbot : q₀.map (algebraMap R (Localization.Away (f * t))) = ⊥ := by
    rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_bot]
    have hat : a * t = 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.eq_zero_of_mem_minimalPrimes fun q' hq' => by
      by_cases h : q' = q₀
      · subst h
        exact Ideal.mul_mem_right _ _ ha
      · exact Ideal.mul_mem_left _ _ (ht q' hq' h)
    have hu : IsUnit (algebraMap R (Localization.Away (f * t)) (f * t)) :=
      IsLocalization.Away.algebraMap_isUnit (f * t)
    have h2 : algebraMap R (Localization.Away (f * t)) a * algebraMap R _ (f * t) = 0 := by
      rw [← map_mul, show a * (f * t) = f * (a * t) by ring, hat, mul_zero, map_zero]
    exact hu.mul_left_eq_zero.1 h2
  rw [hbot] at hprime
  exact IsDomain.of_bot_isPrime _

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.fromSpec_apply_mem_basicOpen_iff {X : Scheme.{u}} (U : X.affineOpens) (y : PrimeSpectrum Γ(X, U.1))
    (g : Γ(X, U.1)) : U.2.fromSpec y ∈ X.basicOpen g ↔ g ∉ y.asIdeal := by
  change y ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen g ↔ _
  rw [U.2.fromSpec_preimage_basicOpen]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.fromSpec_apply_mem {X : Scheme.{u}} (U : X.affineOpens) (y : PrimeSpectrum Γ(X, U.1)) :
    U.2.fromSpec y ∈ U.1 := by
  have : U.2.fromSpec y ∈ Set.range U.2.fromSpec := ⟨y, rfl⟩
  rwa [U.2.range_fromSpec] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_basicOpen_le_isDomain_isIntegrallyClosed {X : Scheme.{u}} [IsNoetherian X] [IsReduced X] (I : X.IdealSheafData)
    (hnorm : ∀ x : X, x ∉ I.support → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.affineOpens) (y : PrimeSpectrum Γ(X, U.1)) {f : Γ(X, U.1)} (hfI : f ∈ I.ideal U)
    (hfy : f ∉ y.asIdeal) :
    ∃ u : Γ(X, U.1), u ∉ y.asIdeal ∧ X.basicOpen u ≤ X.basicOpen f ∧ IsDomain Γ(X, X.basicOpen u) ∧
      IsIntegrallyClosed Γ(X, X.basicOpen u) := by
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  have hxU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.fromSpec_apply_mem U y
  have hxf : U.2.fromSpec y ∈ X.basicOpen f := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.fromSpec_apply_mem_basicOpen_iff U y f).2 hfy
  have hx := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.notMem_support_of_mem_basicOpen I U hfI _ hxf
  letI : Algebra Γ(X, U.1) (X.presheaf.stalk (U.2.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨_, hxU⟩
  have hloc := U.2.isLocalization_stalk' y hxU
  have hloc2 : IsLocalization y.asIdeal.primeCompl (X.presheaf.stalk (U.2.fromSpec y)) := hloc
  have hdx : IsDomain (X.presheaf.stalk (U.2.fromSpec y)) := (hnorm _ hx).1
  have : IsDomain (Localization.AtPrime y.asIdeal) :=
    (IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime y.asIdeal)
      (X.presheaf.stalk (U.2.fromSpec y))).injective.isDomain _
  obtain ⟨t, hut, hdom⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_mul_notMem_isDomain_away y.asIdeal f hfy
  refine ⟨f * t, hut, ?_, ?_, ?_⟩
  · rw [Scheme.basicOpen_mul]
    exact inf_le_left
  · have := U.2.isLocalization_basicOpen (f * t)
    exact (IsLocalization.algEquiv (Submonoid.powers (f * t)) Γ(X, X.basicOpen (f * t))
      (Localization.Away (f * t))).injective.isDomain _
  · set D := X.basicOpen (f * t) with hDdef
    have hD : IsAffineOpen D := U.2.basicOpen _
    have hDf : D ≤ X.basicOpen f := by
      rw [hDdef, Scheme.basicOpen_mul]
      exact inf_le_left
    have : IsDomain Γ(X, D) := by
      have := U.2.isLocalization_basicOpen (f * t)
      exact (IsLocalization.algEquiv (Submonoid.powers (f * t)) Γ(X, X.basicOpen (f * t))
        (Localization.Away (f * t))).injective.isDomain _
    refine IsIntegrallyClosed.of_localization_maximal fun p _ hpm => ?_
    let z : PrimeSpectrum Γ(X, D) := ⟨p, hpm.isPrime⟩
    have hz : hD.fromSpec z ∈ D := by
      have : hD.fromSpec z ∈ Set.range hD.fromSpec := ⟨z, rfl⟩
      rwa [hD.range_fromSpec] at this
    letI : Algebra Γ(X, D) (X.presheaf.stalk (hD.fromSpec z)) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨_, hz⟩
    have hloc' := hD.isLocalization_stalk' z hz
    have hic : IsIntegrallyClosed (X.presheaf.stalk (hD.fromSpec z)) :=
      (hnorm _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.notMem_support_of_mem_basicOpen I U hfI _ (hDf hz))).2
    have hloc2 : IsLocalization p.primeCompl (X.presheaf.stalk (hD.fromSpec z)) := hloc'
    exact IsIntegrallyClosed.of_equiv
      (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk (hD.fromSpec z))
        (Localization.AtPrime p)).toRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.isIntegral_app_comp_of_isBlowupAlong {X W B : Scheme.{u}} (ν : W ⟶ B) (b : B ⟶ X) [IsFinite ν] (I : X.IdealSheafData)
    (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b I) (D : X.Opens) (hD : IsAffineOpen D) (hDS : ∀ z ∈ D, z ∉ I.support) :
    ((ν ≫ b).app D).hom.IsIntegral := by
  have hbS : IsIso (b ∣_ I.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b I hb
  have hDS' : D ≤ I.support.compl := fun z hz => hDS z hz
  have : IsIso (b ∣_ D) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le b I.support.compl hDS'
  have hbij := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.app_bijective_of_isIso_restrict b D
  have : IsAffine D.toScheme := hD
  have haff : IsAffineOpen (b ⁻¹ᵁ D) := IsAffine.of_isIso (b ∣_ D)
  have hfin := ν.finite_app (b ⁻¹ᵁ D) haff
  change ((ν.app (b ⁻¹ᵁ D)).hom.comp (b.app D).hom).IsIntegral
  exact RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ hbij.2) hfin.to_isIntegral

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.isIrreducible_of_isDomain {X : Scheme.{u}} {D : X.Opens} (hD : IsAffineOpen D) [IsDomain Γ(X, D)] :
    IsIrreducible (D : Set X) := by
  rw [← hD.range_fromSpec, ← Set.image_univ]
  have : IrreducibleSpace (PrimeSpectrum Γ(X, D)) := inferInstance
  exact (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum Γ(X, D))).image _
    hD.fromSpec.continuous.continuousOn

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_pow_mul_mem_range_app_of_isNormalizedBlowup {X W : Scheme.{u}} [IsNoetherian X] [IsReduced X] (π : W ⟶ X) [IsProper π]
    (I : X.IdealSheafData) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) (hI : IsNowhereDense (I.support : Set X))
    (hnorm : ∀ x : X, x ∉ I.support → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.affineOpens) (s : Γ(W, π ⁻¹ᵁ U.1)) :
    ∃ m : ℕ, ∀ y ∈ I.ideal U ^ m, ∃ r, (π.app U.1).hom y * s = (π.app U.1).hom r := by
  obtain ⟨V, hVi, hVd, hpre, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_dense_open_isIso_restrict_of_isNormalizedBlowup hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isNowhereDense I hI)
  have hN' := hN
  obtain ⟨B, b, ν, hb, rfl, hfin, hnormW, -⟩ := hN'
  have : IsReduced W := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowers.isReduced_of_isNormalScheme hnormW
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  set ψ := ((ν ≫ b).app U.1).hom with hψ
  let Ann : Ideal Γ(X, U.1) :=
    { carrier := {r | ∃ r', ψ r * s = ψ r'}
      add_mem' := fun {a c} ⟨a', ha⟩ ⟨c', hc⟩ => ⟨a' + c', by rw [map_add, add_mul, ha, hc, map_add]⟩
      zero_mem' := ⟨0, by rw [map_zero, zero_mul]⟩
      smul_mem' := fun c {r} ⟨r', h⟩ => ⟨c * r', by rw [smul_eq_mul, map_mul, mul_assoc, h, map_mul]⟩ }
  suffices hrad : I.ideal U ≤ Ann.radical by
    obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
    exact ⟨m, fun y hy => hm hy⟩
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨hAP, hP⟩ => ?_
  by_contra hIP
  obtain ⟨f, hfI, hfP⟩ := SetLike.not_le_iff_exists.1 hIP
  let yP : PrimeSpectrum Γ(X, U.1) := ⟨P, hP⟩
  obtain ⟨u, huP, huf, hdom, hic⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_basicOpen_le_isDomain_isIntegrallyClosed I hnorm U yP hfI hfP
  have hD : IsAffineOpen (X.basicOpen u) := U.2.basicOpen u
  have hDS : ∀ z ∈ X.basicOpen u, z ∉ I.support := fun z hz =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.notMem_support_of_mem_basicOpen I U hfI z (huf hz)
  have hint := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.isIntegral_app_comp_of_isBlowupAlong ν b I hb (X.basicOpen u) hD hDS
  have hirr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.isIrreducible_of_isDomain hD
  have hDU : X.basicOpen u ≤ U.1 := X.basicOpen_le u
  have hPD : (ν ≫ b) ⁻¹ᵁ X.basicOpen u ≤ (ν ≫ b) ⁻¹ᵁ U.1 := fun w hw => hDU hw
  obtain ⟨a₀, ha₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_app_apply_eq_of_isIntegrallyClosed (ν ≫ b) (X.basicOpen u) hD hint hirr V hVd hpre (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hPD s)
  have := U.2.isLocalization_basicOpen u
  obtain ⟨⟨r', ⟨_, k, rfl⟩⟩, hr'⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) a₀
  have hmk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hDU (u ^ k) * a₀ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hDU r' := by
    rw [← hr']
    exact IsLocalization.mk'_spec' (M := Submonoid.powers u) (S := Γ(X, X.basicOpen u)) r' ⟨u ^ k, k, rfl⟩
  have hnat : ∀ z, ((ν ≫ b).app (X.basicOpen u)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hDU z) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hPD (ψ z) := fun z =>
    congrArg (fun g => g.hom z) ((ν ≫ b).naturality (homOfLE hDU).op)
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hPD (ψ (u ^ k) * s - ψ r') = 0 := by
    rw [map_sub, map_mul, ← hnat, ← hnat, ← ha₀, ← map_mul, hmk, sub_self]
  have hcpt : IsCompact (((ν ≫ b) ⁻¹ᵁ U.1 : W.Opens) : Set W) :=
    QuasiCompact.isCompact_preimage _ U.1.2 U.2.isCompact
  obtain ⟨N, hN0⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact W hcpt
    (ψ (u ^ k) * s - ψ r') (ψ u) (by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.ext_of_germ_eq
      intro w hw
      rw [map_zero]
      have hwD : w ∈ (ν ≫ b) ⁻¹ᵁ X.basicOpen u := by
        rw [Scheme.preimage_basicOpen]
        exact hw
      show W.presheaf.germ _ w hw (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict (W.basicOpen_le _) _) = 0
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.germ_restrict, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.germ_restrict hPD w hwD, heq, map_zero])
  have hmem : u ^ (N + k) ∈ Ann := by
    refine ⟨u ^ N * r', ?_⟩
    rw [← sub_eq_zero]
    have e : ψ (u ^ (N + k)) * s - ψ (u ^ N * r') = ψ u ^ N * (ψ (u ^ k) * s - ψ r') := by
      rw [pow_add, map_mul, map_mul, map_pow]
      ring
    rw [e, hN0]
  exact huP (hP.mem_of_pow_mem _ (hAP hmem))

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupSectionsSupplement
