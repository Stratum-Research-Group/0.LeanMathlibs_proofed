import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.DomainNeighborhoods
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.exists_affine_domain_nbhd_of_stalk {X : Scheme.{u}} [IsLocallyNoetherian X] [IsReduced X] (x : X)
    [IsDomain (X.presheaf.stalk x)] : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ IsDomain Γ(X, U) := by
  classical
  obtain ⟨V, hV, hxV, -⟩ : ∃ V : X.Opens, V ∈ X.affineOpens ∧ x ∈ V ∧ V ≤ ⊤ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ (⊤ : X.Opens) from trivial)
  have hVa : IsAffineOpen V := hV
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  set p := hVa.primeIdealOf ⟨x, hxV⟩ with hp
  let _ : Algebra Γ(X, V) (X.presheaf.stalk x) := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxV⟩ : V)
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal := hVa.isLocalization_stalk ⟨x, hxV⟩
  set M : Set (Ideal Γ(X, V)) := {q | q ∈ minimalPrimes Γ(X, V) ∧ ¬ q ≤ p.asIdeal}
  have hMfin : M.Finite := ((⊥ : Ideal Γ(X, V)).finite_minimalPrimes_of_isNoetherianRing).subset
    fun q hq => hq.1
  have hsel : ∀ q ∈ M, ∃ a ∈ q, a ∉ p.asIdeal := fun q hq => Set.not_subset.mp hq.2
  let sel : Ideal Γ(X, V) → Γ(X, V) := fun q => if h : q ∈ M then Classical.choose (hsel q h) else 1
  have hsel_mem : ∀ q ∈ M, sel q ∈ q := fun q hq => by
    simp only [sel, dif_pos hq]; exact (Classical.choose_spec (hsel q hq)).1
  have hsel_nmem : ∀ q, sel q ∉ p.asIdeal := fun q => by
    by_cases hq : q ∈ M
    · simp only [sel, dif_pos hq]; exact (Classical.choose_spec (hsel q hq)).2
    · simp only [sel, dif_neg hq]; exact fun h => p.2.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  set s : Γ(X, V) := ∏ q ∈ hMfin.toFinset, sel q with hs
  have hsp : s ∉ p.asIdeal := by
    rw [hs, Ideal.IsPrime.prod_mem_iff]
    rintro ⟨q, -, hq⟩
    exact hsel_nmem q hq
  have hsM : ∀ q ∈ M, s ∈ q := fun q hq =>
    Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem sel (hMfin.mem_toFinset.mpr hq)) (hsel_mem q hq)
  have key : ∀ a : Γ(X, V), (∃ t ∉ p.asIdeal, t * a = 0) → a * s = 0 := by
    rintro a ⟨t, htp, hta⟩
    have hnil : a * s ∈ (⊥ : Ideal Γ(X, V)).radical := by
      rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro (q : Ideal Γ(X, V)) hq
      have hqp : q.IsPrime := hq.isPrime
      by_cases hle : q ≤ p.asIdeal
      · have ht : t ∉ q := fun h => htp (hle h)
        have : t * a ∈ q := by rw [hta]; exact q.zero_mem
        exact q.mul_mem_right _ ((hqp.mem_or_mem this).resolve_left ht)
      · exact q.mul_mem_left _ (hsM q ⟨hq, hle⟩)
    rw [Ideal.radical_bot_of_isReduced] at hnil
    exact hnil
  have hxD : x ∈ X.basicOpen s := by
    rw [Scheme.mem_basicOpen X s x hxV]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) p.asIdeal s).mpr hsp
  refine ⟨X.basicOpen s, hVa.basicOpen s, hxD, ?_⟩
  have := hVa.isLocalization_basicOpen s
  let φ := (X.presheaf.germ (X.basicOpen s) x hxD).hom
  refine Function.Injective.isDomain φ ?_
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hab⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) b
  have hspec := IsLocalization.mk'_spec Γ(X, X.basicOpen s) a (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)
  have hab' : IsLocalization.mk' Γ(X, X.basicOpen s) a (⟨s ^ n, n, rfl⟩ : Submonoid.powers s) = b := hab
  rw [hab'] at hspec
  have hres : ∀ r : Γ(X, V), φ (algebraMap Γ(X, V) Γ(X, X.basicOpen s) r) =
      algebraMap Γ(X, V) (X.presheaf.stalk x) r := by
    intro r
    show (X.presheaf.germ (X.basicOpen s) x hxD).hom
      ((X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom r) = (X.presheaf.germ V x hxV).hom r
    rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]
  have ha0 : algebraMap Γ(X, V) (X.presheaf.stalk x) a = 0 := by
    rw [← hres, ← hspec, map_mul, hb, zero_mul]
  obtain ⟨⟨t, htp⟩, hta⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ a).mp ha0
  have has := key a ⟨t, htp, hta⟩
  have hunit : IsUnit (algebraMap Γ(X, V) Γ(X, X.basicOpen s) s) := IsLocalization.Away.algebraMap_isUnit s
  have hA : algebraMap Γ(X, V) Γ(X, X.basicOpen s) a = 0 := by
    have := congrArg (algebraMap Γ(X, V) Γ(X, X.basicOpen s)) has
    rw [map_mul, map_zero] at this
    exact (hunit.mul_left_eq_zero).mp this
  have hun : IsUnit (algebraMap Γ(X, V) Γ(X, X.basicOpen s) (s ^ n)) := by
    rw [map_pow]; exact hunit.pow n
  rw [hA] at hspec
  exact (hun.mul_left_eq_zero).mp hspec

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.exists_affine_domain_nbhd {k : Type u} [Field k] {s : ℕ} (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : Y.variety.X) :
    ∃ U : Y.variety.X.Opens, IsAffineOpen U ∧ y ∈ U ∧ IsDomain Γ(Y.variety.X, U) := by
  have := Y.variety.lft
  have := Y.variety.reduced
  have : IsLocallyNoetherian Y.variety.X := LocallyOfFiniteType.isLocallyNoetherian Y.variety.s
  obtain ⟨hreg, -⟩ := Y.admissible.2.1 y
  have : IsDomain (Y.variety.X.presheaf.stalk y) := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.exists_affine_domain_nbhd_of_stalk y

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.DomainNeighborhoods
