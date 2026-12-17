import Desingularization.FunctorialResolution.GoodSetups.Conditions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.ExtendedIdealInvariance
import Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.IsomorphismLoci
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsLocusOpen
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.GlobalCenterSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.FunctorialResolution.GoodSetups.Shrinking
open AlgebraicGeometry CategoryTheory Topology

universe u

section

variable {k : Type u} [Field k] {s j : ℕ}

private lemma exists_open_singular_subset [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (hξ : R.IsGenericUnresolvedPoint V ξ) :
    ∃ U : V.variety.X.Opens, ξ ∈ U ∧ R.unresolvedLocus V ∩ (U : Set V.variety.X) ⊆ closure {ξ} := by
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety V
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isClosed_singularImage k p s j R V)
  let F : Set V.variety.X := ⋃ t ∈ {t ∈ S | ξ ∉ t}, t
  have hF : IsClosed F := (hSf.subset (by intro t ht; exact ht.1)).isClosed_biUnion (fun t ht => hSc t ht.1)
  refine ⟨⟨Fᶜ, hF.isOpen_compl⟩, ?_, ?_⟩
  · intro h
    obtain ⟨t, ht, hξt⟩ := Set.mem_iUnion₂.mp h
    exact ht.2 hξt
  · rintro x ⟨hxS, hxU⟩
    rw [hS] at hxS
    obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp hxS
    by_cases hξt : ξ ∈ t
    · obtain ⟨η, hη⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
      have hηs : η ∈ R.unresolvedLocus V := by
        rw [hS]
        exact Set.mem_sUnion.mpr ⟨t, ht, hη.mem⟩
      have he : η = ξ := hξ.2 η hηs (hη.specializes hξt)
      rw [he] at hη
      rw [hη.def]
      exact hxt
    · exact (hxU (Set.mem_iUnion₂.mpr ⟨t, ⟨ht, hξt⟩, hxt⟩)).elim

private lemma mem_basicOpen_iff_not_mem_primeIdealOf {X : Scheme.{u}} [IsAffine X] (x : X) (g : Γ(X, ⊤)) :
    x ∈ X.basicOpen g ↔ g ∉ ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal := by
  have hU := isAffineOpen_top X
  have h1 : hU.fromSpec.base (hU.primeIdealOf ⟨x, trivial⟩) = x := hU.fromSpec_primeIdealOf ⟨x, trivial⟩
  have h2 : hU.fromSpec ⁻¹ᵁ (X.basicOpen g) = PrimeSpectrum.basicOpen g :=
    hU.fromSpec_preimage_basicOpen g
  constructor
  · intro h
    rw [← h1] at h
    have h3 : hU.primeIdealOf ⟨x, trivial⟩ ∈ hU.fromSpec ⁻¹ᵁ (X.basicOpen g) := h
    rw [h2] at h3
    exact (PrimeSpectrum.mem_basicOpen g _).mp h3
  · intro h
    have h3 : hU.primeIdealOf ⟨x, trivial⟩ ∈ PrimeSpectrum.basicOpen g :=
      (PrimeSpectrum.mem_basicOpen g _).mpr h
    rw [← h2] at h3
    have h4 : hU.fromSpec.base (hU.primeIdealOf ⟨x, trivial⟩) ∈ X.basicOpen g := h3
    rwa [h1] at h4

private lemma exists_domain_neighborhood_le {X : Scheme.{u}} [IsLocallyNoetherian X] [IsReduced X] (x : X)
    [IsDomain (X.presheaf.stalk x)] (U₀ : X.Opens) (hx₀ : x ∈ U₀) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ U₀ ∧ IsDomain Γ(X, U) := by
  classical
  obtain ⟨V, hV, hxV, hVU₀⟩ : ∃ V : X.Opens, V ∈ X.affineOpens ∧ x ∈ V ∧ V ≤ U₀ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx₀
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
  refine ⟨X.basicOpen s, hVa.basicOpen s, hxD, (X.basicOpen_le s).trans hVU₀, ?_⟩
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

private lemma singularIdeal_eq_prime (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (w : W.variety.X)
    (hw : w ∈ R.unresolvedLocus W) (hcl : R.unresolvedLocus W ⊆ closure {w}) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal := by
  have hkey : ∀ f : Γ(W.variety.X, ⊤), R.unresolvedLocus W ⊆ W.variety.X.zeroLocus (U := ⊤) {f} ↔ w ∈ W.variety.X.zeroLocus (U := ⊤) {f} := by
    intro f
    refine ⟨fun h => h hw, fun h y hy => ?_⟩
    have hwy : w ⤳ y := specializes_iff_mem_closure.mpr (hcl hy)
    exact hwy.mem_closed (Scheme.zeroLocus_isClosed _ _) h
  have hset : {f : Γ(W.variety.X, ⊤) | R.unresolvedLocus W ⊆ W.variety.X.zeroLocus (U := ⊤) {f}} =
      ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal : Set _) := by
    ext f
    rw [Set.mem_ofPred_eq, hkey f, Scheme.zeroLocus_singleton, SetLike.mem_coe]
    exact (not_congr (mem_basicOpen_iff_not_mem_primeIdealOf (X := W.variety.X) w f)).trans not_not
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal
  rw [hset, Ideal.span_eq]

end

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.exists_affine_domain_shrinking : _root_.Desingularization.FunctorialResolution.GoodSetups.AffineDomainShrinking.{u} := by
  intro k _ _ p _ _ s j R V ξ hξ
  obtain ⟨U₀, hξU₀, hsub⟩ := exists_open_singular_subset p R V ξ hξ
  have := V.variety.lft
  have := V.variety.reduced
  have : IsLocallyNoetherian V.variety.X := LocallyOfFiniteType.isLocallyNoetherian V.variety.s
  have : IsDomain (V.variety.X.presheaf.stalk ξ) :=
    @_root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _ _ (V.admissible.2.1 ξ).1
  obtain ⟨U, hU, hξU, hUU₀, hUd⟩ := exists_domain_neighborhood_le ξ U₀ hξU₀
  have : IsAffine U := hU
  have hdom : IsDomain Γ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict V U).variety.X, ⊤) :=
    MulEquiv.isDomain _ U.topIso.commRingCatIsoToRingEquiv.toMulEquiv
  let a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict V U) V := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.id V)
  have hval : ∀ y, a.morphism y = (y : U).val := fun y => by
    show (U.ι ≫ 𝟙 _) y = _
    rw [Category.comp_id]
    rfl
  have hgen : R.IsGenericUnresolvedPoint (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict V U) ⟨ξ, hξU⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isGenericUnresolvedPoint_restrict _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff R V U ξ hξU hξ
  have hsW := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.singularImage_eq_preimage R _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff a
  refine ⟨_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict V U, inferInstance, hdom, a, ⟨ξ, hξU⟩, (hval _).trans rfl, hgen,
    singularIdeal_eq_prime R _ _ _ hgen.1 fun y hy => ?_⟩
  rw [hsW, Set.mem_preimage, hval] at hy
  have hy' : ξ ⤳ (y : U).val := specializes_iff_mem_closure.mpr (hsub ⟨hy, hUU₀ (y : U).2⟩)
  have hwy : (⟨ξ, hξU⟩ : U) ⤳ (y : U) := Topology.IsInducing.subtypeVal.specializes_iff.mp hy'
  exact specializes_iff_mem_closure.mp hwy

end

end Desingularization.FunctorialResolution.GoodSetups.Shrinking
