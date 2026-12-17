import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.AdmissibleRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRuleBlowup.RegularCharts
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRuleBlowup.chartRing_one_bijective {R : Type u} [CommRing R] :
    Function.Bijective (algebraMap R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing ({1} : Finset R) 1)) := by
  have hinj : Function.Injective (algebraMap R (Localization.Away (1 : R))) :=
    IsLocalization.injective (M := Submonoid.powers (1 : R)) (Localization.Away (1 : R)) (by
      intro z hz
      obtain ⟨n, rfl⟩ := hz
      show (1 : R) ^ n ∈ _
      rw [one_pow]; exact one_mem _)
  refine ⟨fun a b h => hinj ?_, fun c => ?_⟩
  · have := congrArg (fun z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing ({1} : Finset R) 1 => (z : Localization.Away (1 : R))) h
    simpa using this
  · obtain ⟨⟨a, m⟩, hm⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (1 : R)) (c : Localization.Away (1 : R))
    have hm1 : m = 1 := by
      obtain ⟨n, hn⟩ := m.2
      exact Subtype.ext (by rw [← hn]; show (1 : R) ^ n = 1; rw [one_pow])
    refine ⟨a, Subtype.ext ?_⟩
    simp only at hm
    rw [← hm, hm1, IsLocalization.mk'_one]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRuleBlowup.regular_chart_one {R : Type u} [CommRing R] [IsLocalRing R] [IsRegularLocalRing R]
    (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing ({1} : Finset R) 1)) [P.IsPrime]
    (hP : P.comap (algebraMap R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing ({1} : Finset R) 1)) = IsLocalRing.maximalIdeal R) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  let eR : R ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing ({1} : Finset R) 1 := RingEquiv.ofBijective _ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRuleBlowup.chartRing_one_bijective
  have hH : (IsLocalRing.maximalIdeal R).primeCompl.map eR.toMonoidHom = P.primeCompl := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      intro hz
      apply hw
      rw [← hP]
      exact hz
    · intro hz
      refine ⟨eR.symm z, ?_, by simp⟩
      intro hm
      rw [← hP] at hm
      apply hz
      have : algebraMap R _ (eR.symm z) = z := eR.apply_symm_apply z
      have hm' : algebraMap R _ (eR.symm z) ∈ P := hm
      rwa [this] at hm'
  let e1 : Localization.AtPrime (IsLocalRing.maximalIdeal R) ≃+* Localization.AtPrime P :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (IsLocalRing.maximalIdeal R))
      (Localization.AtPrime P) eR hH
  let e0 : R ≃ₐ[R] Localization.AtPrime (IsLocalRing.maximalIdeal R) :=
    IsLocalization.atUnits R (IsLocalRing.maximalIdeal R).primeCompl (by
      intro z hz
      exact IsLocalRing.notMem_maximalIdeal.mp hz)
  exact IsRegularLocalRing.of_ringEquiv (e0.toRingEquiv.trans e1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRuleBlowup.exists_monomial_generators (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u}) (hR : R.IsAdmissible) (V : Scheme.{u}) (f : Γ(V, ⊤)) (x : V)
    (hFin : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f)) (htx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x)) :
    ∃ s : Finset (V.presheaf.stalk x), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal R V f x = Ideal.span ↑s ∧
      ∃ hs : ∀ a ∈ s, Associates.mk a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid (V.presheaf.germ ⊤ x trivial f),
        {q : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid (V.presheaf.germ ⊤ x trivial f) | ∃ (a : V.presheaf.stalk x) (ha : a ∈ s),
          (⟨Associates.mk a, hs a ha⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid (V.presheaf.germ ⊤ x trivial f)) ∣ q} = R.centerSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x) := by
  classical
  obtain ⟨s0, hs0K, hgen⟩ := hR.2.2.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x) hFin htx ⟨htx, x, ⟨MulEquiv.refl _⟩⟩
  have hex : ∀ q : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x, ∃ a : V.presheaf.stalk x,
      Associates.mk a = (q : Associates (V.presheaf.stalk x)) :=
    fun q => Associates.exists_rep _
  choose rep hrep using hex
  have hrepM : ∀ q : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x, Associates.mk (rep q) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid (V.presheaf.germ ⊤ x trivial f) := fun q => by
    rw [hrep q]; exact q.2
  refine ⟨s0.image rep, ?_, ?_⟩
  · apply le_antisymm
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal, Ideal.span_le]
      rintro a ⟨h, hK⟩
      obtain ⟨i, hi, pp, hpp⟩ := hgen _ hK
      have hmk : Associates.mk a = Associates.mk (rep i * rep pp) := by
        rw [← Associates.mk_mul_mk, hrep, hrep]
        exact congrArg Subtype.val hpp
      obtain ⟨w, hw⟩ := (Associates.mk_eq_mk_iff_associated.mp hmk).symm
      rw [← hw, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem rep hi)))
    · rw [Ideal.span_le]
      intro a ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      refine Ideal.subset_span ⟨hrepM q, ?_⟩
      have : (⟨Associates.mk (rep q), hrepM q⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x) = q := Subtype.ext (hrep q)
      rw [this]; exact hs0K hq
  · refine ⟨fun a ha => by
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ha
      exact hrepM q, ?_⟩
    ext q
    constructor
    · rintro ⟨a, ha, c, hc⟩
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp ha
      have : (⟨Associates.mk (rep q0), hrepM q0⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x) = q0 := Subtype.ext (hrep q0)
      rw [this] at hc
      rw [hc]
      exact hR.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x) q0 (hs0K hq0) c
    · intro hq
      obtain ⟨i, hi, pp, hpp⟩ := hgen q hq
      refine ⟨rep i, Finset.mem_image_of_mem rep hi, pp, ?_⟩
      have : (⟨Associates.mk (rep i), hrepM i⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x) = i := Subtype.ext (hrep i)
      rw [this]; exact hpp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRuleBlowup.not_unit_of_toric_chart (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
    (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (f' : K)
    (hrad : ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f'}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α})
    (R' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) (hR' : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (hAR : A ≤ R')
    (hnu : ¬ ∃ g ∈ R', f' * g = 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R' := by
  have hαA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ (A : Set K) := by
    rw [← hT.range]; exact ⟨_, hT.σmono ⟨α, hT.αint.1⟩⟩
  have hαR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ R' := hAR hαA
  refine ⟨hαR, fun hU => hnu ?_⟩
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α} :=
    ⟨hαR, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  rw [← hrad R' hR'] at h1
  obtain ⟨-, n, hn⟩ := h1
  have hn' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ^ n ∈ Submodule.span R' ({f'} : Set K) := by
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f'}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f'} := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn; rw [Submodule.span_eq]
    rw [this] at hn; exact hn
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hn'
  have hc' : (c : K) * f' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ^ n := hc
  have hne : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ^ n ≠ 0 := pow_ne_zero _ hU.2.1
  refine ⟨(c : K) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α)⁻¹ ^ n, R'.mul_mem c.2 (R'.pow_mem hU.2.2 n), ?_⟩
  rw [inv_pow, ← mul_assoc, mul_comm f', hc', mul_inv_cancel₀ hne]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRuleBlowup.monomial_rule_blowup_regular_of_charts (p : ℕ) [Fact p.Prime] (hBC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.BlowupCharts.{u}) (hRL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleLocallyGenerated.{u} p)
    (hTor : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricBoundaryMonoids.{u} p) (hAff : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.AffineStalkModel.{u}) (hCB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartBlowup.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleBlowupRegular.{u} p := by
  intro R hR V _ f hV
  obtain ⟨B, π, hbl, hch⟩ := hBC V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal R V f) (hRL R hR V f hV)
  refine ⟨B, π, hbl, fun b => ?_⟩
  by_cases hu : IsUnit (V.presheaf.germ ⊤ (π.base b) trivial f)
  · obtain ⟨k, hk, P, hP, ee, hPm⟩ := hch b {1} (by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal_eq_top_of_isUnit R hR V f _ hu, Finset.coe_singleton, Ideal.span_singleton_one])
    rw [Finset.mem_singleton] at hk
    subst hk
    have := hV.1 _ hu
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRuleBlowup.regular_chart_one P hPm
    exact IsRegularLocalRing.of_ringEquiv ee.symm
  · obtain ⟨K, _, _, _, A, r, Q, e, α, hT, f', hCh, hrad, U, hxU, ε, hεf⟩ := hV.2 _ hu
    obtain ⟨Px, hPx, e', he'⟩ := hAff (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K V U A ε (π.base b) hxU
    have hR' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A Px ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A := ⟨Px, hPx, rfl⟩
    have hAR : A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A Px := fun z hz => Algebra.subset_adjoin (Or.inl hz)
    have hf'A : f' ∈ A := hεf ▸ (ε _).2
    have hcomp : ((e' (V.presheaf.germ ⊤ (π.base b) trivial f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A Px) : K) = f' := by
      have := he' (V.presheaf.map (homOfLE le_top).op f)
      rw [TopCat.Presheaf.germ_res_apply] at this
      rw [this, hεf]
    have hnu : ¬ ∃ g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A Px, f' * g = 1 := by
      rintro ⟨g, hg, hfg⟩
      apply hu
      have hU : IsUnit (e' (V.presheaf.germ ⊤ (π.base b) trivial f)) :=
        isUnit_iff_exists_inv.mpr ⟨⟨g, hg⟩, Subtype.ext (by
          show ((e' (V.presheaf.germ ⊤ (π.base b) trivial f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A Px) : K) * g = 1
          rw [hcomp, hfg])⟩
      simpa using hU.map e'.symm
    have hNU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRuleBlowup.not_unit_of_toric_chart p A hT f' hrad (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A Px) hR' hAR hnu
    obtain ⟨hTx, hFin⟩ := hTor V f hV
    obtain ⟨s, hJs, hs, hKs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRuleBlowup.exists_monomial_generators R hR V f (π.base b) hFin (hTx _)
    obtain ⟨k, hk, P, hP, ee, hPm⟩ := hch b s hJs
    have hkK : (⟨Associates.mk k, hs k hk⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid (V.presheaf.germ ⊤ (π.base b) trivial f)) ∈
        R.centerSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f (π.base b)) := by
      rw [← hKs]; exact ⟨k, hk, dvd_refl _⟩
    obtain ⟨hSat, hFS⟩ := hR.2.2.2.2.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f (π.base b)) hFin (hTx _)
      ⟨hTx _, π.base b, ⟨MulEquiv.refl _⟩⟩ _ hkK
    rw [← hKs] at hSat hFS
    have := hCB (V.presheaf.stalk (π.base b)) (V.presheaf.germ ⊤ (π.base b) trivial f) K A Q e α f' hT hCh hf'A
      hrad (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A Px) hR' hNU e' hcomp s k hk hs hSat hFS P hP hPm
    exact IsRegularLocalRing.of_ringEquiv ee.symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRuleBlowup.RegularCharts
