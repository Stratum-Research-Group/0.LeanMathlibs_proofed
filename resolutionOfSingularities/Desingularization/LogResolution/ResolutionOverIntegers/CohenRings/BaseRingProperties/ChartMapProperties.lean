import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.NormalizedBlowupChartExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.ChartPointCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.KunzRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.NormalizedBlowupChartExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
variable {n : ℕ} {S : Type u} [CommRing S] {Co Cs : StrictLogChart p n S} {κ ko Ko ks Ks : Type u} [Field κ] [CharP κ p] [CommRing ko]
  [Field Ko] [Algebra ko Ko] [FaithfulSMul ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks] [FaithfulSMul ks Ks] {b : Bool}
  {so : DoubleChartSide p Co κ ko Ko} {ss : DoubleChartSide p Cs κ ks Ks} {Ro : Subalgebra ko Ko} {Rs : Subalgebra ks Ks}
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {red : Λ →+* κ} {e m : ℕ} {s₀ : Fin e → Λ} {t₀ : Fin m → Λ} {φ : Λ →+* Λ}

theorem exists_liesOnChart_normAt_eq_untiltRingNorm (hAC : MonicPolynomialsHaveRoots V) {C : StrictLogChart p n S} {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (η : ChartQuotient C →+* UntiltRing V ξ)
    (hne : η (Ideal.Quotient.mk _ C.monomial) ≠ 0) (hlt : untiltRingNorm V ξ (η (Ideal.Quotient.mk _ C.monomial)) < 1) :
    ∃ j, LiesOnChart V C j ∧ ∀ s, normAt V C j s = untiltRingNorm V ξ (η (Ideal.Quotient.mk _ s)) := by
  obtain ⟨j, h1, h2, h3⟩ := exists_liesOnChart_of_definingEquation_eq_zero V hAC C hξ (η.comp (Ideal.Quotient.mk _)) (by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]) hne hlt
  exact ⟨j, h1, fun s => by rw [normAt, untiltNorm_congr V h3, ← untiltRingNorm_mk V hξ, h2]; rfl⟩

theorem mk_mem_quotientPrime_iff {C : StrictLogChart p n S} {z : Ideal S} (h : C.definingEquation p ∈ z) (s : S) : Ideal.Quotient.mk _ s ∈ quotientPrime C z ↔ s ∈ z := by
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.2 ((Ideal.span_singleton_le_iff_mem z).2 h)]

theorem natCast_mem_completionIdeal (C : StrictLogChart p n S) : (p : S) ∈ C.completionIdeal := Ideal.subset_span (by simp)
theorem monomial_mem_completionIdeal (C : StrictLogChart p n S) : C.monomial ∈ C.completionIdeal := Ideal.subset_span (by simp)

theorem natCast_mem_span_monomial (C : StrictLogChart p n S) : (p : ChartQuotient C) ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial} :=
  Ideal.mem_span_singleton.2 ⟨Ideal.Quotient.mk _ C.g, by
    rw [← map_mul, ← map_natCast (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})), Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton_self _⟩

theorem exists_finiteType_chartQuotient_monomial (hAC : MonicPolynomialsHaveRoots V) (sc : LogLiftChart ss Rs) (Co : StrictLogChart p n S) :
    ∃ _ : Algebra κ (ChartQuotient (sc.twistedChart Co) ⧸ Ideal.span {Ideal.Quotient.mk (Ideal.span {(sc.twistedChart Co).definingEquation p}) (sc.twistedChart Co).monomial}),
      Algebra.FiniteType κ (ChartQuotient (sc.twistedChart Co) ⧸ Ideal.span {Ideal.Quotient.mk (Ideal.span {(sc.twistedChart Co).definingEquation p}) (sc.twistedChart Co).monomial}) :=
  (pointsCorrespond V sc hAC).kap (sc.twistedChart Co).g

theorem exists_liesOnChart_of_completionIdeal_le (hB : FrobeniusLiftBase Λ p κ red s₀ t₀ φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ) (sc : LogLiftChart ss Rs)
    (Co : StrictLogChart p n S) (z : Ideal sc.S') [z.IsPrime] (hz : sc.C'.completionIdeal ≤ z) :
    ∃ j, LiesOnChart V (sc.twistedChart Co) j ∧ ∀ s, s ∈ z ↔ normAt V (sc.twistedChart Co) j s < 1 := by
  have hpz := hz (natCast_mem_completionIdeal _)
  have hxz : (sc.twistedChart Co).monomial ∈ z := hz (monomial_mem_completionIdeal _)
  obtain ⟨h1, h2, h3, h4, h5⟩ := chartEquationQuotientIsRegularComplete.{u} (p := p) (FlatnessAndRegularity.kunzRegularity p) n sc.S' (sc.twistedChart Co) (sc.twistedChart Co).g z hpz hxz
  obtain ⟨_, _⟩ := exists_finiteType_chartQuotient_monomial hAC sc Co
  have : IsNoetherianRing (ChartQuotient (sc.twistedChart Co)) := h1
  have : (quotientPrime (sc.twistedChart Co) z).IsPrime := h3
  have : IsRegularLocalRing (Localization.AtPrime (quotientPrime (sc.twistedChart Co) z)) := h4
  have hFF := definingEquation_mem_of_mem (sc.twistedChart Co) z hpz hxz
  obtain ⟨ξ, η, hξ, hc, hne⟩ := exists_untiltRingHom_centered_monomial_ne_zero V hAC hB hF1 (sc.twistedChart Co) z hxz _ (natCast_mem_span_monomial _) h2
    ((Ideal.span_singleton_le_iff_mem _).2 ((mk_mem_quotientPrime_iff hFF _).2 hxz)) (monomial_ne_zero_of_isPartOfRegularSystemOfParameters _ z hpz hxz h5)
  obtain ⟨j, hj, hv⟩ := exists_liesOnChart_normAt_eq_untiltRingNorm hAC hξ η hne ((hc _).1 ((mk_mem_quotientPrime_iff hFF _).2 hxz))
  exact ⟨j, hj, fun s => by rw [hv, ← hc, mk_mem_quotientPrime_iff hFF]⟩

theorem exists_sub_mem_completionIdeal (sc : LogLiftChart ss Rs) (s : sc.S') :
    ∃ (a : sc.A') (sa : sc.S'), Ideal.Quotient.mk _ sa = sc.familyProperties.ι a ∧ s - sa ∈ sc.C'.completionIdeal := by
  obtain ⟨a, y, h⟩ := (sc.familyProperties.modπ 1).1 s
  obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (sc.familyProperties.ι a)
  refine ⟨a, sa, hsa, ?_⟩
  rw [← hsa, ← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨u, hu⟩ := h
  rw [show s - sa = u * sc.C'.definingEquation p + sc.C'.monomial ^ 1 * y by rw [hu]; ring, pow_one]
  exact add_mem (Ideal.mul_mem_left _ _ (definingEquation_mem_of_mem _ _ (natCast_mem_completionIdeal _) (monomial_mem_completionIdeal _))) (Ideal.mul_mem_right _ _ (monomial_mem_completionIdeal _))

theorem le_of_forall_chartOfAffine_mem (sc : LogLiftChart ss Rs) {z z' : Ideal sc.S'} (hz : sc.C'.completionIdeal ≤ z) (hz' : sc.C'.completionIdeal ≤ z')
    (h : ∀ (a : sc.A') s, Ideal.Quotient.mk _ s = sc.familyProperties.ι a → s ∈ z → s ∈ z') : z ≤ z' := fun s hs => by
  obtain ⟨a, sa, h1, h2⟩ := exists_sub_mem_completionIdeal sc s
  simpa using add_mem (hz' h2) (h a sa h1 (by simpa using sub_mem hs (hz h2)))

theorem exists_isCenter_of_areCorrespondingPoints {sc : LogLiftChart ss Rs} (jd : JacobianData V b sc Co) (rd : ChartMapData so Ro sc) {jo js : sc.S' →+* WittVector p O}
    (h : AreCorrespondingPoints V b (sc.twistedChart Co) sc.C' jo js) {z : Ideal sc.S'} (hz : ∀ s, s ∈ z ↔ normAt V (sc.twistedChart Co) jo s < 1) :
    ∃ Ro' ∈ spec rd.R₁, ∃ Rs' ∈ spec sc.A', AreCorrespondingPoints V b Co Cs (jo.comp sc.L.Φ) (js.comp sc.L.Φ) ∧
      so.IsCenter V (jo.comp sc.L.Φ) Ro' ∧ ss.IsCenter V (js.comp sc.L.Φ) Rs' ∧
      (∀ (a : rd.R₁) s, Ideal.Quotient.mk _ s = rd.ρ a → (s ∈ z ↔ ¬ IsUnitIn Ro' (a : Ko))) ∧
      ∀ (a : sc.A') s, Ideal.Quotient.mk _ s = sc.familyProperties.ι a → (s ∈ z ↔ ¬ IsUnitIn Rs' (a : Ks)) := by
  obtain ⟨Ro', h1, h2, h3⟩ := so.exists_isCenter_mem_spec_of_map_chartQuotient V jd.Lo rd.chart rd.sub rd.le rd.ρ (fun a s hs => jd.sameΦ ▸ rd.compat a s hs) h.1
  rw [jd.sameΦ] at h2 h3
  obtain ⟨Rs', h4, h5, h6⟩ := sc.exists_isCenter_mem_spec_affineRing V h.2.1
  refine ⟨Ro', h1, Rs', h4, AreCorrespondingPoints.comp_logLift jd.Lo sc.L jd.sameΦ h, h2, h5, fun a s hs => ?_, fun a s hs => ?_⟩
  · obtain ⟨w, hw, hc⟩ := h2.2
    rw [← (hc.2 _ ((so.b0.base.spec_iff.1 h1).2.1 a.2)).2, h3 w hw a s hs, hz]; norm_cast
  · obtain ⟨w, hw, hc⟩ := h5.2
    rw [← (hc.2 _ ((ss.b0.base.spec_iff.1 h4).2.1 a.2)).2, h6 w hw a s hs, hz, AreCorrespondingPoints.normAt_lt_one_iff jd.tilt' h]; norm_cast

theorem span_toRingHom_uniformizer_eq_span_monomial {sc : LogLiftChart ss Rs} (jd : JacobianData V b sc Co) (rd : ChartMapData so Ro sc) :
    Ideal.span {rd.ρ (Subalgebra.inclusion rd.le so.π)} = Ideal.span {Ideal.Quotient.mk _ (sc.twistedChart Co).monomial} := by
  rw [rd.compat _ _ so.hπ.symm, ← jd.sameΦ, show jd.Lo.Φ Co.monomial = (sc.twistedChart Co).monomial * jd.Lo.wπ from jd.Lo.hπ, map_mul,
    Ideal.span_singleton_mul_right_unit (jd.Lo.wπ_unit.map _)]

theorem finiteType_comp_quotient_uniformizer {sc : LogLiftChart ss Rs} (jd : JacobianData V b sc Co) (rd : ChartMapData so Ro sc) :
    ((Ideal.Quotient.mk (Ideal.span {rd.ρ (Subalgebra.inclusion rd.le so.π)})).comp rd.ρ).FiniteType := by
  classical
  rw [span_toRingHom_uniformizer_eq_span_monomial jd rd]
  obtain ⟨f, hf, -, hfs⟩ := sc.exists_surjective_map_chartQuotient_monomial (sc.twistedChart Co).g
  obtain ⟨σ, hσ⟩ := (Subalgebra.fg_top sc.A').2 sc.chart.1
  let D := ChartQuotient (sc.twistedChart Co) ⧸ Ideal.span {Ideal.Quotient.mk (Ideal.span {(sc.twistedChart Co).definingEquation p}) (sc.twistedChart Co).monomial}
  let f' : sc.A' →+* D := f
  let _ : Algebra rd.R₁ D := ((Ideal.Quotient.mk _).comp rd.ρ).toAlgebra
  refine ⟨⟨σ.image f', eq_top_iff.2 fun d _ => ?_⟩⟩
  obtain ⟨a, rfl⟩ : ∃ a, f' a = d := hf d
  have ha : a ∈ Algebra.adjoin ks (σ : Set sc.A') := hσ ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem f' hx))
  | algebraMap c =>
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (ss.fch.ι (algebraMap ks ss.R c))
    obtain ⟨a, y, hy⟩ := (so.fch.modπ 1).1 s
    obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (so.fch.ι a)
    rw [← hsa, ← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hy
    obtain ⟨u, hu⟩ := hy
    have e1 : f' (algebraMap ks sc.A' c) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (sc.L.Φ s)) :=
      hfs _ _ ((sc.compat _ s hs).trans (congrArg sc.familyProperties.ι (AlgHom.commutes _ c)))
    have e2 : algebraMap rd.R₁ D (Subalgebra.inclusion rd.le a) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (sc.L.Φ sa)) :=
      congrArg (Ideal.Quotient.mk _) (rd.compat a sa hsa)
    have e3 : f' (algebraMap ks sc.A' c) = algebraMap rd.R₁ D (Subalgebra.inclusion rd.le a) := by
      rw [e1, e2, Ideal.Quotient.eq, ← map_sub, ← map_sub, show s - sa = u * Co.definingEquation p + Co.monomial * y by rw [hu]; ring,
        ← jd.sameΦ, map_add, map_mul, map_mul, jd.Lo.map_equation_eq_unit_mul, show jd.Lo.Φ Co.monomial = (sc.twistedChart Co).monomial * jd.Lo.wπ from jd.Lo.hπ,
        map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), mul_zero, mul_zero,
        zero_add, map_mul, map_mul, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    rw [e3]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem (hx trivial) (hy trivial)

theorem chartMapProperties (hB : FrobeniusLiftBase Λ p κ red s₀ t₀ φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ) (P : MatchedPair V b so ss)
    {jo js : S →+* WittVector p O} (hP : AreCorrespondingPoints V b Co Cs jo js) (ho : so.IsCenter V jo Ro) (hs : ss.IsCenter V js Rs)
    {sc : LogLiftChart ss Rs} (jd : JacobianData V b sc Co) (rd : ChartMapData so Ro sc) : ChartMapProperties rd := by
  have bo := so.b0.base
  have bs := ss.b0.base
  have at' : ∀ (z : Ideal sc.S') [z.IsPrime], sc.C'.completionIdeal ≤ z → ∃ jo js : sc.S' →+* WittVector p O,
      ∃ Ro' ∈ spec rd.R₁, ∃ Rs' ∈ spec sc.A', AreCorrespondingPoints V b Co Cs (jo.comp sc.L.Φ) (js.comp sc.L.Φ) ∧
      so.IsCenter V (jo.comp sc.L.Φ) Ro' ∧ ss.IsCenter V (js.comp sc.L.Φ) Rs' ∧
      (∀ (a : rd.R₁) s, Ideal.Quotient.mk _ s = rd.ρ a → (s ∈ z ↔ ¬ IsUnitIn Ro' (a : Ko))) ∧
      ∀ (a : sc.A') s, Ideal.Quotient.mk _ s = sc.familyProperties.ι a → (s ∈ z ↔ ¬ IsUnitIn Rs' (a : Ks)) := fun z _ hz => by
    obtain ⟨j, hj, hv⟩ := exists_liesOnChart_of_completionIdeal_le hB hAC hF1 sc Co z hz
    obtain ⟨j', h⟩ := exists_areCorrespondingPoints_right hAC jd.tilt' hj
    exact ⟨j, j', exists_isCenter_of_areCorrespondingPoints jd rd h hv⟩
  have cc' : ∀ z : Ideal (ChartQuotient (sc.twistedChart Co)), rd.ρ (Subalgebra.inclusion rd.le so.π) ∈ z →
      sc.C'.completionIdeal ≤ z.comap (Ideal.Quotient.mk _) := fun z hz => by
    have h1 := (span_toRingHom_uniformizer_eq_span_monomial jd rd).symm.le.trans ((Ideal.span_singleton_le_iff_mem z).2 hz)
    refine Ideal.span_le.2 (Set.pair_subset ?_ (h1 (Ideal.mem_span_singleton_self _)))
    show Ideal.Quotient.mk _ (p : sc.S') ∈ z
    rw [map_natCast]; exact h1 (natCast_mem_span_monomial _)
  have lft : ∀ a : rd.R₁, ∃ s, Ideal.Quotient.mk _ s = rd.ρ a := fun a => Ideal.Quotient.mk_surjective _
  have lfs : ∀ a : sc.A', ∃ s, Ideal.Quotient.mk _ s = sc.familyProperties.ι a := fun a => Ideal.Quotient.mk_surjective _
  have hFF : (sc.twistedChart Co).definingEquation p ∈ sc.z := definingEquation_mem_of_mem _ _ (sc.ccz (natCast_mem_completionIdeal _)) (sc.ccz (monomial_mem_completionIdeal _))
  obtain ⟨j₀, j₀', Ro₀, ho₀, Rs₀, hs₀, hP₀, c₀, c₀', v₀, v₀'⟩ := at' sc.z sc.ccz
  have e₀ : Ro₀ = Ro := le_antisymm
    ((P.tubes _ _ _ _ _ _ _ _ hP hP₀ ho hs c₀ c₀').2 (le_of_mem_spec_of_isUnitIn bs sc.mem hs₀ fun a h => by
      obtain ⟨s, e⟩ := lfs a; exact (v₀' a s e).1 ((sc.hz a s e).2 h)))
    ((P.tubes _ _ _ _ _ _ _ _ hP₀ hP c₀ c₀' ho hs).2 (le_of_mem_spec_of_isUnitIn bs hs₀ sc.mem fun a h => by
      obtain ⟨s, e⟩ := lfs a; exact (sc.hz a s e).1 ((v₀' a s e).2 h)))
  subst e₀
  refine ⟨ho₀, fun a => ?_, span_toRingHom_uniformizer_eq_span_monomial jd rd, finiteType_comp_quotient_uniformizer jd rd, fun z z' hz hz' hπ e => ?_, fun z' q hz' hq _ hπ hπq hle => ?_⟩
  · obtain ⟨s, e⟩ := lft a
    rw [← e, mk_mem_quotientPrime_iff hFF]; exact v₀ a s e
  · have hπ' : rd.ρ (Subalgebra.inclusion rd.le so.π) ∈ z' := (Ideal.ext_iff.1 e _).1 hπ
    obtain ⟨j₁, j₁', R₁, h₁, R₁', h₁', P₁, c₁, c₁', v₁, v₁'⟩ := at' _ (cc' z hπ)
    obtain ⟨j₂, j₂', R₂, h₂, R₂', h₂', P₂, c₂, c₂', v₂, v₂'⟩ := at' _ (cc' z' hπ')
    have key : ∀ (a : rd.R₁), ¬ IsUnitIn R₁ a ↔ ¬ IsUnitIn R₂ a := fun a => by
      obtain ⟨s, e'⟩ := lft a
      rw [← v₁ a s e', ← v₂ a s e', Ideal.mem_comap, Ideal.mem_comap, e']; exact Ideal.ext_iff.1 e a
    have e' : R₁' = R₂' := le_antisymm
      ((P.tubes _ _ _ _ _ _ _ _ P₂ P₁ c₂ c₂' c₁ c₁').1 (le_of_mem_spec_of_isUnitIn bo h₂ h₁ fun a => (key a).2))
      ((P.tubes _ _ _ _ _ _ _ _ P₁ P₂ c₁ c₁' c₂ c₂').1 (le_of_mem_spec_of_isUnitIn bo h₁ h₂ fun a => (key a).1))
    subst e'
    exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective (le_antisymm
      (le_of_forall_chartOfAffine_mem sc (cc' z hπ) (cc' z' hπ') fun a s e h => (v₂' a s e).2 ((v₁' a s e).1 h))
      (le_of_forall_chartOfAffine_mem sc (cc' z' hπ') (cc' z hπ) fun a s e h => (v₁' a s e).2 ((v₂' a s e).1 h)))
  · obtain ⟨j₁, j₁', R₁, h₁, R₁', h₁', P₁, c₁, c₁', v₁, v₁'⟩ := at' _ (cc' z' hπ)
    have hq' : localizationAt rd.R₁ q ∈ spec rd.R₁ := ⟨q, hq, rfl⟩
    have hU : ∀ a : rd.R₁, ¬ IsUnitIn (localizationAt rd.R₁ q) (a : Ko) ↔ a ∈ q := fun a => by
      obtain ⟨q', -, h1, h2, -⟩ := bo.atPrime (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.le_localizationAt _ q) hq'
      refine ⟨fun h => by_contra fun hn => h (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.isUnitIn_localizationAt hn), fun h hu => ?_⟩
      obtain ⟨x, y, hy, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.mem_localizationAt hq).1 hu.2.2
      refine hy (?_ : y ∈ q)
      have : y = x * a := Subtype.ext (by
        have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.coe_ne_zero_of_not_mem hy; have := hu.2.1
        push_cast; field_simp at e ⊢; linear_combination e)
      rw [this]; exact q.mul_mem_left _ h
    obtain ⟨j₂, hj₂, c₂⟩ := P.pto _ (rd.sub hq') fun h1 => by
      rw [so.boundaryIdeal_eq_span_uniformizer (rd.sub hq')] at h1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
      have h0 : (so.π : Ko) ≠ 0 := fun h => by rw [h, smul_zero] at hc; exact zero_ne_one hc
      refine (hU _).2 hπq ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.le_localizationAt _ _ (rd.le so.π.2), h0, ?_⟩
      show (so.π : Ko)⁻¹ ∈ _
      rw [← eq_inv_of_mul_eq_one_left hc]; exact c.2
    obtain ⟨j₂', P₂⟩ := exists_areCorrespondingPoints_right hAC P.tilt hj₂
    obtain ⟨R₂', c₂', -⟩ := (doubleChartSide_hasCenters V ss).cen _ P₂.2.1
    have l₁ : R₁' ≤ R₂' := (P.tubes _ _ _ _ _ _ _ _ P₂ P₁ c₂ c₂' c₁ c₁').1 (le_of_mem_spec_of_isUnitIn bo hq' h₁ fun a h => by
      obtain ⟨s, e⟩ := lft a
      exact (v₁ a s e).1 (by rw [Ideal.mem_comap, e]; exact hle ((hU a).1 h)))
    have h₂' : R₂' ∈ spec sc.A' := ss.b0.var.chart_mem ss.blowupModel_isNormalVariety sc.sub c₂'.1 ((bs.spec_iff.1 h₁').2.1.trans l₁)
    obtain ⟨j₃', hj₃', o₃⟩ := sc.exists_liesOnChart_liesOver_of_isCenter V hAC P₂.2.1 c₂' h₂'
    obtain ⟨j₃, P₃'⟩ := exists_areCorrespondingPoints_left hAC jd.tilt' hj₃'
    obtain ⟨z₃, hz₃, hv₃⟩ := exists_isPrime_mem_iff_normAt_lt_one V P₃'.1
    obtain ⟨R₃, h₃, R₃', h₃', P₃, c₃, c₃', v₃, v₃'⟩ := exists_isCenter_of_areCorrespondingPoints jd rd P₃' hv₃
    obtain rfl : R₃' = R₂' := (doubleChartSide_hasCenters V ss).uniq _ _ _ P₃.2.1 c₃' (by
      obtain ⟨hW, w, hw, hc⟩ := c₂'
      exact ⟨hW, w, (doubleChartSide_hasCenters V ss).congr _ _ w P₂.2.1 (liesOver_comp_logLift sc.L o₃) hw, hc⟩)
    obtain rfl : R₃ = localizationAt rd.R₁ q := le_antisymm ((P.tubes _ _ _ _ _ _ _ _ P₂ P₃ c₂ c₂' c₃ c₃').2 le_rfl)
      ((P.tubes _ _ _ _ _ _ _ _ P₃ P₂ c₃ c₃' c₂ c₂').2 le_rfl)
    have hx₃ : (sc.twistedChart Co).monomial ∈ z₃ := (hv₃ _).2 P₃'.1.normAt_monomial_lt_one_wittVector
    have hp₃ : (p : sc.S') ∈ z₃ := (hv₃ _).2 (by
      rw [normAt, map_natCast]; exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ P₃'.1.isDistinguished_definingEquation_wittVector).2.2.2.2.2.2.2.2.2.2)
    have hF₃ := definingEquation_mem_of_mem _ z₃ hp₃ hx₃
    have cc₃ : sc.C'.completionIdeal ≤ z₃ := Ideal.span_le.2 (Set.pair_subset hp₃ hx₃)
    refine ⟨quotientPrime _ z₃, quotientPrime_isPrime _ z₃ hF₃, Ideal.map_le_iff_le_comap.2 (le_of_forall_chartOfAffine_mem sc cc₃ (cc' z' hπ) fun a s e h =>
      (v₁' a s e).2 fun hu => (v₃' a s e).1 h ⟨l₁ hu.1, hu.2.1, l₁ hu.2.2⟩), Ideal.ext fun a => ?_⟩
    obtain ⟨s, e⟩ := lft a
    rw [Ideal.mem_comap, ← e, mk_mem_quotientPrime_iff hF₃, v₃ a s e, hU]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
