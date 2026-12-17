import Foliation.AllRanks.Global.Assembly.SeparatednessStatements
import Foliation.AllRanks.Global.Assembly.LiftMemberAlongEtale
import Foliation.AllRanks.Global.Assembly.DominationAndCompleteness
import Foliation.Curves.GaloisCharts.SeparatedAcrossCharts
import Foliation.Curves.GaloisCharts.ResolutionIsoOverSmoothLocusProof
import Foliation.Compat.Algebra.ChartSpectrumBasics

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

section Kum
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isKummerRadicalExtension_sup {K L L' : IntermediateField k E} (h : IsKummerRadicalExtension K L) (h' : IsKummerRadicalExtension K L') :
    IsKummerRadicalExtension K (L ⊔ L') := by
  obtain ⟨t, hh, e, he, hh0, rfl⟩ := h
  obtain ⟨t', hh', e', he', hh0', rfl⟩ := h'
  refine ⟨t + t', Fin.append hh hh', Fin.append e e', ?_, ?_, ?_⟩
  · intro a
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [Fin.append_left]; exact he i
    · rw [Fin.append_right]; exact he' i
  · intro a
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [Fin.append_left]; exact hh0 i
    · rw [Fin.append_right]; exact hh0' i
  · rw [IntermediateField.restrictScalars_sup, ← IntermediateField.adjoin_union]
    congr 2
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨Fin.castAdd t' i, by rw [Fin.append_left, Fin.append_left]; exact hi⟩
      · exact ⟨Fin.natAdd t i, by rw [Fin.append_right, Fin.append_right]; exact hi⟩
    · rintro ⟨a, ha⟩
      revert ha
      refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) a
      · rw [Fin.append_left, Fin.append_left] at hi; exact Or.inl ⟨i, hi⟩
      · rw [Fin.append_right, Fin.append_right] at hi; exact Or.inr ⟨i, hi⟩

end Kum

section Res
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem valuationSubring_isUnit_iff (V : ValuationSubring K) (x : V) : IsUnit x ↔ (x : K) ≠ 0 ∧ (x : K)⁻¹ ∈ V := by
  constructor
  · intro hu
    obtain ⟨v, hxv⟩ := isUnit_iff_exists_inv.1 hu
    have h1 : (x : K) * (v : K) = 1 := congrArg Subtype.val hxv
    have hx0 : (x : K) ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨hx0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact v.2
  · rintro ⟨hx0, hxi⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hxi⟩, Subtype.ext ?_⟩
    show (x : K) * (x : K)⁻¹ = 1
    exact mul_inv_cancel₀ hx0

theorem exists_centre_valuationSubring (S : Subalgebra k K) (W : ValuationSubring K) (hSW : ∀ s : S, (s : K) ∈ W) :
    ∃ Q : Ideal S, Q.IsPrime ∧ ∀ s : S, s ∈ Q ↔ IsNonunitIn (W : Set K) (s : K) := by
  let φ : S →+* W := (S.val.toRingHom).codRestrict W hSW
  refine ⟨(IsLocalRing.maximalIdeal W).comap φ, Ideal.comap_isPrime φ _, fun s => ?_⟩
  show φ s ∈ IsLocalRing.maximalIdeal W ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, valuationSubring_isUnit_iff]
  show ¬ ((s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ W) ↔ _
  simp only [IsNonunitIn, ne_eq, SetLike.mem_coe, not_and]
  tauto

theorem exists_prime_dominated_by_valuationSubring (A : Subalgebra k K) (V : ValuationSubring K) (hVk : IsValuationRingOver k V)
    (hAV : ∀ a : A, (a : K) ∈ V) :
    ∃ p : Ideal A, p.IsPrime ∧ RingDominates ((Desingularization.LogRegularModels.localizationAt A p : Subalgebra k K) : Set K) (V : Set K) := by
  obtain ⟨p, hp, hc⟩ := exists_centre_valuationSubring A V hAV
  haveI := hp
  refine ⟨p, hp, ?_⟩
  rw [← localizationSet_eq_localizationAt hp]
  exact Curves.GaloisCharts.ringDominates_localizationSet_of_nonunits_eq A p (subalgebraOfValuationSubring V hVk) hAV hc

theorem mem_of_forall_localizationAt (B : Subalgebra k K) (x : K) (hx : ∀ p : Ideal B, p.IsPrime → x ∈ Desingularization.LogRegularModels.localizationAt B p) :
    x ∈ B := by
  classical
  let J : Ideal B :=
    { carrier := {b | (b : K) * x ∈ B}
      add_mem' := fun {a b} ha hb => by
        show ((a : K) + (b : K)) * x ∈ B
        rw [add_mul]; exact B.add_mem ha hb
      zero_mem' := by
        show (0 : K) * x ∈ B
        rw [zero_mul]; exact B.zero_mem
      smul_mem' := fun c {b} hb => by
        show ((c : K) * (b : K)) * x ∈ B
        rw [mul_assoc]; exact B.mul_mem c.2 hb }
  by_contra hxB
  have hJ : J ≠ ⊤ := by
    intro h
    have h1 : (1 : B) ∈ J := h ▸ Submodule.mem_top
    apply hxB
    have h2 : ((1 : B) : K) * x ∈ B := h1
    simpa using h2
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
  have h1 := hx m hm.isPrime
  rw [← SetLike.mem_coe, ← localizationSet_eq_localizationAt hm.isPrime] at h1
  obtain ⟨a, b, hb, hab⟩ := h1
  have hb0 : (b : K) ≠ 0 := fun h => hb (by
    have : b = 0 := Subtype.ext h
    rw [this]; exact m.zero_mem)
  apply hb
  apply hJm
  show (b : K) * x ∈ B
  rw [hab, mul_div_cancel₀ _ hb0]
  exact a.2

theorem div_mem_of_spanIn {R : Subalgebra k K} {f f' : K} (hf : f ≠ 0)
    (h : spanIn R {f} = spanIn R {f'}) : f' / f ∈ R := by
  have h1 : f' ∈ spanIn R {f} := by rw [h]; exact Submodule.subset_span rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  rw [← hr]
  show (r : K) * f / f ∈ R
  rw [mul_div_assoc, div_self hf, mul_one]
  exact r.2

end Res

section Away
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem awaySubalgebra_fg_etale (Dd : Subalgebra k L) (hfg : Dd.FG) (h : L) (hh : h ∈ Dd) (h0 : h ≠ 0) :
    (Curves.GaloisCharts.awaySubalgebra k Dd h).FG ∧
      ∃ hle : Dd ≤ Curves.GaloisCharts.awaySubalgebra k Dd h, (Subalgebra.inclusion hle).toRingHom.Etale := by
  let f : Dd := ⟨h, hh⟩
  letI := Curves.GaloisCharts.algebraAwaySubalgebra k Dd h
  haveI hloc : IsLocalization.Away f (Curves.GaloisCharts.awaySubalgebra k Dd h) := Curves.GaloisCharts.isLocalization_awaySubalgebra_base k Dd f h0
  haveI : IsScalarTower k Dd (Curves.GaloisCharts.awaySubalgebra k Dd h) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType k Dd := (Subalgebra.fg_iff_finiteType Dd).1 hfg
  haveI : Algebra.FinitePresentation Dd (Curves.GaloisCharts.awaySubalgebra k Dd h) := IsLocalization.Away.finitePresentation f
  haveI : Algebra.FiniteType k (Curves.GaloisCharts.awaySubalgebra k Dd h) :=
    Algebra.FiniteType.trans (S := Dd) inferInstance inferInstance
  exact ⟨(Subalgebra.fg_iff_finiteType _).2 inferInstance, Curves.GaloisCharts.base_le_awaySubalgebra k Dd h,
    Algebra.Etale.of_isLocalizationAway f⟩

end Away

noncomputable def principalizedResolutionLocalRingsOfIdeal (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u}) (k : Type u)
    [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG)
    (I : Ideal Γ(Spec (.of D), ⊤)) : Set (Subalgebra k E) :=
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  let s := R k (Spec (.of D)) (Curves.GaloisCharts.specStructureMap k D)
  {O | ∃ (_ : Smooth (s.topMap ≫ Curves.GaloisCharts.specStructureMap k D)) (_ : LocallyOfFiniteType (s.topMap ≫ Curves.GaloisCharts.specStructureMap k D))
      (_ : QuasiCompact (s.topMap ≫ Curves.GaloisCharts.specStructureMap k D))
      (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.ofIdealTop I).comap s.topMap)),
      let t := P k s.top (s.topMap ≫ Curves.GaloisCharts.specStructureMap k D) _ hI
      ∃ (_ : AlgebraicGeometry.IsIntegral t.seq.top) (e : t.seq.top.functionField →+* E),
        haveI : Nonempty (⊤ : t.seq.top.Opens) := ⟨⟨genericPoint t.seq.top, trivial⟩⟩
        (∀ d : D, e (t.seq.top.germToFunctionField ⊤
          ((t.seq.topMap ≫ s.topMap).appTop ((Scheme.ΓSpecIso (.of D)).inv d))) = (d : E)) ∧
        ∃ y : t.seq.top, (O : Set E) = e '' Curves.GaloisCharts.stalkImage y}

theorem principalizedResolutionLocalRings_eq_ofIdeal (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u}) (k : Type u)
    [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D) :
    principalizedResolutionLocalRings R P k D hD f = principalizedResolutionLocalRingsOfIdeal R P k D hD (Ideal.span {(Scheme.ΓSpecIso (.of D)).inv f}) := rfl

theorem principalizedResolutionLocalRings_congr (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u}) (k : Type u)
    [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f g : D)
    (h1 : g ∣ f) (h2 : f ∣ g) : principalizedResolutionLocalRings R P k D hD f = principalizedResolutionLocalRings R P k D hD g := by
  have h' : Ideal.span {(Scheme.ΓSpecIso (.of D)).inv f} = Ideal.span {(Scheme.ΓSpecIso (.of D)).inv g} :=
    le_antisymm (Ideal.span_singleton_le_span_singleton.2 (map_dvd _ h1))
      (Ideal.span_singleton_le_span_singleton.2 (map_dvd _ h2))
  rw [principalizedResolutionLocalRings_eq_ofIdeal, principalizedResolutionLocalRings_eq_ofIdeal, h']

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem kummerQuotientModelSeparated_of_spread_sameChart (hII : KummerChartsSpread.{u}) (hIII : SeparatedWithinKummerChart.{u}) : KummerQuotientModelSeparated.{u} := by
  intro R hR P hP k E _ _ _ _ _ _ K hKE F sX s1 AX π A1 hTop hA1 hdom A f L hTC A' f' L' hTC' hKC hD hf hD' hf'
    O hO O' hO' V hVk hdV hdV'
  classical
  have hfK : f ≠ 0 := hTC.2.2.2.1
  have hfK' : f' ≠ 0 := hTC'.2.2.2.1
  have hf0 : (⟨_, hf⟩ : integralClosureInField K A L) ≠ 0 := fun h =>
    hfK (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  have hf0' : (⟨_, hf'⟩ : integralClosureInField K A' L') ≠ 0 := fun h =>
    hfK' (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  haveI := specResolutionSeq_isIntegral R hR.1 k (integralClosureInField K A L) hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP
  haveI := specResolutionSeq_isIntegral R hR.1 k (integralClosureInField K A' L') hD'
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k (integralClosureInField K A' L') hD' ⟨_, hf'⟩ hf0' hP
  have hKL : K ≤ L := hTC.2.2.2.2.2.1
  have hKL' : K ≤ L' := hTC'.2.2.2.2.2.1
  have hDO := base_le_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP O hO
  have hDO' := base_le_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A' L') hD' ⟨_, hf'⟩ hf0' hP O' hO'
  have hAO : ∀ x : A, (x : K) ∈ interSubfield K O := fun x => hDO (coe_mem_integralClosureInField K A L hKL x)
  have hAO' : ∀ x : A', (x : K) ∈ interSubfield K O' := fun x => hDO' (coe_mem_integralClosureInField K A' L' hKL' x)
  have hAV : ∀ x : A, (x : K) ∈ V := fun x => hdV.1 (hAO x)
  have hAV' : ∀ x : A', (x : K) ∈ V := fun x => hdV'.1 (hAO' x)

  obtain ⟨p, hp, hpV⟩ := exists_prime_dominated_by_valuationSubring A V hVk hAV
  obtain ⟨p', hp', hpV'⟩ := exists_prime_dominated_by_valuationSubring A' V hVk hAV'
  have hR0 : Desingularization.LogRegularModels.localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
  have hR0'' : Desingularization.LogRegularModels.localizationAt A' p' ∈ spec A' := ⟨p', hp', rfl⟩
  have heq : Desingularization.LogRegularModels.localizationAt A p = Desingularization.LogRegularModels.localizationAt A' p' := hA1.2.1 V hVk _ _ (hTC.2.1 hR0) (hTC'.2.1 hR0'') hpV hpV'
  have hR0' : Desingularization.LogRegularModels.localizationAt A p ∈ spec A' := heq ▸ hR0''

  obtain ⟨a, ha, a', ha', hua, hua', hB⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_away_eq_away_of_mem_spec k hTC.1 hTC'.1 hR0 hR0'
  obtain ⟨-, hBspec⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hTC.1 ha hua.2.1
  obtain ⟨-, hBspec'⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hTC'.1 ha' hua'.2.1
  have hsB : ∀ Rr ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away A a), Rr ∈ spec A ∧ Rr ∈ spec A' := by
    intro Rr hRr
    have h1 := hRr
    rw [hBspec] at h1
    have h2 : Rr ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away A' a') := hB ▸ hRr
    rw [hBspec'] at h2
    exact ⟨h1.1, h2.1⟩

  have hspB : ∀ Rr ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away A a), spanIn Rr {f} = spanIn Rr {f'} := by
    intro Rr hRr
    rw [← hTC.2.2.2.2.1 Rr (hsB Rr hRr).1, ← hTC'.2.2.2.2.1 Rr (hsB Rr hRr).2]
  have huB : f' / f ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A a := mem_of_forall_localizationAt _ _ (fun q hq =>
    div_mem_of_spanIn hfK (hspB _ ⟨q, hq, rfl⟩))
  have hu'B : f / f' ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A a := mem_of_forall_localizationAt _ _ (fun q hq =>
    div_mem_of_spanIn hfK' (hspB _ ⟨q, hq, rfl⟩).symm)

  obtain ⟨hD''fg, hD''ic, hD''st, h₁, h₂, het₁, het₂⟩ := hII k E K hKE A A' L L' hTC.1 hTC'.1 hKL hKL'
    hTC.2.2.2.2.2.2.1 hTC'.2.2.2.2.2.2.1 hD hD' hKC a a' ha ha' hua.2.1 hua'.2.1 hB

  have hunit : ∀ (Oo : Subalgebra k E), RingDominates (interSubfield K Oo : Set K) (V : Set K) →
      ∀ x : K, x ∈ interSubfield K Oo → x ≠ 0 → x⁻¹ ∈ Desingularization.LogRegularModels.localizationAt A p → x⁻¹ ∈ interSubfield K Oo := by
    intro Oo hdO x hxO hx0 hxi
    have hxV : x⁻¹ ∈ V := hpV.1 hxi
    have hnn : ¬ IsNonunitIn (V : Set K) x := by
      simp only [IsNonunitIn, not_or, not_not]; exact ⟨hx0, hxV⟩
    have h2 : ¬ IsNonunitIn (interSubfield K Oo : Set K) x := fun h => hnn ((hdO.2 x hxO).1 h)
    simp only [IsNonunitIn, not_or, not_not] at h2
    exact h2.2
  have haO : a⁻¹ ∈ interSubfield K O := hunit O hdV a (hAO ⟨a, ha⟩) hua.2.1 hua.2.2
  have haO' : a'⁻¹ ∈ interSubfield K O' := hunit O' hdV' a' (hAO' ⟨a', ha'⟩) hua'.2.1 hua'.2.2
  have hBO : ∀ (Aa : Subalgebra k K) (x : K) (Oo : Subalgebra k E), (∀ y : Aa, (y : K) ∈ interSubfield K Oo) →
      x⁻¹ ∈ interSubfield K Oo → Desingularization.SemistableReduction.BirationalAlgebra.away Aa x ≤ interSubfield K Oo := by
    intro Aa x Oo hA hx
    apply Algebra.adjoin_le
    rintro y (hy | hy)
    · exact hA ⟨y, hy⟩
    · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hx
  have hBO₁ : Desingularization.SemistableReduction.BirationalAlgebra.away A a ≤ interSubfield K O := hBO A a O hAO haO
  have hBO₂ : Desingularization.SemistableReduction.BirationalAlgebra.away A a ≤ interSubfield K O' := by rw [hB]; exact hBO A' a' O' hAO' haO'

  have hKL'' : K ≤ L ⊔ L' := hKL.trans le_sup_left
  have haD : ((a : K) : E) ∈ integralClosureInField K A L := coe_mem_integralClosureInField K A L hKL ⟨a, ha⟩
  have haD' : ((a' : K) : E) ∈ integralClosureInField K A' L' := coe_mem_integralClosureInField K A' L' hKL' ⟨a', ha'⟩
  have haE : ((a : K) : E) ≠ 0 := fun h => hua.2.1 (Subtype.ext h)
  have haE' : ((a' : K) : E) ≠ 0 := fun h => hua'.2.1 (Subtype.ext h)
  obtain ⟨-, hle₁, het₀⟩ := awaySubalgebra_fg_etale (integralClosureInField K A L) hD ((a : K) : E) haD haE
  obtain ⟨-, hle₁', het₀'⟩ := awaySubalgebra_fg_etale (integralClosureInField K A' L') hD' ((a' : K) : E) haD' haE'
  have hleD : integralClosureInField K A L ≤ integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L') := hle₁.trans h₁
  have hleD' : integralClosureInField K A' L' ≤ integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L') := hle₁'.trans h₂
  have hetD : (Subalgebra.inclusion hleD).toRingHom.Etale := by
    have e : (Subalgebra.inclusion hleD).toRingHom =
        (Subalgebra.inclusion h₁).toRingHom.comp (Subalgebra.inclusion hle₁).toRingHom := RingHom.ext fun _ => rfl
    rw [e]; exact RingHom.Etale.stableUnderComposition _ _ het₀ het₁
  have hetD' : (Subalgebra.inclusion hleD').toRingHom.Etale := by
    have e : (Subalgebra.inclusion hleD').toRingHom =
        (Subalgebra.inclusion h₂).toRingHom.comp (Subalgebra.inclusion hle₁').toRingHom := RingHom.ext fun _ => rfl
    rw [e]; exact RingHom.Etale.stableUnderComposition _ _ het₀' het₂

  have hcen : ∀ (Oo : Subalgebra k E), IsLocalRing Oo → Desingularization.SemistableReduction.BirationalAlgebra.away A a ≤ interSubfield K Oo →
      ∃ Q : Ideal (integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')), Q.IsPrime ∧
        ∀ s : integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L'), (s : E) ∈ Oo → (s ∈ Q ↔ IsNonunitIn (Oo : Set E) (s : E)) := by
    intro Oo hloc hBOo
    obtain ⟨W, -, hOW⟩ := Curves.GaloisCharts.exists_valuationSubring_dominates Oo hloc
    have hDW : ∀ s : integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L'), (s : E) ∈ W := by
      intro s
      refine Curves.GaloisCharts.mem_valuationSubring_of_isIntegral (R := mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A a)) W (fun r => ?_) _ s.2.1
      obtain ⟨c, hc, hce⟩ := Subalgebra.mem_map.1 r.2
      have : algebraMap (mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A a)) E r = ((c : K) : E) := by
        show ((r : E)) = ((c : E))
        exact hce.symm
      rw [this]
      exact hOW.1 (hBOo hc)
    obtain ⟨Q, hQ, hQc⟩ := exists_centre_valuationSubring _ W hDW
    exact ⟨Q, hQ, fun s hs => (hQc s).trans (hOW.2 _ hs).symm⟩
  have hfD : Subalgebra.inclusion hleD ⟨_, hf⟩ ≠ 0 := fun h =>
    hfK (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  have hfD' : Subalgebra.inclusion hleD' ⟨_, hf'⟩ ≠ 0 := fun h =>
    hfK' (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  haveI := specResolutionSeq_isIntegral R hR.1 k (integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')) hD''fg
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k _ hD''fg _ hfD hP
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k _ hD''fg _ hfD' hP
  haveI : IsLocalRing O := (isRegularLocalRing_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A L) hD ⟨_, hf⟩ hf0 hP O hO).toIsLocalRing
  haveI : IsLocalRing O' := (isRegularLocalRing_of_mem_principalizedResolutionLocalRings R hR.1 P k (integralClosureInField K A' L') hD' ⟨_, hf'⟩ hf0' hP O' hO').toIsLocalRing
  obtain ⟨Q₁, hQ₁, hQ₁c⟩ := hcen O inferInstance hBO₁
  obtain ⟨Q₂, hQ₂, hQ₂c⟩ := hcen O' inferInstance hBO₂
  obtain ⟨O₁, hO₁, hOO₁, htr₁⟩ := exists_lift_principalizedResolutionLocalRings_of_etale R hR P hP k (integralClosureInField K A L) _ hD hD''fg hleD ⟨_, hf⟩ hf0 hfD
    hetD O hO Q₁ hQ₁ (fun d => hQ₁c _ (hDO d.2))
  obtain ⟨O₂, hO₂, hOO₂, htr₂⟩ := exists_lift_principalizedResolutionLocalRings_of_etale R hR P hP k (integralClosureInField K A' L') _ hD' hD''fg hleD' ⟨_, hf'⟩ hf0'
    hfD' hetD' O' hO' Q₂ hQ₂ (fun d => hQ₂c _ (hDO' d.2))

  have htr : ∀ (Aa : Subalgebra k K) (Dd : Subalgebra k E) (Oa Ob : Subalgebra k E), IsAffineChart Aa →
      (∀ x : Aa, ((x : K) : E) ∈ Dd) → Oa ≤ Ob →
      (∀ x ∈ Dd, ∀ y ∈ Dd, y ≠ 0 → x / y ∈ Ob → x / y ∈ Oa) → interSubfield K Oa = interSubfield K Ob := by
    intro Aa Dd Oa Ob hAa hAD hab hba
    ext z
    constructor
    · intro hz; exact hab hz
    · intro hz
      obtain ⟨x, hx, y, hy, hy0, rfl⟩ := hAa.2.1 z
      have hy0' : ((y : K) : E) ≠ 0 := fun h => hy0 (Subtype.ext h)
      have hz' : (((x / y : K)) : E) ∈ Ob := hz
      rw [IntermediateField.coe_div] at hz'
      show (((x / y : K)) : E) ∈ Oa
      rw [IntermediateField.coe_div]
      exact hba _ (hAD ⟨x, hx⟩) _ (hAD ⟨y, hy⟩) hy0' hz'
  have hr₁ : interSubfield K O = interSubfield K O₁ := htr A (integralClosureInField K A L) O O₁ hTC.1 (coe_mem_integralClosureInField K A L hKL) hOO₁ htr₁
  have hr₂ : interSubfield K O' = interSubfield K O₂ := htr A' (integralClosureInField K A' L') O' O₂ hTC'.1 (coe_mem_integralClosureInField K A' L' hKL') hOO₂ htr₂

  have hBD : ∀ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A a, ((x : K) : E) ∈ integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L') :=
    fun x hx => coe_mem_integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L') hKL'' ⟨x, hx⟩
  have hfE : ((f : K) : E) ≠ 0 := fun h => hfK (Subtype.ext h)
  have hfE' : ((f' : K) : E) ≠ 0 := fun h => hfK' (Subtype.ext h)
  have hM : principalizedResolutionLocalRings R P k (integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')) hD''fg (Subalgebra.inclusion hleD' ⟨_, hf'⟩) =
      principalizedResolutionLocalRings R P k (integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')) hD''fg (Subalgebra.inclusion hleD ⟨_, hf⟩) := by
    apply principalizedResolutionLocalRings_congr
    · refine ⟨⟨_, hBD _ huB⟩, Subtype.ext ?_⟩
      show ((f' : K) : E) = ((f : K) : E) * (((f' / f : K)) : E)
      rw [IntermediateField.coe_div]; field_simp
    · refine ⟨⟨_, hBD _ hu'B⟩, Subtype.ext ?_⟩
      show ((f : K) : E) = ((f' : K) : E) * (((f / f' : K)) : E)
      rw [IntermediateField.coe_div]; field_simp
  rw [hM] at hO₂

  have hres := hIII R hR P hP k E K hKE (L ⊔ L') hKL''
    (isKummerRadicalExtension_sup hTC.2.2.2.2.2.2.1 hTC'.2.2.2.2.2.2.1)
    (integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')) hD''fg hD''ic hD''st inf_le_right
    (Subalgebra.inclusion hleD ⟨_, hf⟩) hfD
    (fun σ => ⟨1, Subalgebra.one_mem _, by rw [one_mul]; exact σ.commutes f⟩)
    O₁ hO₁ O₂ hO₂ V hVk (hr₁ ▸ hdV) (hr₂ ▸ hdV')
  rw [hr₁, hr₂]
  exact hres

end Foliation.AllRanks.Global.Assembly
