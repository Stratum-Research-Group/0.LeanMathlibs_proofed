import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.LocalizedBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftAtBoundaryPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ZariskiChartRank
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S}
  {κ k K : Type u} [Field κ] [CommRing k] [Field K] [Algebra k K]

namespace MonomialUniformizer

theorem exists_isPrime_completionIdeal_le_mem_iff_not_isUnitIn {A R : Subalgebra k K} {x : A} (fc : ChartOfAffine C A (Ideal.span {x}))
    (hx : fc.ι x = Ideal.Quotient.mk _ C.monomial) (hR : R ∈ spec A) (hu : ¬ IsUnitIn R (x : K)) :
    ∃ z : Ideal S, z.IsPrime ∧ C.completionIdeal ≤ z ∧ ∀ (a : A) (s : S), Ideal.Quotient.mk _ s = fc.ι a → (s ∈ z ↔ ¬ IsUnitIn R (a : K)) := by
  obtain ⟨q, hq, rfl⟩ := hR
  have hxq : x ∈ q := by
    by_contra h
    exact hu (isUnitIn_localizationAt_of_not_mem h)
  have := DefiningEquationQuotient.isPrime_map_toQuotient fc hx q hxq
  refine ⟨(q.map fc.ι).comap (Ideal.Quotient.mk _), inferInstance, ?_, fun a s hs => ?_⟩
  · rw [completionIdeal_eq, Ideal.span_le]
    rintro _ (rfl | rfl)
    · show Ideal.Quotient.mk _ (p : S) ∈ q.map fc.ι
      rw [DefiningEquationQuotient.quotientMk_natCast_eq_toQuotient_mul_cofactor fc hx]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hxq)
    · show Ideal.Quotient.mk _ C.monomial ∈ q.map fc.ι
      rw [← hx]
      exact Ideal.mem_map_of_mem _ hxq
  · rw [Ideal.mem_comap, hs, ← Ideal.mem_comap, DefiningEquationQuotient.comap_map_toQuotient fc hx q hxq, isUnitIn_localizationAt_iff hq, not_not]

theorem dimAddPDegreeEq_of_not_isUnitIn {A R : Subalgebra k K} [IsNoetherianRing A] {x : A} (fc : ChartOfAffine C A (Ideal.span {x}))
    (hx : fc.ι x = Ideal.Quotient.mk _ C.monomial) (hR : R ∈ spec A) (hu : ¬ IsUnitIn R (x : K)) : DimAddPDegreeEq p R n := by
  obtain ⟨q, hq, rfl⟩ := hR
  have hxq : x ∈ q := by
    by_contra h
    exact hu (isUnitIn_localizationAt_of_not_mem h)
  obtain ⟨hch, d, b, hb, hdim⟩ := DefiningEquationQuotient.exists_isPBasis_residueField_krullDim_add_eq (p := p) fc hx q hxq (FlatnessAndRegularity.kunzRegularity p)
  letI : Algebra A (localizationAt A q) := (Subalgebra.inclusion (DefiningEquationQuotient.le_localizationAt A q)).toRingHom.toAlgebra
  haveI := DefiningEquationQuotient.isLocalization_atPrime_localizationAt (Λ := k) (K := K) hq
  haveI : IsLocalRing (localizationAt A q) := IsLocalization.AtPrime.isLocalRing _ q
  let eR : Localization.AtPrime q ≃+* localizationAt A q :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (localizationAt A q)).toRingEquiv
  let eK : q.ResidueField ≃+* ResidueField (localizationAt A q) := ResidueField.mapEquiv eR
  haveI : CharP (ResidueField (localizationAt A q)) p := DefiningEquationQuotient.charP_of_ringEquiv eK
  refine ⟨inferInstance, inferInstance, d, fun i => eK (b i), DefiningEquationQuotient.isPBasis_map_ringEquiv eK hb, ?_⟩
  rw [← ringKrullDim_eq_of_ringEquiv eR]
  exact hdim

theorem exists_toQuotient_eq_sub_mem_completionIdeal {A : Type u} [CommRing A] {I : Ideal A} (fc : ChartOfAffine C A I) (s : S) :
    ∃ (a : A) (h : S), Ideal.Quotient.mk _ h = fc.ι a ∧ s - h ∈ C.completionIdeal := by
  obtain ⟨a, y, e⟩ := (fc.modπ 1).1 s
  obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective (fc.ι a)
  refine ⟨a, h, hh, ?_⟩
  rw [← hh, ← map_sub, Ideal.Quotient.eq, pow_one] at e
  have h1 : s - h - C.monomial * y ∈ C.completionIdeal := (Ideal.span_singleton_le_iff_mem _).2 (definingEquation_mem_completionIdeal C) e
  have h2 : C.monomial * y ∈ C.completionIdeal :=
    Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  simpa using add_mem h1 h2

theorem toQuotient_prod_pow_exponent_eq_monomial {A : Type u} [CommRing A] {I : Ideal A} (fc : ChartOfAffine C A I) (x : Fin n → A)
    (hx : ∀ i ∈ C.xs, fc.ι (x i) = Ideal.Quotient.mk _ (C.coord i)) :
    fc.ι (∏ i, x i ^ C.α i) = Ideal.Quotient.mk _ C.monomial := by
  rw [StrictLogChart.monomial, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ C.xs
  · rw [map_pow, map_pow, hx i hi]
  · rw [C.α_zero i hi, pow_zero, pow_zero, map_one, map_one]

end MonomialUniformizer

theorem doubleChartSide_hasUnitAwayRefinement (sd : DoubleChartSide p C κ k K) : HasUnitAwayRefinement sd := by
  intro Rs sc s hs
  have hCN := adicCompletionNoetherian.{u}
  obtain ⟨f, h, hh, hsh⟩ := MonomialUniformizer.exists_toQuotient_eq_sub_mem_completionIdeal sc.familyProperties s
  have hhz : h ∉ sc.z := fun hz => hs (by simpa using add_mem (sc.ccz hsh) hz)
  have hfU : IsUnitIn Rs (f : K) := by
    by_contra hn
    exact hhz ((sc.hz f h hh).2 hn)
  have hA1 := isNormalAffineChart_adjoinInv_and_spec_eq sc.chart f.2 hfU.2.1
  letI : Algebra sc.A' (adjoinInv sc.A' (f : K)) := adjoinInvAlgebra sc.A' (f : K)
  haveI : IsLocalization.Away f (adjoinInv sc.A' (f : K)) := isLocalization_away_adjoinInv f.2 hfU.2.1
  obtain ⟨E1, hE1⟩ := exists_refine_chartOfAffine_away hp.out hCN sc.C' sc.familyProperties f h hh.symm (adjoinInv sc.A' (f : K))
  let C1 := FrobeniusIdealRefinement.refine hp.out hCN sc.C' h
  let θ1 := refinementMap sc.C' h
  let y : Fin n → adjoinInv sc.A' (f : K) := fun i => algebraMap sc.A' _ (sc.x' i)
  have hspan : (Ideal.span {∏ i, sc.x' i ^ sc.C'.α i}).map (algebraMap sc.A' (adjoinInv sc.A' (f : K))) =
      Ideal.span {∏ i, y i ^ C1.α i} := by
    rw [Ideal.map_span, Set.image_singleton, map_prod]
    simp only [map_pow]
    rfl
  let fc1 := ChartIdealCongruence.congrIdeal E1 hspan
  have hfc : ∀ (a : sc.A') (s' : sc.S'), Ideal.Quotient.mk _ s' = sc.familyProperties.ι a →
      Ideal.Quotient.mk _ (θ1 s') = fc1.ι (algebraMap sc.A' _ a) := fun a s' e => by
    show _ = E1.ι _
    rw [hE1, ← e, refinementQuotientMap_mk]
  have hx1 : ∀ i, fc1.ι (y i) = Ideal.Quotient.mk _ (C1.coord i) :=
    fun i => (hfc _ _ (sc.hx i).symm).symm
  have hmem : Rs ∈ spec (adjoinInv sc.A' (f : K)) := by
    rw [hA1.2]
    exact ⟨sc.mem, hfU⟩
  have hxa := MonomialUniformizer.toQuotient_prod_pow_exponent_eq_monomial sc.familyProperties sc.x' fun i _ => sc.hx i
  have hnu : ¬ IsUnitIn Rs ((∏ i, y i ^ C1.α i : adjoinInv sc.A' (f : K)) : K) := by
    have := (sc.hz _ _ hxa.symm).1 (sc.ccz (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    convert this using 2
    push_cast
    rfl
  obtain ⟨z, hzp, hcz, hz⟩ := MonomialUniformizer.exists_isPrime_completionIdeal_le_mem_iff_not_isUnitIn fc1 (MonomialUniformizer.toQuotient_prod_pow_exponent_eq_monomial fc1 y fun i _ => hx1 i) hmem hnu
  have hcc : ∀ w ∈ sc.C'.completionIdeal, θ1 w ∈ C1.completionIdeal := fun w hw => by
    have : sc.C'.completionIdeal.map θ1 ≤ C1.completionIdeal := by
      rw [completionIdeal_eq, completionIdeal_eq, Ideal.map_span, Set.image_pair, map_natCast, refine_monomial]
    exact this (Ideal.mem_map_of_mem _ hw)
  let L1 : LogLift p C C1 :=
    { Φ := θ1.comp sc.L.Φ
      a := sc.L.a
      a_zero := sc.L.a_zero
      u := fun i => θ1 (sc.L.u i)
      u_unit := fun i => (sc.L.u_unit i).map _
      hx := fun i hi => by
        rw [RingHom.comp_apply, sc.L.hx i hi, map_mul, map_prod]
        simp only [map_pow]
        rfl
      v := θ1 sc.L.v
      v_unit := sc.L.v_unit.map _
      map_equation_eq_unit_mul := by rw [RingHom.comp_apply, sc.L.map_equation_eq_unit_mul, map_mul, refine_definingEquation]
      wπ := θ1 sc.L.wπ
      wπ_unit := sc.L.wπ_unit.map _
      hπ := by
        rw [RingHom.comp_apply, sc.L.hπ, map_mul, map_prod]
        simp only [map_pow]
        rfl }
  let sc1 : LogLiftChart sd Rs :=
    { S' := _, C' := C1, L := L1, A' := adjoinInv sc.A' (f : K), chart := hA1.1
      sub := fun R' hR' => sc.sub (by rw [hA1.2] at hR'; exact hR'.1)
      mem := hmem
      le := sc.le.trans (le_adjoinInv _ _)
      x' := y, familyProperties := fc1, hx := hx1
      pi := by rw [← hspan, ← sc.pi, Ideal.map_span, Set.image_singleton]; rfl
      compat := fun a s' e => hfc _ _ (sc.compat a s' e)
      g0 := fun h1 h2 => show θ1 sc.C'.g = 0 by rw [sc.g0 h1 h2, map_zero]
      small := sc.small
      f₀ := sc.f₀, hf₀ := sc.hf₀
      gen := fun g hg => let ⟨c, hc, e⟩ := sc.gen g hg; ⟨c, le_adjoinInv _ _ hc, e⟩
      δ := sc.δ, hδ := sc.hδ
      mono := by
        obtain ⟨w, hw, e⟩ := sc.mono
        refine ⟨algebraMap sc.A' _ w, hw.map _, e.trans ?_⟩
        push_cast
        rfl
      z := z, prime := hzp, ccz := hcz, hz := hz }
  refine ⟨sc1, θ1, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun _ => rfl, le_adjoinInv _ _, hfc⟩, rfl, f,
    ⟨le_adjoinInv _ _ f.2, IsLocalization.Away.algebraMap_isUnit (S := adjoinInv sc.A' (f : K)) f⟩, fun a ha => ?_⟩
  · refine isUnit_of_isUnit_mk_of_le_jacobson (completionIdeal_le_jacobson_bot C1) ?_
    have : Ideal.Quotient.mk C1.completionIdeal (θ1 s) = Ideal.Quotient.mk _ (θ1 h) := by
      rw [Ideal.Quotient.eq, ← map_sub]
      exact hcc _ hsh
    rw [this]
    exact (isUnit_refinementMap_self sc.C' h).map _
  · ext s'
    obtain ⟨a, t, ht, hst⟩ := MonomialUniformizer.exists_toQuotient_eq_sub_mem_completionIdeal sc.familyProperties s'
    have e1 : s' ∈ sc.z ↔ t ∈ sc.z := by
      have := sc.ccz hst
      exact ⟨fun h' => by simpa using sub_mem h' this, fun h' => by simpa using add_mem this h'⟩
    have e2 : θ1 s' ∈ z ↔ θ1 t ∈ z := by
      have := hcz (hcc _ hst)
      rw [map_sub] at this
      exact ⟨fun h' => by simpa using sub_mem h' this, fun h' => by simpa using add_mem this h'⟩
    show θ1 s' ∈ z ↔ _
    rw [e1, e2, sc.hz a t ht, hz _ _ (hfc a t ht)]
    rfl
  · obtain ⟨m, hm⟩ := (mem_adjoinInv_iff f.2 hfU.2.1).1 ha
    exact ⟨m, mul_comm _ a ▸ hm⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
