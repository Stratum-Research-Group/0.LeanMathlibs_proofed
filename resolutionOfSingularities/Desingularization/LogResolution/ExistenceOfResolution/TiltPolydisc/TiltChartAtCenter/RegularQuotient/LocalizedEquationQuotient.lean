import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.RegularQuotientCondition
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.CotangentIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.RegularParametersLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAtCenter.RegularQuotient.LocalizedEquationQuotient
section
section
open IsLocalRing
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAtCenter.RegularQuotient.mem_maximalIdeal_of_linear_combination_mem_sq {B : Type u} [CommRing B] [IsLocalRing B] {k : ℕ} (p0 : B) (y : Fin k → B)
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (Fin.cases p0 y : Fin (k + 1) → B)) (j0 : Fin k) (r a : B) (c : Fin k → B)
    (h : ∑ j, c j * y j + a * (p0 - y j0 * r) ∈ maximalIdeal B ^ 2) :
    a ∈ maximalIdeal B ∧ ∀ j, c j ∈ maximalIdeal B := by
  classical
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isPartOfRegularSystemOfParameters_iff] at hP
  obtain ⟨-, hc⟩ := hP
  let d : Fin (k + 1) → B := Fin.cases a (fun j => c j - if j = j0 then a * r else 0)
  have hsum : ∑ l, d l * (Fin.cases p0 y : Fin (k + 1) → B) l =
      ∑ j, c j * y j + a * (p0 - y j0 * r) := by
    rw [Fin.sum_univ_succ]
    simp only [d, Fin.cases_zero, Fin.cases_succ, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hd := hc d (hsum ▸ h)
  have ha : a ∈ maximalIdeal B := by simpa [d] using hd 0
  refine ⟨ha, fun j => ?_⟩
  have h1 := hd j.succ
  simp only [d, Fin.cases_succ] at h1
  have h2 : (if j = j0 then a * r else 0) ∈ maximalIdeal B := by
    split_ifs
    · exact Ideal.mul_mem_right _ _ ha
    · exact zero_mem _
  simpa using Ideal.add_mem _ h1 h2

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAtCenter.RegularQuotient.algebraMap_mem_maximalIdeal_of_mem {S' : Type u} [CommRing S'] (z : Ideal S') [z.IsPrime] {x : S'} (hx : x ∈ z) :
    algebraMap S' (Localization.AtPrime z) x ∈ maximalIdeal (Localization.AtPrime z) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.mem_map_of_mem _ hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAtCenter.RegularQuotient.isPartOfRegularSystemOfParameters_quotient {B : Type u} [CommRing B] [IsLocalRing B] {k : ℕ} (p0 : B) (y : Fin k → B)
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (Fin.cases p0 y : Fin (k + 1) → B)) (j0 : Fin k) (r : B)
    [IsLocalRing (B ⧸ Ideal.span {p0 - y j0 * r})] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun j => Ideal.Quotient.mk (Ideal.span {p0 - y j0 * r}) (y j)) := by
  classical
  set f := p0 - y j0 * r
  set L := Ideal.span {f}
  have hy : ∀ j, y j ∈ maximalIdeal B := fun j => by
    have := hP.1 j.succ
    simpa using this
  have hmaxQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.maximalIdeal_quotient_eq_map L
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isPartOfRegularSystemOfParameters_iff]
  refine ⟨fun j => by rw [hmaxQ]; exact Ideal.mem_map_of_mem _ (hy j), fun c hc j => ?_⟩
  choose c' hc' using fun j => Ideal.Quotient.mk_surjective (I := L) (c j)
  have hsum : ∑ j, c j * Ideal.Quotient.mk L (y j) = Ideal.Quotient.mk L (∑ j, c' j * y j) := by
    simp [map_sum, hc']
  rw [hsum, hmaxQ, ← Ideal.map_pow] at hc
  have hmem : ∑ j, c' j * y j ∈ maximalIdeal B ^ 2 ⊔ L := by
    have := Ideal.mem_comap.2 hc
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker] at this
  obtain ⟨q, hq, w, hw, hqw⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  have hrel : ∑ j, c' j * y j + (-a) * (p0 - y j0 * r) ∈ maximalIdeal B ^ 2 := by
    have : ∑ j, c' j * y j + (-a) * (p0 - y j0 * r) = q := by rw [← hqw]; ring
    rw [this]; exact hq
  have hcj := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAtCenter.RegularQuotient.mem_maximalIdeal_of_linear_combination_mem_sq p0 y hP j0 r (-a) c' hrel).2 j
  rw [hmaxQ, ← hc' j]
  exact Ideal.mem_map_of_mem _ hcj

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.localizedEquationQuotientIsRegular : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.LocalizedEquationQuotientIsRegular.{u} := by
  intro kb Kb _ _ _ p _ n S' _ C' A' Rb σ' z hAR _ hsurj hker hz hRbA hN hreg hpart hne hpz hFFz
  classical
  set k := C'.xs.card
  set e : Fin k → Fin n := fun j => C'.xs.orderEmbOfFin rfl j with he_def
  have he : Function.Injective e := (C'.xs.orderEmbOfFin rfl).injective
  have htz : ∀ j, C'.coord (e j) ∈ z := by
    intro j
    have hmj := hpart.1 j
    have hNU : ((σ' (C'.coord (e j)) : A') : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb := by
      refine ⟨hAR (σ' (C'.coord (e j))).2, fun hU => ?_⟩
      refine (IsLocalRing.mem_maximalIdeal _).1 hmj ?_
      exact isUnit_iff_exists_inv.2 ⟨(⟨_, hU.2.2⟩ : Rb), Subtype.ext (mul_inv_cancel₀ hU.2.1)⟩
    obtain ⟨s, hs, hss⟩ := (hN (σ' (C'.coord (e j)))).1 hNU
    have hdiff : C'.coord (e j) - s ∈ z := by
      have : C'.coord (e j) - s ∈ RingHom.ker σ' := by rw [RingHom.mem_ker, map_sub, hss, sub_self]
      rw [hker] at this
      exact (Ideal.span_le.2 (Set.singleton_subset_iff.2 hpz)) this
    simpa using z.add_mem hdiff hs
  obtain ⟨hy0, hli0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.cotangent_linearIndependent_localization p C' z e he hpz htz
  set B := Localization.AtPrime z
  have hregB : IsRegularLocalRing B := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.isRegularLocalRing_localization C' z
  set yB : Fin k → B := fun j => algebraMap S' B (C'.coord (e j)) with hyB
  have hPB0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun j => algebraMap S' B
      ((Fin.cases (p : S') (fun j => C'.coord (e j)) : Fin (k + 1) → S') j)) :=
    ⟨hy0, hli0⟩
  have hfam : (fun j => algebraMap S' B
      ((Fin.cases (p : S') (fun j => C'.coord (e j)) : Fin (k + 1) → S') j)) =
      (Fin.cases (algebraMap S' B (p : S')) yB : Fin (k + 1) → B) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [yB]
  rw [hfam] at hPB0
  obtain ⟨i0, hi0⟩ := hne
  set j0 : Fin k := (C'.xs.orderIsoOfFin rfl).symm ⟨i0, hi0⟩
  have hej0 : e j0 = i0 := by
    simp only [he_def, j0, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have hα0 : 1 ≤ C'.α i0 := C'.α_pos i0 hi0
  set m' : S' := C'.coord i0 ^ (C'.α i0 - 1) * ∏ l ∈ Finset.univ.erase i0, C'.coord l ^ C'.α l
  have hprod : (∏ l, C'.coord l ^ C'.α l) = C'.coord i0 * m' := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    simp only [m', ← mul_assoc]
    congr 1
    rw [← pow_succ']
    congr 1
    omega
  set r : B := algebraMap S' B (m' * C'.g)
  have hFF : algebraMap S' B (C'.equation p) = algebraMap S' B (p : S') - yB j0 * r := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, hprod, yB, r, hej0, map_sub, map_mul]
    ring
  have hone : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun _ : Fin 1 => algebraMap S' B (C'.equation p)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isPartOfRegularSystemOfParameters_iff]
    refine ⟨fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAtCenter.RegularQuotient.algebraMap_mem_maximalIdeal_of_mem z hFFz, fun c hc l => ?_⟩
    have hl : l = 0 := Subsingleton.elim _ _
    subst hl
    have hc' : c 0 * algebraMap S' B (C'.equation p) ∈ maximalIdeal B ^ 2 := by simpa using hc
    rw [hFF] at hc'
    have hrel : ∑ j, (0 : Fin k → B) j * yB j +
        c 0 * (algebraMap S' B (p : S') - yB j0 * r) ∈ maximalIdeal B ^ 2 := by
      simpa using hc'
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAtCenter.RegularQuotient.mem_maximalIdeal_of_linear_combination_mem_sq _ yB hPB0 j0 r (c 0) 0 hrel).1
  obtain ⟨hr1, hli1⟩ := hone
  obtain ⟨hlocQ, hregQ⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent (B := B) (fun _ : Fin 1 => algebraMap S' B (C'.equation p)) hr1 hli1
  have hspan1 : Ideal.span (Set.range fun _ : Fin 1 => algebraMap S' B (C'.equation p)) =
      Ideal.span {algebraMap S' B (p : S') - yB j0 * r} := by
    rw [Set.range_const, hFF]
  rw [hspan1] at hlocQ hregQ
  have := hlocQ
  have := hregQ
  have hPQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAtCenter.RegularQuotient.isPartOfRegularSystemOfParameters_quotient (algebraMap S' B (p : S')) yB hPB0 j0 r
  set J : Ideal S' := Ideal.span {C'.equation p} with hJdef
  have hJz : J ≤ z := Ideal.span_le.2 (Set.singleton_subset_iff.2 hFFz)
  have hz' := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isPrime_map_quotient_mk z J hJz
  refine ⟨hz', ?_⟩
  have := hz'
  have hloc := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isLocalization_localization_quotient z J hJz
  let E := IsLocalization.algEquiv (z.map (Ideal.Quotient.mk J)).primeCompl
    (Localization.AtPrime (z.map (Ideal.Quotient.mk J))) (B ⧸ J.map (algebraMap S' B))
  have hJf : J.map (algebraMap S' B) = Ideal.span {algebraMap S' B (p : S') - yB j0 * r} := by
    rw [hJdef, Ideal.map_span, Set.image_singleton, hFF]
  let E2 := Ideal.quotEquivOfEq hJf
  let Φ : Localization.AtPrime (z.map (Ideal.Quotient.mk J)) ≃+*
      B ⧸ Ideal.span {algebraMap S' B (p : S') - yB j0 * r} := E.toRingEquiv.trans E2
  refine ⟨IsRegularLocalRing.of_ringEquiv Φ.symm, ?_⟩
  have hT := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isPartOfRegularSystemOfParameters_map_ringEquiv Φ.symm hPQ
  convert hT using 2 with j
  apply Φ.injective
  rw [RingEquiv.apply_symm_apply, RingEquiv.trans_apply]
  have h1 : E.toRingEquiv (algebraMap (S' ⧸ J) (Localization.AtPrime (z.map (Ideal.Quotient.mk J)))
      (Ideal.Quotient.mk J (C'.coord (C'.xs.orderEmbOfFin rfl j)))) =
      algebraMap (S' ⧸ J) (B ⧸ J.map (algebraMap S' B))
        (Ideal.Quotient.mk J (C'.coord (C'.xs.orderEmbOfFin rfl j))) :=
    E.commutes _
  rw [h1, Ideal.Quotient.algebraMap_quotient_map_quotient]
  exact Ideal.quotEquivOfEq_mk hJf _

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAtCenter.RegularQuotient.LocalizedEquationQuotient
