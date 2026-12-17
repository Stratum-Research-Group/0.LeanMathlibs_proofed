import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.PrimeAfterLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.RegularQuotientModP
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.PrimeOfCoordinateSpan
section
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_localizationAway_span_p_coord_isPrime {n : ℕ} {S : Type u} [CommRing S] [IsNoetherianRing S] (p : ℕ) [hp : Fact p.Prime] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (hft : (Int.castRingHom (S ⧸ Ideal.span {(p : S)})).FiniteType) (z : Ideal S) [z.IsPrime]
    (hpz : (p : S) ∈ z) (hxz : ∀ i ∈ C.xs, C.coord i ∈ z) (l : Fin n) (hl : l ∈ C.xs) :
    ∃ h ∉ z, ∀ g ∉ z, ((Ideal.span {(p : S), C.coord l}).map (algebraMap S (Localization.Away (h * g)))).IsPrime := by
  classical
  obtain ⟨hz, hreg, hrsp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.regular_localization_quotient_p p C hft z hpz hxz
  set zb := z.map (Ideal.Quotient.mk (Ideal.span {(p : S)})) with hzb
  have hl' : l ∈ Set.range (C.xs.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hl
  obtain ⟨i0, hi0⟩ := hl'
  obtain ⟨hm, hli⟩ := hrsp
  set y := fun i : Fin C.xs.card => algebraMap (S ⧸ Ideal.span {(p : S)}) (Localization.AtPrime zb)
    (Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.coord (C.xs.orderEmbOfFin rfl i))) with hy
  let r : Fin 1 → Localization.AtPrime zb := fun _ => y i0
  have hr : ∀ j, r j ∈ maximalIdeal (Localization.AtPrime zb) := fun _ => hm i0
  have hli1 : LinearIndependent (ResidueField (Localization.AtPrime zb))
      (fun j => (maximalIdeal (Localization.AtPrime zb)).toCotangent ⟨r j, hr j⟩) :=
    hli.comp (fun _ : Fin 1 => i0) (fun a b _ => Subsingleton.elim a b)
  obtain ⟨_, hDreg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent r hr hli1
  haveI := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (Localization.AtPrime zb ⧸ Ideal.span (Set.range r))
  let φ : S →+* (Localization.AtPrime zb ⧸ Ideal.span (Set.range r)) :=
    (Ideal.Quotient.mk (Ideal.span (Set.range r))).comp
      ((algebraMap (S ⧸ Ideal.span {(p : S)}) (Localization.AtPrime zb)).comp (Ideal.Quotient.mk (Ideal.span {(p : S)})))
  have hyl : y i0 = algebraMap _ (Localization.AtPrime zb) (Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.coord l)) := by
    rw [hy]; simp only; rw [hi0]
  have hrng : Set.range r = {y i0} := Set.range_const
  have hJ : Ideal.span {(p : S), C.coord l} ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    intro s hs
    rcases hs with rfl | hs
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      have h0 : Ideal.Quotient.mk (Ideal.span {(p : S)}) (p : S) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
      simp only [φ, RingHom.comp_apply, h0, map_zero]
    · rw [Set.mem_singleton_iff] at hs; subst hs
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [φ, RingHom.comp_apply]
      rw [← hyl, Ideal.Quotient.eq_zero_iff_mem, hrng]
      exact Ideal.subset_span rfl
  have hnz : ∀ x : S, Ideal.Quotient.mk (Ideal.span {(p : S)}) x ∉ zb → x ∉ z := fun x hx hxz' =>
    hx (Ideal.mem_map_of_mem _ hxz')
  have hsat : ∀ s ∈ RingHom.ker φ, ∃ u ∉ z, u * s ∈ Ideal.span {(p : S), C.coord l} := by
    intro s hs
    rw [RingHom.mem_ker] at hs
    simp only [φ, RingHom.comp_apply] at hs
    rw [Ideal.Quotient.eq_zero_iff_mem, hrng, Ideal.mem_span_singleton'] at hs
    obtain ⟨a, ha⟩ := hs
    obtain ⟨⟨b, v⟩, hbv⟩ := IsLocalization.surj zb.primeCompl a
    simp only at hbv
    have e1 : algebraMap (S ⧸ Ideal.span {(p : S)}) (Localization.AtPrime zb)
        (Ideal.Quotient.mk (Ideal.span {(p : S)}) s * v) = algebraMap (S ⧸ Ideal.span {(p : S)}) (Localization.AtPrime zb)
        (Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.coord l) * b) := by
      rw [map_mul, map_mul, ← ha, ← hbv, ← hyl]; ring
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists zb.primeCompl (Localization.AtPrime zb)).1 e1
    obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective (c : S ⧸ Ideal.span {(p : S)})
    obtain ⟨v', hv'⟩ := Ideal.Quotient.mk_surjective (v : S ⧸ Ideal.span {(p : S)})
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨c' * v', ?_, ?_⟩
    · intro hmem
      rcases (‹z.IsPrime›).mem_or_mem hmem with h1 | h1
      · exact hnz c' (by rw [hc']; exact c.2) h1
      · exact hnz v' (by rw [hv']; exact v.2) h1
    · have e : Ideal.Quotient.mk (Ideal.span {(p : S)}) (c' * v' * s - c' * b' * C.coord l) = 0 := by
        rw [map_sub, map_mul, map_mul, map_mul, map_mul, hc', hv', hb']
        linear_combination hc
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at e
      obtain ⟨d, hd⟩ := e
      have : c' * v' * s = d * (p : S) + (c' * b') * C.coord l := by linear_combination -hd
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hJz : Ideal.span {(p : S), C.coord l} ≤ z := by
    rw [Ideal.span_le]
    rintro _ (rfl | h)
    · exact hpz
    · rw [Set.mem_singleton_iff] at h; rw [h]; exact hxz l hl
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_localizationAway_map_isPrime _ z φ hJ hsat hJz

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.PrimeOfCoordinateSpan
