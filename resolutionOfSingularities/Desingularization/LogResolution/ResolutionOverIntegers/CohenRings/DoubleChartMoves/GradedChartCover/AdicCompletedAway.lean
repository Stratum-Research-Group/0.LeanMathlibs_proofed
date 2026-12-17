import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.AwayRingHomExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ChartQuotientRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartAdicCompletion
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.KunzRegularity
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback

theorem exists_isAdicCompletedAway {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (h : R) :
    ∃ (T : Type u) (_ : CommRing T) (j : Localization.Away h →+* T), IsAdicCompletedAway I h (j.comp (algebraMap R _)) := by
  set J : Ideal (Localization.Away h) := I.map (algebraMap R _)
  have fg : J.FG := IsNoetherian.noetherian _
  let T := AdicCompletion J (Localization.Away h)
  have e0 : I.map ((algebraMap (Localization.Away h) T).comp (algebraMap R _)) = J.map (algebraMap _ T) :=
    (Ideal.map_map _ _).symm
  have ev : ∀ m r, AdicCompletion.evalₐ J m (algebraMap _ T r) = Ideal.Quotient.mk _ r := fun m r => by
    rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq]
  refine ⟨T, inferInstance, algebraMap _ T, ?_, ?_, fun m a => ?_, fun m s hs => ?_⟩
  · exact (IsLocalization.Away.algebraMap_isUnit h).map (algebraMap (Localization.Away h) T)
  · rw [e0]; exact AdicCompletion.isAdicComplete_self J fg
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J m a)
    obtain ⟨⟨s, ⟨_, k, rfl⟩⟩, hsk⟩ := IsLocalization.surj (Submonoid.powers h) r
    refine ⟨s, k, ?_⟩
    simp only at hsk
    have hx : AdicCompletion.evalₐ J m (a * algebraMap (Localization.Away h) T (algebraMap R _ h) ^ k - algebraMap (Localization.Away h) T (algebraMap R _ s)) = 0 := by
      rw [map_sub, map_mul, map_pow, ← hr, ev, ev, ← map_pow, ← map_mul, ← map_sub, ← map_pow, hsk, sub_self, map_zero]
    have hle : J ^ m ≤ J ^ m • (⊤ : Ideal (Localization.Away h)) := by rw [smul_eq_mul, Ideal.mul_top]
    have h1 := AdicCompletion.factor_evalₐ_eq_eval J
      (a * algebraMap (Localization.Away h) T (algebraMap R _ h) ^ k - algebraMap (Localization.Away h) T (algebraMap R _ s)) hle
    rw [hx, map_zero] at h1
    have h2 := (AdicCompletion.pow_smul_top_eq_ker_eval (M := Localization.Away h) (n := m) fg).ge (LinearMap.mem_ker.mpr h1.symm)
    rw [Ideal.smul_top_eq_map] at h2
    rw [e0, ← Ideal.map_pow]; exact h2
  · rw [e0, ← Ideal.map_pow] at hs
    let e : T →+* Localization.Away h ⧸ J ^ m := (AdicCompletion.evalₐ J m).toRingHom
    have h1 := Ideal.mem_map_of_mem e hs
    have hc : e.comp (algebraMap (Localization.Away h) T) = Ideal.Quotient.mk _ := RingHom.ext (ev m)
    rw [Ideal.map_map, hc, Ideal.map_quotient_self, Ideal.mem_bot] at h1
    have h2 : algebraMap R (Localization.Away h) s ∈ (I ^ m).map (algebraMap R (Localization.Away h)) := by
      rw [Ideal.map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.1 ((ev m _).symm.trans h1)
    obtain ⟨⟨i, ⟨_, a, rfl⟩⟩, hi⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers h) _).mp h2
    simp only at hi
    rw [← map_mul] at hi
    obtain ⟨⟨_, b, rfl⟩, hb⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers h) _).mp hi
    simp only at hb
    refine ⟨b + a, ?_⟩
    rw [show h ^ (b + a) * s = h ^ b * (s * h ^ a) by ring, hb]
    exact Ideal.mul_mem_left _ _ i.2

theorem exists_quotient_span_equiv_of_isAdicCompletedAway {R T : Type u} [CommRing R] [CommRing T] {x h : R} (j : Localization.Away h →+* T)
    (H : IsAdicCompletedAway (Ideal.span {x}) h (j.comp (algebraMap R _))) :
    ∃ e : (Localization.Away h ⧸ Ideal.span {algebraMap R (Localization.Away h) x}) ≃+*
      T ⧸ Ideal.span {j (algebraMap R _ x)}, ∀ y, e (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (j y) := by
  have e0 : (Ideal.span {x}).map (j.comp (algebraMap R _)) ^ 1 = Ideal.span {j (algebraMap R _ x)} := by
    rw [pow_one, Ideal.map_span, Set.image_singleton]; rfl
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h
  let f := Ideal.quotientMap (I := Ideal.span {algebraMap R (Localization.Away h) x}) (Ideal.span {j (algebraMap R _ x)}) j
    (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact Ideal.mem_span_singleton_self _)
  refine ⟨RingEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun y hy => ?_, fun y => ?_⟩, fun y => rfl⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨k, r, hr⟩ := IsLocalization.Away.surj h y
    have h1 : j y ∈ Ideal.span {j (algebraMap R _ x)} := Ideal.Quotient.eq_zero_iff_mem.1 hy
    obtain ⟨m, hm⟩ := H.inj 1 r (by
      rw [e0, RingHom.comp_apply, ← hr, map_mul]; exact Ideal.mul_mem_right _ _ h1)
    rw [pow_one] at hm
    have h2 := Ideal.mem_map_of_mem (algebraMap R (Localization.Away h)) hm
    rw [Ideal.map_span, Set.image_singleton, map_mul, map_pow, ← hr, Ideal.unit_mul_mem_iff_mem _ (hu.pow m),
      Ideal.mul_unit_mem_iff_mem _ (hu.pow k)] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.2 h2
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, k, hr⟩ := H.surj 1 y
    obtain ⟨w, hw⟩ := (hu.pow k).exists_right_inv
    refine ⟨Ideal.Quotient.mk _ (algebraMap R _ r * w), Ideal.Quotient.eq.2 ?_⟩
    rw [e0] at hr
    have := neg_mem (Ideal.mul_mem_right (j w) _ hr)
    simp only [RingHom.comp_apply] at this
    rwa [sub_mul, mul_assoc, ← map_pow, ← map_mul, hw, map_one, mul_one, neg_sub, ← map_mul] at this

section
variable {p n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {A : Type u} [CommRing A] {πI : Ideal A}
  (E : ChartOfAffine C A πI) {D : Type u} [CommRing D] (J : Ideal D) [hJ : IsAdicComplete J D]
include hJ

theorem ringHom_ext_of_definingEquation_eq_zero (f f' : S →+* D) (h0 : f (C.definingEquation p) = 0) (h0' : f' (C.definingEquation p) = 0) (hx : f C.monomial ∈ J) (hx' : f' C.monomial ∈ J)
    (h : ∀ (a : A) (s : S), Ideal.Quotient.mk _ s = E.ι a → f s = f' s) : f = f' := by
  ext s
  refine sub_eq_zero.1 (IsHausdorff.haus (inferInstance : IsHausdorff J D) _ fun M => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨r, y, hy⟩ := (E.modπ M).1 s
  obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (E.ι r)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 ((map_sub _ s s').trans (hs' ▸ hy)))
  have e : s = s' + C.monomial ^ M * y + c * C.definingEquation p := by linear_combination -hc
  rw [e]
  simp only [map_add, map_mul, map_pow, h0, h0', mul_zero, add_zero, h r s' hs', add_sub_add_left_eq_sub]
  exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx M)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx' M))

theorem exists_ringHom_definingEquation_eq_zero_extends (η : A →+* D) (hπ : πI.map η ≤ J) :
    ∃ f : S →+* D, f (C.definingEquation p) = 0 ∧ ∀ (a : A) (s : S), Ideal.Quotient.mk _ s = E.ι a → f s = η a := by
  let K : ℕ → Ideal (S ⧸ Ideal.span {C.definingEquation p}) := fun M => Ideal.span {Ideal.Quotient.mk _ (C.monomial ^ M)}
  have hK : ∀ M z, z ∈ K M ↔ ∃ y : S, z = Ideal.Quotient.mk _ (C.monomial ^ M * y) := fun M z => by
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨y, by rw [map_mul, mul_comm]⟩
    · rintro ⟨y, rfl⟩; exact ⟨Ideal.Quotient.mk _ y, by rw [map_mul, mul_comm]⟩
  have hs : ∀ M, Function.Surjective ((Ideal.Quotient.mk (K M)).comp E.ι) := fun M y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hy⟩ := (E.modπ M).1 s
    exact ⟨r, (Ideal.Quotient.eq.2 ((hK M _).2 hy)).symm⟩
  have hk : ∀ M, RingHom.ker ((Ideal.Quotient.mk (K M)).comp E.ι) ≤ RingHom.ker ((Ideal.Quotient.mk (J ^ M)).comp η) :=
    fun M x hx => by
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
      exact Ideal.pow_right_mono hπ M (Ideal.map_pow η πI M ▸ Ideal.mem_map_of_mem _ ((E.modπ M).2 x ((hK M _).1 hx)))
  let f : (M : ℕ) → S →+* D ⧸ J ^ M := fun M =>
    ((RingHom.liftOfSurjective _ (hs M) ⟨_, hk M⟩).comp (Ideal.Quotient.mk _)).comp (Ideal.Quotient.mk _)
  have hf : ∀ M N, M ≤ N → ∀ (s : S) (r : A), Ideal.Quotient.mk _ s - E.ι r ∈ K N → f M s = Ideal.Quotient.mk _ (η r) :=
    fun M N hle s r h => by
      have h1 : Ideal.Quotient.mk (K M) (Ideal.Quotient.mk _ s) = ((Ideal.Quotient.mk (K M)).comp E.ι) r :=
        Ideal.Quotient.eq.2 (Ideal.span_singleton_le_span_singleton.2 (map_dvd _ (pow_dvd_pow _ hle)) h)
      simp only [f, RingHom.comp_apply (RingHom.comp _ _), RingHom.comp_apply _ (Ideal.Quotient.mk (K M)), h1]
      exact RingHom.liftOfSurjective_comp_apply _ (hs M) ⟨_, hk M⟩ r
  have hc : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow J hle).comp (f n) = f m := fun {m n} hle => by
    ext s
    obtain ⟨r, hy⟩ := (E.modπ n).1 s
    rw [RingHom.comp_apply, hf n n le_rfl s r ((hK n _).2 hy), hf m n hle s r ((hK n _).2 hy)]; rfl
  have key : ∀ (a : A) (s : S), Ideal.Quotient.mk _ s = E.ι a → IsAdicComplete.liftRingHom J f hc s = η a := fun a s h => by
    refine sub_eq_zero.1 (IsHausdorff.haus (inferInstance : IsHausdorff J D) _ fun M => ?_)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, IsAdicComplete.mk_liftRingHom,
      hf M M le_rfl s a (by rw [h, sub_self]; exact zero_mem _)]
  refine ⟨_, ?_, key⟩
  rw [key 0 _ (by rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)), map_zero]
end

theorem isDomain_of_isDomain_localization_of_le_maximal {R : Type u} [CommRing R] {ι : Type} (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime)
    (hloc : ∀ (m : Ideal R) [m.IsMaximal], IsDomain (Localization.AtPrime m))
    (hcov : ∀ m : Ideal R, m.IsMaximal → ∃ i, P i ≤ m) (m₀ : Ideal R) [m₀.IsMaximal] (h0 : ∀ i, P i ≤ m₀) : IsDomain R := by
  have key : ∀ (m : Ideal R) [m.IsMaximal] (i : ι), P i ≤ m → ∀ a : R,
      (algebraMap R (Localization.AtPrime m) a = 0 ↔ ∃ s ∉ P i, s * a = 0) := fun m _ i hi a => by
    have := hloc m
    constructor
    · intro h
      obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ a).1 h
      exact ⟨s, fun h' => s.2 (hi h'), hs⟩
    · rintro ⟨s, hs, h⟩
      have h1 := congrArg (algebraMap R (Localization.AtPrime m)) h
      rw [map_mul, map_zero, mul_eq_zero] at h1
      refine h1.resolve_left fun h2 => ?_
      obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ s).1 h2
      exact ((hP i).mem_or_mem (ht ▸ zero_mem _ : (t : R) * s ∈ P i)).elim (fun h' => t.2 (hi h')) hs
  have := hloc m₀
  refine Function.Injective.isDomain (algebraMap R (Localization.AtPrime m₀)) ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
  refine eq_zero_of_localization a fun m hm => ?_
  obtain ⟨i, hi⟩ := hcov m hm
  exact (key m i hi a).2 ((key m₀ i (h0 i) a).1 ha)

theorem isDomain_quotient_definingEquation {p n : ℕ} [Fact p.Prime] {S : Type u} [CommRing S] (C : StrictLogChart p n S)
    (hd : ∀ i ∈ C.xs, IsDomain (S ⧸ Ideal.span {(p : S), C.coord i}))
    (hne : Ideal.span (insert (p : S) (C.coord '' C.xs)) ≠ ⊤) : IsDomain (S ⧸ Ideal.span {C.definingEquation p}) := by
  have hFF : ∀ i ∈ C.xs, Ideal.span {C.definingEquation p} ≤ Ideal.span {(p : S), C.coord i} := fun i hi => by
    rw [Ideal.span_le, Set.singleton_subset_iff, StrictLogChart.definingEquation]
    refine sub_mem (Ideal.subset_span (by simp)) (Ideal.mul_mem_right _ _ ?_)
    exact Ideal.mem_of_dvd _ ((dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (C.α_pos i hi))).trans
      (Finset.dvd_prod_of_mem (fun k => C.coord k ^ C.α k) (Finset.mem_univ i))) (Ideal.subset_span (by simp))
  obtain ⟨m₀, hm₀, hle⟩ := Ideal.exists_le_maximal _ hne
  have hPm : ∀ i ∈ C.xs, Ideal.span {(p : S), C.coord i} ≤ m₀ := fun i hi => (Ideal.span_mono (by
    rintro _ (rfl | rfl); exacts [Or.inl rfl, Or.inr ⟨i, hi, rfl⟩])).trans hle
  obtain ⟨i₀, hi₀⟩ := C.xs_ne
  have hm : (m₀.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p}))).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact (hFF i₀ hi₀).trans (hPm i₀ hi₀))
  refine isDomain_of_isDomain_localization_of_le_maximal (ι := C.xs) (fun i => (Ideal.span {(p : S), C.coord i}).map (Ideal.Quotient.mk _)) (fun i => ?_)
    (fun m _ => ?_) (fun m hm => ?_) (m₀.map (Ideal.Quotient.mk _)) fun i => Ideal.map_mono (hPm i i.2)
  · have := (Ideal.Quotient.isDomain_iff_prime _).1 (hd i i.2)
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hFF i i.2)
  · have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartRegularity.isRegularLocalRing_localization_quotient_definingEquation (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.kunzRegularity p) C m
    exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  · have hj := C.complete.le_jacobson_bot
    let m' := m.comap (Ideal.Quotient.mk (Ideal.span {C.definingEquation p}))
    have hm' : m'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have h1 : Ideal.span {(p : S), ∏ i, C.τ (MvPolynomial.X i) ^ C.α i} ≤ m' := hj.trans (sInf_le ⟨bot_le, hm'⟩)
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 (h1 (Ideal.subset_span (Or.inr rfl)))
    have hα : C.α i ≠ 0 := fun h => hm'.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [h] using hi))
    refine ⟨⟨i, by_contra fun h => hα (C.α_zero i h)⟩, Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)⟩
    rintro _ (rfl | rfl)
    exacts [h1 (Ideal.subset_span (Or.inl rfl)), hm'.isPrime.mem_of_pow_mem _ hi]
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
