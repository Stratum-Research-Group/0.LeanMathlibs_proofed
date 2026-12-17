import LargeCharacteristic.Mixed.LogGerm.MuDecomposition
import LargeCharacteristic.Mixed.LogGerm.MuDecompositionLocal
import LargeCharacteristic.Mixed.LogGerm.ClassDDComponents
import LargeCharacteristic.LocalInvariant.RingEquivTransport
import LargeCharacteristic.LocalInvariant.SemicontinuityProof
import LargeCharacteristic.LocalInvariant.Completion
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Invariant.SepParamFinite

noncomputable section

universe u

open scoped Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section LocalMuSum

private theorem localMuSum_muQ_comap {R T : Type u} [CommRing R] [IsLocalRing R]
    [CommRing T] [IsLocalRing T] (f : R →+* T) (hf : Function.Surjective f) (P : Ideal T)
    [hP : P.IsPrime] :
    haveI := muDecomp_quot_isLocalRing T P
    (if h : (P.comap f).IsPrime then (haveI := h; haveI := muDecomp_quot_isLocalRing R (P.comap f);
      ClassDD.mu (R ⧸ P.comap f)) else 0) = ClassDD.mu (T ⧸ P) := by
  have := muDecomp_quot_isLocalRing T P
  have hP' : (P.comap f).IsPrime := Ideal.comap_isPrime f P
  rw [dif_pos hP']
  have := muDecomp_quot_isLocalRing R (P.comap f)
  let g : R →+* T ⧸ P := (Ideal.Quotient.mk P).comp f
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hf
  have hker : RingHom.ker g = P.comap f := by
    ext x
    simp only [g, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_comap]
  let E : R ⧸ P.comap f ≃+* T ⧸ P :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hg)
  exact (ClassDDTransport.mu_eq E).symm

private theorem localMuSum_sum {R T : Type u} [CommRing R] [IsLocalRing R]
    [CommRing T] [IsLocalRing T] (f : R →+* T) (hf : Function.Surjective f) {I : Ideal R}
    (hI : RingHom.ker f = I) (hfinR : I.minimalPrimes.Finite) (hfinT : (minimalPrimes T).Finite) :
    ∑ W' ∈ hfinR.toFinset, (if h : W'.IsPrime then (haveI := h; haveI := muDecomp_quot_isLocalRing R W';
        ClassDD.mu (R ⧸ W')) else 0) =
      ∑ P : hfinT.toFinset,
        (haveI := Ideal.minimalPrimes_isPrime ((Set.Finite.mem_toFinset hfinT).mp P.2)
         haveI := muDecomp_quot_isLocalRing T P.1
         ClassDD.mu (T ⧸ P.1)) := by
  classical
  have himg : I.minimalPrimes = Ideal.comap f '' minimalPrimes T := by
    rw [← hI, RingHom.ker_eq_comap_bot, Ideal.comap_minimalPrimes_eq_of_surjective hf]
  have hfs : hfinR.toFinset = hfinT.toFinset.image (Ideal.comap f) := by
    ext J
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, himg, Set.mem_image]
  rw [hfs, Finset.sum_image fun a _ b _ h => Ideal.comap_injective_of_surjective f hf h,
    ← Finset.sum_coe_sort hfinT.toFinset]
  refine Finset.sum_congr rfl fun P _ => ?_
  have := Ideal.minimalPrimes_isPrime ((Set.Finite.mem_toFinset hfinT).mp P.2)
  exact localMuSum_muQ_comap f hf P.1

end LocalMuSum

section LocalMuSumMain

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

private theorem localMuSum_quot_isClassDD [IsNoetherianRing D]
    [IsAdicComplete (maximalIdeal D) D] [Infinite (ResidueField D)] (p : ℕ) [Fact p.Prime]
    (W : Ideal D) [W.IsPrime] (hp : (p : D) ∈ W) :
    haveI := muDecomp_quot_isLocalRing D W
    CharP (ResidueField (D ⧸ W)) p ∧ IsClassDD (D ⧸ W) := by
  have := muDecomp_quot_isLocalRing D W
  set S := D ⧸ W
  have hWt : W ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  have hcomp : IsAdicComplete (maximalIdeal S) S := sepFinite_quotient_isAdicComplete W hWt
  have hp0 : ((p : ℕ) : S) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk W), Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp0
  have hres : CharP (ResidueField S) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast (residue S), hp0, map_zero])
  refine ⟨hres, ?_⟩
  have hloc : IsLocalHom (Ideal.Quotient.mk W) := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have hm : Ideal.Quotient.mk W a ∈ maximalIdeal S := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal a).mpr hna)
    exact (mem_maximalIdeal _).mp hm ha
  have hinf : Infinite (ResidueField S) :=
    Infinite.of_injective _ (ResidueField.map (Ideal.Quotient.mk W)).injective
  have : IsNoetherianRing S := Ideal.Quotient.isNoetherianRing _
  have : IsAdicComplete (maximalIdeal S) S := hcomp
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := S)
  obtain ⟨F, hmin, hcard⟩ :=
    Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal S)
  let t : Fin F.card → S := fun i => (F.equivFin.symm i : S)
  have hrange : Set.range t = (F : Set S) := by
    ext x
    refine ⟨?_, fun hx => ⟨F.equivFin ⟨x, hx⟩, by simp [t]⟩⟩
    rintro ⟨i, rfl⟩
    exact (F.equivFin.symm i).2
  have hsp : Ideal.span (F : Set S) ≤ maximalIdeal S := hmin.1.2
  have ht : ∀ i, t i ∈ maximalIdeal S := fun i => hsp (Ideal.subset_span (F.equivFin.symm i).2)
  have hrad : (Ideal.span (Set.range t)).radical = maximalIdeal S := by
    rw [hrange]
    refine le_antisymm ((maximalIdeal.isMaximal _).isPrime.radical_le_iff.mpr hsp) ?_
    refine le_trans ?_ (Ideal.sInf_minimalPrimes (I := Ideal.span (F : Set S))).le
    exact le_sInf fun q (hq : q ∈ (Ideal.span (F : Set S)).minimalPrimes) =>
      hmin.2 hq.1 (le_maximalIdeal hq.1.1.ne_top)
  have hn : ringKrullDim S = (F.card : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hcard]
    rfl
  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal S) t ht
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective ι hι hn t ht hrad Φ hΦC hΦX
  have hproj : IsProjection S Φ :=
    { injective := hinj
      isLocalHom := RingHom.IsIntegral.isLocalHom hfin.to_isIntegral hinj
      residue_apply_C := fun c => by
        have h := RingHom.congr_fun hΦC c
        rw [RingHom.comp_apply] at h
        rw [h]
        exact hι c
      finite := hfin }
  refine ⟨inferInstance, hcomp, hinf, F.card, Φ, hproj, fun v d hvd => ?_⟩
  rcases mul_eq_zero.mp hvd with h | h
  · exact Or.inl (hinj (by rw [h, map_zero]))
  · exact Or.inr h

theorem localMuSum_eq
    [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y) {W : Ideal D} (hW : (Ideal.span (e '' {j | e j ∈ y})).IsMinimalPrime W)
    (hWy : W ≤ y)
    (hfin : (W.map (algebraMap D (logCompletion (Localization.AtPrime y)))).minimalPrimes.Finite) :
    muDecompLocalMu D y W hWy = ∑ W' ∈ hfin.toFinset, (if h : W'.IsPrime then (haveI := h;
      haveI := muDecomp_quot_isLocalRing _ W'; ClassDD.mu (logCompletion (Localization.AtPrime y) ⧸ W'))
      else 0) := by
  have := hW.isPrime
  have := muDecomp_quot_isLocalRing D W
  have := hD.isAdicComplete
  have := hD.infinite_residueField
  set p := ringChar (ResidueField D) with hpdef
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have hpW : (p : D) ∈ W := by
    obtain ⟨j, hj⟩ := hJ
    rcases hD.vertical with h | ⟨_, h⟩
    · rw [h]
      exact W.zero_mem
    · exact hW.le (Ideal.span_mono (Set.singleton_subset_iff.2
        (Set.mem_image_of_mem e (show j ∈ {j | e j ∈ y} from hj))) (h j))
  obtain ⟨hres, hDD⟩ := localMuSum_quot_isClassDD p W hpW
  have := hres
  have hyW : (y.map (Ideal.Quotient.mk W)).IsPrime := muDecompLocal_map_isPrime y W hWy
  have hTDD := (LocalInvariant.semicontinuityProof_isClassDD_mu_le hDD p
    (y.map (Ideal.Quotient.mk W)) (LocalInvariant.isLocalCompletion_adicCompletion _)).1
  have hTred := muDecompLocal_isReduced hD y W hWy hpW
  obtain ⟨E⟩ := muDecompLocal_completion_quotient_equiv y W hWy
  have : IsNoetherianRing (logCompletion (Localization.AtPrime (y.map (Ideal.Quotient.mk W)))) :=
    hTDD.isNoetherianRing
  have hfinT : (minimalPrimes
      (logCompletion (Localization.AtPrime (y.map (Ideal.Quotient.mk W))))).Finite :=
    minimalPrimes.finite_of_isNoetherianRing (R := _)
  let f := E.toRingHom.comp (Ideal.Quotient.mk
    (W.map (algebraMap D (logCompletion (Localization.AtPrime y)))))
  have hf : Function.Surjective f := E.surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f = W.map (algebraMap D (logCompletion (Localization.AtPrime y))) := by
    ext x
    simp only [f, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, map_eq_zero_iff _ E.injective, Ideal.Quotient.eq_zero_iff_mem]
  rw [localMuSum_sum f hf hker hfin hfinT]
  unfold muDecompLocalMu
  exact classDDComp_mu_eq_sum hTDD hfinT

end LocalMuSumMain

end LargeCharacteristic.Mixed

end
