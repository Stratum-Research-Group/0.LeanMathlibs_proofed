import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.AdditivityRingDomain
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.DvrPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.IdentityPrincipleOfDvrPoint
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.UnitLocalizationDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace UniversalQuotientRing
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing (extraVarRing toAway universalRing modP PolyVars modPPolyRing charP_modP)
open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}

theorem isUnit_of_v_eq_one {x : O} (h : V.v x = 1) : IsUnit x :=
  isUnit_of_dvd_one (V.dvd_of_le 1 x (by rw [map_one, h]))

theorem exists_ringHom_v_eq_one_of_finiteType {κ : Type u} [Field κ] [CharP κ p] (hSeminormsArePullbacks : BoundedSeminormsArePullbacks V κ) {D : Type u} [CommRing D] [IsDomain D]
    (k : κ →+* D) (hk : k.FiniteType) : ∃ ψ : D →+* O, ∀ y, y ≠ 0 → V.v (ψ y) = 1 := by
  classical
  letI := k.toAlgebra
  haveI : Algebra.FiniteType κ D := hk
  obtain ⟨N, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType κ D)
  obtain ⟨φ, hφ⟩ := PerfectionSeminormExtension.exists_ringHom_seminorm_eq_of_le_one hSeminormsArePullbacks N (fun g => if f g = 0 then 0 else 1)
    ⟨by simp, by simp, fun x y => by by_cases hx : f x = 0 <;> by_cases hy : f y = 0 <;> simp [hx, hy],
      fun x y => by
        by_cases hx : f x = 0 <;> by_cases hy : f y = 0 <;> simp [hx, hy]
        split_ifs <;> simp⟩ (fun g => by split_ifs <;> simp)
  have hker : RingHom.ker f.toRingHom ≤ RingHom.ker φ := fun g hg =>
    V.eq_zero _ (by rw [← hφ g, if_pos (show f g = 0 from hg)])
  refine ⟨f.toRingHom.liftOfSurjective hf ⟨φ, hker⟩, fun y hy => ?_⟩
  obtain ⟨g, rfl⟩ := hf y
  rw [show (f.toRingHom.liftOfSurjective hf ⟨φ, hker⟩) (f g) = φ g from
    RingHom.liftOfSurjective_comp_apply _ _ _ g, ← hφ g, if_neg hy]

variable {n nB r' : ℕ} {S : Type u} [CommRing S] (Ch : StrictLogChart p n S) (τL : LocalTranslation p Ch r' nB)

theorem exists_ringHom_map_coordinate_eq_pseudouniformizer {κ : Type u} [Field κ] [CharP κ p] (hSeminormsArePullbacks : BoundedSeminormsArePullbacks V κ) (kS : κ →+* QuotientPMonomial p Ch) (hft : kS.FiniteType)
    [IsDomain (modP p S)] (i : Fin n) (hi : i ∈ Ch.xs) (hpr : Prime (coordinate Ch τL i)) :
    ∃ (φ : localizedRing Ch τL →+* O) (ϖ : O), ϖ ≠ 0 ∧ V.v ϖ < 1 ∧ φ (coordinate Ch τL i) = ϖ ∧ ∀ c, ¬ coordinate Ch τL i ∣ c → V.v (φ c) = 1 := by
  classical
  haveI := charP_modP (p := p) (S := S)
  haveI hP : (Ideal.span {coordinate Ch τL i}).IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).2 hpr
  set q : Ideal (modPPolyRing p n r' nB S) := (Ideal.span {coordinate Ch τL i}).comap (algebraMap _ (localizedRing Ch τL)) with hq
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  have hti : (C (Ideal.Quotient.mk _ (Ch.coord i)) : modPPolyRing p n r' nB S) ∈ q := Ideal.mem_span_singleton_self _
  let σ0 : S →+* modPPolyRing p n r' nB S ⧸ q := (Ideal.Quotient.mk q).comp (C.comp (Ideal.Quotient.mk _))
  let σ : QuotientPMonomial p Ch →+* modPPolyRing p n r' nB S ⧸ q := Ideal.Quotient.lift _ σ0 fun a ha => by
    refine (Ideal.span_le.2 ?_ : _ ≤ RingHom.ker σ0) ha
    rintro _ (rfl | rfl)
    · show Ideal.Quotient.mk q (C (Ideal.Quotient.mk _ (p : S))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, map_zero]
    · show σ0 _ = 0
      obtain ⟨c, hc⟩ : Ch.coord i ∣ ∏ k, Ch.coord k ^ Ch.α k := (dvd_pow_self _ (by have := Ch.α_pos i hi; omega)).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      rw [hc, map_mul, show σ0 (Ch.coord i) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hti, zero_mul]
  let ev : MvPolynomial (PolyVars n r' nB) (QuotientPMonomial p Ch) →+* modPPolyRing p n r' nB S ⧸ q :=
    eval₂Hom σ fun v => Ideal.Quotient.mk q (X v)
  have hev : Function.Surjective ev := by
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction y using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨C (Ideal.Quotient.mk _ s), by simp only [ev, eval₂Hom_C]; rfl⟩
    | add a b ha hb => obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb; exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
    | mul_X a v ha => obtain ⟨x, hx⟩ := ha; exact ⟨x * X v, by rw [map_mul, map_mul, hx]; simp [ev]⟩
  have hC : (C : QuotientPMonomial p Ch →+* MvPolynomial (PolyVars n r' nB) (QuotientPMonomial p Ch)).FiniteType := by
    rw [← MvPolynomial.algebraMap_eq, RingHom.finiteType_algebraMap]; infer_instance
  obtain ⟨ψ, hψ⟩ := exists_ringHom_v_eq_one_of_finiteType hSeminormsArePullbacks _ ((RingHom.FiniteType.of_surjective ev hev).comp (hC.comp hft))
  obtain ⟨ϖ, hϖ⟩ := V.exists_val (1 / 2) (by norm_num) (by norm_num)
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; rw [map_zero] at hϖ; norm_num at hϖ
  have hϖ1 : V.v ϖ < 1 := by rw [hϖ]; norm_num
  let ψP : modPPolyRing p n r' nB S →+* O := ψ.comp (Ideal.Quotient.mk q)
  obtain ⟨fS, hf0, hft'⟩ := taylorLiftExists p (modP p S) n (fun k => Ideal.Quotient.mk _ (Ch.coord k))
    Ch.fpair.2.2 O (Ideal.span {ϖ}) (Ideal.span {ϖ})
    ⟨V.complete ϖ hϖ0 hϖ1, le_rfl, le_antisymm ((iInf_le _ 1).trans (by simp)) (le_iInf fun _ => le_sup_left)⟩
    ((Ideal.Quotient.mk _).comp (ψP.comp C)) (fun k => if k = i then ϖ else ψP (C (Ideal.Quotient.mk _ (Ch.coord k))))
    (fun k => by
      by_cases h : k = i
      · subst h
        rw [if_pos rfl, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
        show 0 = Ideal.Quotient.mk _ (ψ (Ideal.Quotient.mk q _))
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hti, map_zero, map_zero]
      · rw [if_neg h]; rfl)
  let φP : modPPolyRing p n r' nB S →+* O := eval₂Hom fS fun v => ψP (X v)
  have hcong : (Ideal.Quotient.mk (Ideal.span {ϖ})).comp φP = (Ideal.Quotient.mk _).comp ψP :=
    MvPolynomial.ringHom_ext (fun a => by
      simp only [φP, RingHom.comp_apply, eval₂Hom_C]; exact RingHom.congr_fun hf0 a) fun v => by simp [φP]
  have hv : ∀ y, y ∉ q → V.v (φP y) = 1 := fun y hy => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (RingHom.congr_fun hcong y))
    have h1 : V.v (ψP y) = 1 := hψ _ fun h => hy (Ideal.Quotient.eq_zero_iff_mem.1 h)
    rw [show φP y = ψP y + c * ϖ by rw [hc]; ring, V.v.map_add_eq_of_lt_left, h1]
    rw [h1, map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one c)) hϖ1
  have hM : ∀ m : unitPreimageSubmonoid Ch τL, (m : modPPolyRing p n r' nB S) ∉ q := fun m hm => hpr.not_unit
    (isUnit_of_dvd_unit (Ideal.mem_span_singleton.1 hm) (IsLocalization.map_units (localizedRing Ch τL) m))
  refine ⟨IsLocalization.lift (M := unitPreimageSubmonoid Ch τL) fun m => isUnit_of_v_eq_one (hv _ (hM m)), ϖ, hϖ0, hϖ1, ?_, fun c hc => ?_⟩
  · rw [coordinate, IsLocalization.lift_eq]; simp only [φP, eval₂Hom_C]; rw [hft', if_pos rfl]
  · obtain ⟨⟨y, m⟩, h⟩ := IsLocalization.surj (unitPreimageSubmonoid Ch τL) c
    have hy : y ∉ q := fun hy => by
      have : coordinate Ch τL i ∣ c * algebraMap _ _ (m : modPPolyRing p n r' nB S) := h ▸ Ideal.mem_span_singleton.1 hy
      exact (hpr.dvd_or_dvd this).elim hc fun h' => hM m (Ideal.mem_span_singleton.2 h')
    have := congrArg (fun z => V.v (IsLocalization.lift (M := unitPreimageSubmonoid Ch τL) (S := localizedRing Ch τL)
      (fun m => isUnit_of_v_eq_one (hv _ (hM m))) z)) h
    simp only [map_mul, IsLocalization.lift_eq, hv _ (hM m), hv _ hy, mul_one] at this
    exact this

theorem boundaryMonomial_dvd_of_forall_mem_span {κ : Type u} [Field κ] [CharP κ p] (hSeminormsArePullbacks : BoundedSeminormsArePullbacks V κ) (kS : κ →+* QuotientPMonomial p Ch) (hft : kS.FiniteType)
    [IsDomain (modP p S)] [Nontrivial (universalRing τL.h τL.tau)] (hxs : ∀ i ∈ Ch.xs, IsDomain (S ⧸ Ideal.span {(p : S), Ch.coord i}))
    (d : localizedRing Ch τL) (h : ∀ φ : localizedRing Ch τL →+* O, φ (boundaryMonomial Ch τL) ≠ 0 → V.v (φ (boundaryMonomial Ch τL)) < 1 →
      φ d ∈ Ideal.span {φ (boundaryMonomial Ch τL)}) : boundaryMonomial Ch τL ∣ d := by
  haveI := isDomain_localizedRing Ch τL
  haveI := Ch.noeth
  haveI : IsNoetherianRing (localizedRing Ch τL) := IsLocalization.isNoetherianRing (unitPreimageSubmonoid Ch τL) _ inferInstance
  refine Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.PrimeMultiplicity.prod_pow_dvd_of_emultiplicity_le (fun i : Ch.xs => coordinate Ch τL i.1) (fun i => Ch.α i.1)
    (fun i => prime_or_isUnit_coordinate Ch τL i.1 (hxs i.1 i.2)) Finset.univ _ fun i _ hpi hαi => ?_
  obtain ⟨φ, ϖ, h0, h1, hx, hu⟩ := exists_ringHom_map_coordinate_eq_pseudouniformizer Ch τL hSeminormsArePullbacks kS hft i.1 i.2 hpi
  have val : ∀ c, c ≠ 0 → ∃ k : ℕ, emultiplicity (coordinate Ch τL i.1) c = k ∧ V.v (φ c) = V.v ϖ ^ k := fun c hc => by
    have hf : FiniteMultiplicity (coordinate Ch τL i.1) c := FiniteMultiplicity.of_prime_left hpi hc
    obtain ⟨y, hy, hn⟩ := hf.exists_eq_pow_mul_and_not_dvd
    refine ⟨_, hf.emultiplicity_eq_multiplicity, ?_⟩
    conv_lhs => rw [hy, map_mul, map_mul, hu y hn, mul_one, map_pow, map_pow, hx]
  by_cases hd : d = 0
  · rw [hd, emultiplicity_zero]; exact le_top
  obtain ⟨a, ha, hva⟩ := val _ (boundaryMonomial_ne_zero Ch τL)
  obtain ⟨b, hb, hvb⟩ := val d hd
  have hv0 : 0 < V.v ϖ := pos_iff_ne_zero.2 fun h' => h0 (V.eq_zero _ h')
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact emultiplicity_eq_zero.1 (by exact_mod_cast ha) ((dvd_pow_self _ hαi.ne').trans
      (Finset.dvd_prod_of_mem (fun j : Ch.xs => coordinate Ch τL j.1 ^ Ch.α j.1) (Finset.mem_univ i)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h φ (fun h' => by
    rw [h', map_zero] at hva; exact (pow_pos hv0 a).ne hva) (by rw [hva]; exact pow_lt_one₀ zero_le h1 ha0))
  have hle : V.v ϖ ^ b ≤ V.v ϖ ^ a := by
    rw [← hvb, ← hva, ← hc, map_mul]; exact mul_le_of_le_one_left zero_le (V.le_one c)
  change emultiplicity _ (boundaryMonomial Ch τL) ≤ _
  rw [ha, hb]
  exact_mod_cast (pow_le_pow_iff_right_of_lt_one₀ hv0 h1).1 hle
end UniversalQuotientRing
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
