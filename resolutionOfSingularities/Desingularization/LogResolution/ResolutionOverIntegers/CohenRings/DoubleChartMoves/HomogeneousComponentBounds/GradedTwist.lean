import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerAdicCompleteness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceOnTorus
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
import Mathlib.RingTheory.AdicCompletion.RingHom
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.GradedTwistRingHom
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorusCorrespondence

theorem exists_gradedTwist_ringHom {S B : Type*} [CommRing S] [CommRing B] {J : ℕ} (𝒮 : (Fin J → ℤ) → AddSubgroup S) [GradedRing 𝒮]
    (f : S →+* B) (χ : (Fin J → ℤ) → B) (h0 : χ 0 = 1) (hmul : ∀ u v, χ (u + v) = χ u * χ v) :
    ∃ fc : S →+* B, ∀ u s, s ∈ 𝒮 u → fc s = χ u * f s := by
  let g : ∀ u, 𝒮 u →+ B := fun u =>
    (AddMonoidHom.mulLeft (χ u)).comp (f.toAddMonoidHom.comp (𝒮 u).subtype)
  let F : (DirectSum (Fin J → ℤ) fun u => 𝒮 u) →+* B :=
    DirectSum.toSemiring g (by simp [g, h0]) (by
      intro i j ai aj
      simp only [g, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, AddSubgroup.coe_subtype,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, SetLike.coe_gMul, map_mul, hmul]
      ring)
  refine ⟨F.comp (DirectSum.decomposeRingEquiv 𝒮).toRingHom, fun u s hs => ?_⟩
  change F (DirectSum.decompose 𝒮 s) = _
  rw [DirectSum.decompose_of_mem 𝒮 hs, DirectSum.toSemiring_of]
  rfl

variable {p : ℕ} [Fact p.Prime] {n J : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} (𝒢 : GradedChart C J)

theorem induction_homogeneous_of_mem_completionIdeal_pow (M : ℕ) (Q : S → Prop) (hc : ∀ s ∈ C.completionIdeal ^ M, Q s) (hh : ∀ u, ∀ s ∈ 𝒢.𝒜 u, Q s)
    (ha : ∀ a b, Q a → Q b → Q (a + b)) (s : S) : Q s := by
  letI := 𝒢.graded M
  have key : ∀ x : S ⧸ C.completionIdeal ^ M, ∀ s, Ideal.Quotient.mk _ s = x → Q s := by
    intro x
    induction x using DirectSum.Decomposition.inductionOn
      (fun l => (𝒢.𝒜 l).map (Ideal.Quotient.mk (C.completionIdeal ^ M)).toAddMonoidHom) with
    | zero => exact fun s hs => hc s (Ideal.Quotient.eq_zero_iff_mem.1 hs)
    | homogeneous m =>
      intro s hs
      obtain ⟨s', hs', e⟩ := m.2
      have := ha _ _ (hh _ s' hs') (hc (s - s') (Ideal.Quotient.eq.1 (hs.trans e.symm)))
      rwa [add_sub_cancel] at this
    | add a b iha ihb =>
      intro s hs
      obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
      have := ha _ _ (iha a' rfl) (ihb (s - a') (by rw [map_sub, hs, add_sub_cancel_left]))
      rwa [add_sub_cancel] at this
  exact key _ s rfl

theorem exists_gradedTwist_ringHom_of_isAdicComplete {B : Type*} [CommRing B] (I : Ideal B) [IsAdicComplete I B] (f : S →+* B) (hf : C.completionIdeal ≤ I.comap f)
    (χ : (Fin J → ℤ) → B) (h0 : χ 0 = 1) (hmul : ∀ u v, χ (u + v) = χ u * χ v) :
    ∃ fc : S →+* B, ∀ u s, s ∈ 𝒢.𝒜 u → fc s = χ u * f s := by
  have hM : ∀ M : ℕ, C.completionIdeal ^ M ≤ (I ^ M).comap f := fun M =>
    (Ideal.pow_right_mono hf M).trans (Ideal.le_comap_pow f M)
  have ex : ∀ M : ℕ, ∃ g : S ⧸ C.completionIdeal ^ M →+* B ⧸ I ^ M, ∀ u s, s ∈ 𝒢.𝒜 u →
      g (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (χ u * f s) := fun M => by
    letI := 𝒢.graded M
    obtain ⟨g, hg⟩ := exists_gradedTwist_ringHom (fun l => (𝒢.𝒜 l).map (Ideal.Quotient.mk (C.completionIdeal ^ M)).toAddMonoidHom)
      (Ideal.quotientMap _ f (hM M)) (fun u => Ideal.Quotient.mk _ (χ u)) (by rw [h0, map_one])
      (fun u v => by rw [hmul, map_mul])
    exact ⟨g, fun u s hs => by
      rw [hg u (Ideal.Quotient.mk _ s) ⟨s, hs, rfl⟩, Ideal.quotientMap_mk, map_mul]⟩
  choose g hg using ex
  have hc : ∀ {m k : ℕ} (hle : m ≤ k), (Ideal.Quotient.factorPow I hle).comp ((g k).comp (Ideal.Quotient.mk _)) =
      (g m).comp (Ideal.Quotient.mk _) := fun {m k} hle => RingHom.ext fun s => by
    refine induction_homogeneous_of_mem_completionIdeal_pow 𝒢 k (fun s => ((Ideal.Quotient.factorPow I hle).comp ((g k).comp (Ideal.Quotient.mk _))) s =
      ((g m).comp (Ideal.Quotient.mk _)) s) (fun s hs => ?_) (fun u s hs => ?_)
      (fun a b ha hb => by rw [map_add, map_add, ha, hb]) s
    · simp only [RingHom.comp_apply]
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hs, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_le_pow_right hle hs),
        map_zero, map_zero, map_zero]
    · simp only [RingHom.comp_apply]
      rw [hg k u s hs, hg m u s hs]; rfl
  refine ⟨IsAdicComplete.liftRingHom I (fun M => (g M).comp (Ideal.Quotient.mk _)) hc, fun u s hs => ?_⟩
  refine sub_eq_zero.1 (IsHausdorff.haus (I := I) inferInstance _ fun M => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, IsAdicComplete.mk_liftRingHom]
  exact hg M u s hs

variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem apply_monomial_eq_boundaryMonomialAt (τ : S →+* O) : τ C.monomial = boundaryMonomialAt C τ := by simp [boundaryMonomialAt, StrictLogChart.monomial, map_prod, map_pow]

theorem monomial_mem_span_and_natCast_mem_span {V : PerfectCompleteValuation p O} {j : S →+* WittVector p O} {τ : S →+* O} (hC : Corresponds V C j τ) :
    j C.monomial ∈ Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O)) ∧
      ((p : ℕ) : WittVector p O) ∈
        Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O)) := by
  set I := Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O))
  have h1 := hC.2.2 C.monomial
  rw [apply_monomial_eq_boundaryMonomialAt τ] at h1
  have h4 : j C.monomial ∈ I := by
    have := I.add_mem h1 (Ideal.subset_span (by simp) : WittVector.teichmuller p (boundaryMonomialAt C τ) ∈ I)
    simpa using this
  refine ⟨h4, ?_⟩
  have : ((p : ℕ) : WittVector p O) = j (C.definingEquation p) + j C.monomial * j C.g := by
    simp [StrictLogChart.definingEquation, map_sub, map_mul, map_natCast]
  rw [this]; exact I.add_mem (Ideal.subset_span (by simp)) (I.mul_mem_right _ h4)

theorem corresponds_twist (V : PerfectCompleteValuation p O) (g : Fin J → Oˣ) (j jc : S →+* WittVector p O) (τ τc : S →+* O)
    (hjc : ∀ u s, s ∈ 𝒢.𝒜 u →
      jc s = ((∏ k, (Units.map (WittVector.teichmuller p : O →* WittVector p O) (g k)) ^ u k :
        (WittVector p O)ˣ) : WittVector p O) * j s)
    (hτc : ∀ u s, s ∈ 𝒢.𝒜 u → τc s = ((∏ k, g k ^ u k : Oˣ) : O) * τ s) (hC : Corresponds V C j τ) : Corresponds V C jc τc := by
  obtain ⟨hxI, hp⟩ := monomial_mem_span_and_natCast_mem_span hC
  obtain ⟨⟨hne, hlt⟩, hi, hii⟩ := hC
  set χ : (Fin J → ℤ) → Oˣ := fun u => ∏ k, g k ^ u k with hχ
  have hjc' : ∀ u s, s ∈ 𝒢.𝒜 u → jc s = WittVector.teichmuller p (χ u : O) * j s := by
    intro u s hs; rw [hjc u s hs, teichmuller_prod_zpow_units]
  have hτc' : ∀ u s, s ∈ 𝒢.𝒜 u → τc s = (χ u : O) * τ s := hτc
  have hTu : ∀ a : Oˣ, IsUnit (WittVector.teichmuller p (a : O)) :=
    fun a => ⟨Units.map (WittVector.teichmuller p : O →* WittVector p O) a, rfl⟩
  have hF : jc (C.definingEquation p) = j (C.definingEquation p) := by rw [hjc' 0 _ 𝒢.equation_mem_zero]; simp [hχ]
  set μ : Oˣ := ∏ i, χ (𝒢.wt i) ^ C.α i with hμ
  have hx : boundaryMonomialAt C τc = (μ : O) * boundaryMonomialAt C τ := by
    simp only [boundaryMonomialAt, hμ, Units.coe_prod, Units.val_pow_eq_pow_val, ← Finset.prod_mul_distrib, ← mul_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [hτc' _ _ (𝒢.ht i)]
  have hI : Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C τc), jc (C.definingEquation p)} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O)) := by
    rw [hF, hx, map_mul]; exact span_pair_mul_left_of_isUnit _ _ _ (hTu μ)
  set I := Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt C τ), j (C.definingEquation p)} : Set (WittVector p O))
  have hpI : Ideal.span {((p : ℕ) : WittVector p O)} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hp
  have hjx : jc C.monomial ∈ I := by
    have : jc C.monomial = (∏ i, WittVector.teichmuller p (χ (𝒢.wt i) : O) ^ C.α i) * j C.monomial := by
      simp only [StrictLogChart.monomial, map_prod, map_pow, ← Finset.prod_mul_distrib, ← mul_pow]
      exact Finset.prod_congr rfl fun i _ => by rw [hjc' _ _ (𝒢.ht i)]
    rw [this]; exact I.mul_mem_left _ hxI
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hx]; exact fun h => hne ((Units.mul_right_eq_zero μ).1 h)
  · rw [hx, map_mul, v_units_eq_one, one_mul]; exact hlt
  · intro i hi'
    rw [hF, hjc' _ _ (𝒢.ht i), hτc' _ _ (𝒢.ht i), map_mul, ← mul_sub, untiltNorm_mul_of_isUnit _ _ _ _ (hTu _), hx,
      map_mul, map_mul, v_units_eq_one, v_units_eq_one, one_mul, one_mul]
    exact hi i hi'
  · intro s
    rw [hI]
    refine induction_homogeneous_of_mem_completionIdeal_pow 𝒢 1 (fun s => jc s - WittVector.teichmuller p (τc s) ∈ I) (fun s hs => ?_)
      (fun u s hs => ?_) (fun a b ha hb => ?_) s
    · rw [pow_one] at hs
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hs
      refine I.sub_mem ?_ ?_
      · rw [map_add, map_mul, map_mul, map_natCast]
        exact I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_left _ hjx)
      · rw [map_add, map_mul, map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, zero_add, apply_monomial_eq_boundaryMonomialAt, hx,
          map_mul, map_mul]
        exact I.mul_mem_left _ (I.mul_mem_left _ (Ideal.subset_span (by simp)))
    · rw [hjc' _ _ hs, hτc' _ _ hs, map_mul, ← mul_sub]
      exact I.mul_mem_left _ (hii _)
    · have e : jc (a + b) - WittVector.teichmuller p (τc (a + b)) =
          (jc a - WittVector.teichmuller p (τc a)) + (jc b - WittVector.teichmuller p (τc b)) -
            (WittVector.teichmuller p (τc a + τc b) -
              (WittVector.teichmuller p (τc a) + WittVector.teichmuller p (τc b))) := by
        rw [map_add, map_add]; ring
      rw [e]
      exact I.sub_mem (I.add_mem ha hb) (hpI (teichmuller_add_sub_mem_span_p _ _))

theorem coe_prod_zpow_zero {M : Type*} [CommMonoid M] (c : Fin J → Mˣ) :
    ((∏ k, c k ^ (0 : Fin J → ℤ) k : Mˣ) : M) = 1 := by simp

theorem coe_prod_zpow_add {M : Type*} [CommMonoid M] (c : Fin J → Mˣ) (u v : Fin J → ℤ) :
    ((∏ k, c k ^ (u + v) k : Mˣ) : M) = ((∏ k, c k ^ u k : Mˣ) : M) * ((∏ k, c k ^ v k : Mˣ) : M) := by
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]; simp only [Pi.add_apply, zpow_add]

theorem exists_twist_of_isTiltPoint (V : PerfectCompleteValuation p O) {τ : S →+* O} (hτ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ) (g : Fin J → Oˣ) :
    ∃ τc : S →+* O, ∀ u s, s ∈ 𝒢.𝒜 u → τc s = ((∏ k, g k ^ u k : Oˣ) : O) * τ s := by
  haveI := V.complete _ hτ.1 hτ.2
  refine exists_gradedTwist_ringHom_of_isAdicComplete 𝒢 (Ideal.span {boundaryMonomialAt C τ}) τ (Ideal.span_le.2 ?_) _ (coe_prod_zpow_zero g) (coe_prod_zpow_add g)
  rintro _ (rfl | rfl)
  · show τ _ ∈ Ideal.span _
    rw [map_natCast, CharP.cast_eq_zero]; exact zero_mem _
  · show τ _ ∈ Ideal.span _
    rw [apply_monomial_eq_boundaryMonomialAt]; exact Ideal.mem_span_singleton_self _

theorem exists_twist_of_isLift (V : PerfectCompleteValuation p O) {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hj : IsLift V C j τ₀)
    (c : Fin J → (WittVector p O)ˣ) :
    ∃ jc : S →+* WittVector p O, ∀ u s, s ∈ 𝒢.𝒜 u →
      jc s = ((∏ k, c k ^ u k : (WittVector p O)ˣ) : WittVector p O) * j s := by
  haveI := TeichmullerAdicCompleteness.isAdicComplete_span_p_teichmuller V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V) _ hj.2.1 hj.2.2
  refine exists_gradedTwist_ringHom_of_isAdicComplete 𝒢 (Ideal.span ({(p : WittVector p O), WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i)} :
    Set (WittVector p O))) j (Ideal.span_le.2 ?_) _ (coe_prod_zpow_zero c) (coe_prod_zpow_add c)
  rintro _ (rfl | rfl)
  · show j _ ∈ Ideal.span _
    rw [map_natCast]; exact Ideal.subset_span (by simp)
  · show j _ ∈ Ideal.span _
    have : WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) ∣ j C.monomial := by
      simp only [StrictLogChart.monomial, map_prod, map_pow]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
      by_cases hi : i ∈ C.xs
      · obtain ⟨w, -, hw⟩ := hj.1 i hi
        exact pow_dvd_pow_of_dvd ⟨w, hw⟩ _
      · rw [C.α_zero i hi, pow_zero, pow_zero]
    obtain ⟨y, hy⟩ := this
    rw [hy]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.GradedTwistRingHom
