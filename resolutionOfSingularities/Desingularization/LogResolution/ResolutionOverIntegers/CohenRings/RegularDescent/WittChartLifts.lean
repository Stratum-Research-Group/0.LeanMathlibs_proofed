import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SharpSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace FormallyEtaleTargets

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem span_teichmuller_pair_pow_le (ξ : WittVector p O) (c : O) : ∀ m : ℕ,
    Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) ^ m ≤
      Ideal.span ({WittVector.teichmuller p (c ^ m), ξ} : Set (WittVector p O))
  | 0 => by
      rw [pow_zero, pow_zero, map_one, Ideal.one_eq_top, top_le_iff]
      exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  | m + 1 => by
      rw [pow_succ]
      refine Ideal.mul_le.2 fun x hx y hy => ?_
      have hx' := span_teichmuller_pair_pow_le ξ c m hx
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx'
      obtain ⟨a', b', rfl⟩ := Ideal.mem_span_pair.1 hy
      refine Ideal.mem_span_pair.2 ⟨a * a', a * WittVector.teichmuller p (c ^ m) * b' +
        b * (a' * WittVector.teichmuller p c + b' * ξ), ?_⟩
      rw [pow_succ, map_mul]; ring

theorem isAdicClosed_span_teichmuller_pair (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (ϖ₀ d : O) (h1 : V.v ϖ₀ < 1) :
    NilpotentLifting.IsAdicClosed (Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} : Set (WittVector p O)))
      (Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O))) := by
  obtain ⟨hTm, -, hadd, hmem, -, -, -, -, hval, -, hp1⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨c₀, hc₀⟩ := hval (p : WittVector p O)
  obtain ⟨c, hc1, hcp, hcϖ⟩ : ∃ c : O, V.v c < 1 ∧ untiltNorm V ξ (p : WittVector p O) ≤ V.v c ∧ V.v ϖ₀ ≤ V.v c := by
    rcases le_total (V.v ϖ₀) (V.v c₀) with h | h
    · exact ⟨c₀, by rw [← hc₀]; exact hp1, hc₀.le, h⟩
    · exact ⟨ϖ₀, h1, hc₀.le.trans h, le_rfl⟩
  have hJK : Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} : Set (WittVector p O)) ≤
      Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact (hmem _ _).1 hcp
    · exact (hmem _ _).1 (by rw [hTm]; exact hcϖ)
  refine le_antisymm (fun x hx => ?_) (le_iInf fun m => le_sup_left)
  rw [Submodule.mem_iInf] at hx
  apply (hmem x d).1
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have hpos : 0 < untiltNorm V ξ x := lt_of_le_of_lt bot_le hlt
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos hc1
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hx m)
  have hz' := span_teichmuller_pair_pow_le ξ c m (Ideal.pow_right_mono hJK m hz)
  have h1' := (hmem y d).2 hy
  have h2' := (hmem z (c ^ m)).2 hz'
  rw [map_pow] at h2'
  exact lt_irrefl _ (((hadd y z).trans (max_le_max h1' h2')).trans_lt (max_lt hlt hm))

theorem formalEtaleTarget_wittVector (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (ϖ₀ d : O) (h0 : ϖ₀ ≠ 0)
    (h1 : V.v ϖ₀ < 1)
    (hI : Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O)) ≤
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} : Set (WittVector p O))) :
    FormalEtaleTarget p (Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} : Set (WittVector p O)))
      (Ideal.span ({WittVector.teichmuller p d, ξ} : Set (WittVector p O))) :=
  ⟨Submodule.fg_span (Set.toFinite _), FormallyEtaleAdicLift.isAdicComplete_span_p_teichmuller V (wittIsAdicComplete V) ϖ₀ h0 h1,
    ⟨1, by rw [pow_one]; exact Ideal.subset_span (by simp)⟩, hI, isAdicClosed_span_teichmuller_pair V hξ ϖ₀ d h1⟩

theorem span_teichmuller_zero_pair_eq (ξ : WittVector p O) :
    Ideal.span ({WittVector.teichmuller p (0 : O), ξ} : Set (WittVector p O)) = Ideal.span {ξ} := by
  rw [WittVector.teichmuller_zero, Ideal.span_insert, Ideal.span_singleton_eq_bot.2 rfl, bot_sup_eq]

end FormallyEtaleTargets

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem chartLiftsUniquely (n : ℕ) (S : Type w) [CommRing S] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartLiftsUniquely.{u, w} (p := p) n S := by
  intro C D _ dd I hT φ η₀ hη₀
  obtain ⟨hfg, hcomp, hN, hI, hcl⟩ := hT
  have hbij := PBasisExpansionLifting.formallyEtaleAdicLifting.{u, w} p hp.out S n (fun i => C.τ (MvPolynomial.X i)) C.fpair D dd hfg hcomp hN
    I hI hcl
  have hpair : ∀ i, Ideal.Quotient.mk I (φ (MvPolynomial.X i)) = η₀ (C.τ (MvPolynomial.X i)) := fun i => by
    rw [← RingHom.comp_apply, ← hη₀, RingHom.comp_apply]
  obtain ⟨f, hf⟩ := hbij.2 ⟨(η₀, fun i => φ (MvPolynomial.X i)), hpair⟩
  have hf1 : (Ideal.Quotient.mk I).comp f = η₀ := congrArg (fun q => q.1.1) hf
  have hf2 : ∀ i, f (C.τ (MvPolynomial.X i)) = φ (MvPolynomial.X i) := fun i =>
    congrArg (fun q => q.1.2 i) hf
  have hτ : f.comp C.τ = φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((f.comp C.τ).comp MvPolynomial.C) (φ.comp MvPolynomial.C)) r
    · intro i; exact hf2 i
  refine ⟨f, ⟨hτ, hf1⟩, fun g hg => hbij.1 ?_⟩
  refine Subtype.ext (Prod.ext (hg.2.trans hf1.symm) (funext fun i => ?_))
  exact (RingHom.congr_fun hg.1 (MvPolynomial.X i)).trans (hf2 i).symm

end

section

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_common_divisor_valuation_lt_one (V : PerfectCompleteValuation p O) (a b : O) (ha : V.v a < 1) (hb : V.v b < 1) :
    ∃ ϖ₀ : O, ϖ₀ ≠ 0 ∧ V.v ϖ₀ < 1 ∧ ϖ₀ ∣ a ∧ ϖ₀ ∣ b := by
  have hhalf : (0 : NNReal) < max (V.v a) (max (V.v b) (1 / 2)) :=
    lt_max_of_lt_right (lt_max_of_lt_right (by norm_num))
  obtain ⟨ϖ₀, hϖ₀⟩ := V.exists_val _ hhalf (max_le (V.le_one a) (max_le (V.le_one b) (by norm_num)))
  refine ⟨ϖ₀, ?_, ?_, V.dvd_of_le a ϖ₀ (by rw [hϖ₀]; exact le_max_left _ _),
    V.dvd_of_le b ϖ₀ (by rw [hϖ₀]; exact le_max_of_le_right (le_max_left _ _))⟩
  · rintro rfl
    rw [map_zero] at hϖ₀
    exact absurd hϖ₀.symm (ne_of_gt hhalf)
  · rw [hϖ₀]; exact max_lt ha (max_lt hb (by norm_num))

theorem mem_span_p_teichmuller_of_eq_add_mul {ξ : WittVector p O} {a : O} {w : WittVector p O}
    (hξ : ξ = WittVector.teichmuller p a + (p : WittVector p O) * w) {ϖ₀ : O} (h : ϖ₀ ∣ a) :
    ξ ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} : Set (WittVector p O)) := by
  obtain ⟨c, rfl⟩ := h
  rw [hξ, map_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

theorem teichmuller_mem_span_p_teichmuller_of_dvd (ϖ₀ b : O) (h : ϖ₀ ∣ b) :
    WittVector.teichmuller p b ∈
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} : Set (WittVector p O)) := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

end

section

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets

theorem chartMapEqOfCongrTeichmuller (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : ChartMapEqOfCongrTeichmuller V n S := by
  intro C ξ η η' hξ ht hϖ
  obtain ⟨ϖ, hϖ1, hϖ⟩ := hϖ
  by_cases h0 : ϖ = 0
  · subst h0
    ext s
    have h := hϖ s
    rw [WittVector.teichmuller_zero, map_zero, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot,
      sub_eq_zero] at h
    exact h
  obtain ⟨a, w, ha, -, hξeq⟩ := id hξ
  obtain ⟨ϖ₀, hϖ₀0, hϖ₀1, hda, hdϖ⟩ := exists_common_divisor_valuation_lt_one V a ϖ ha hϖ1
  have hξJ := mem_span_p_teichmuller_of_eq_add_mul hξeq hda
  have hI0 : Ideal.span ({WittVector.teichmuller p (0 : O), ξ} : Set (WittVector p O)) ≤
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} : Set (WittVector p O)) := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [WittVector.teichmuller_zero]; exact Submodule.zero_mem _
    · exact hξJ
  have hI1 : Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) ≤
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} : Set (WittVector p O)) := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact teichmuller_mem_span_p_teichmuller_of_dvd ϖ₀ ϖ hdϖ
    · exact hξJ
  have T0 := formalEtaleTarget_wittVector V hξ ϖ₀ 0 hϖ₀0 hϖ₀1 hI0
  have T1 := formalEtaleTarget_wittVector V hξ ϖ₀ ϖ hϖ₀0 hϖ₀1 hI1
  rw [span_teichmuller_zero_pair_eq] at T0
  have hb0 := PBasisExpansionLifting.formallyEtaleAdicLifting.{u, w} p hp.out S n (fun i => C.τ (MvPolynomial.X i)) C.fpair _ _ T0.1 T0.2.1
    T0.2.2.1 _ T0.2.2.2.1 T0.2.2.2.2
  have hb1 := PBasisExpansionLifting.formallyEtaleAdicLifting.{u, w} p hp.out S n (fun i => C.τ (MvPolynomial.X i)) C.fpair _ _ T1.1 T1.2.1
    T1.2.2.1 _ T1.2.2.2.1 T1.2.2.2.2
  choose b hb using fun i => Ideal.Quotient.mk_surjective (η (C.coord i))
  obtain ⟨j, hj⟩ := hb0.2 ⟨(η, b), hb⟩
  obtain ⟨j', hj'⟩ := hb0.2 ⟨(η', b), fun i => (hb i).trans (ht i)⟩
  have hj1 : (Ideal.Quotient.mk (Ideal.span {ξ})).comp j = η := congrArg (fun q => q.1.1) hj
  have hj2 : ∀ i, j (C.τ (MvPolynomial.X i)) = b i := fun i => congrArg (fun q => q.1.2 i) hj
  have hj1' : (Ideal.Quotient.mk (Ideal.span {ξ})).comp j' = η' := congrArg (fun q => q.1.1) hj'
  have hj2' : ∀ i, j' (C.τ (MvPolynomial.X i)) = b i := fun i => congrArg (fun q => q.1.2 i) hj'
  have hdiff : ∀ s, j s - j' s ∈ Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) := by
    intro s
    have h := hϖ s
    rw [← hj1, ← hj1', RingHom.comp_apply, RingHom.comp_apply, ← map_sub, Ideal.mem_span_singleton'] at h
    obtain ⟨q, hq⟩ := h
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hq
    obtain ⟨e, he⟩ := hq
    exact Ideal.mem_span_pair.2 ⟨r, -e, by linear_combination -he⟩
  have hjj : j = j' := hb1.1 (Subtype.ext (Prod.ext (RingHom.ext fun s => Ideal.Quotient.eq.2 (hdiff s))
    (funext fun i => (hj2 i).trans (hj2' i).symm)))
  rw [← hj1, ← hj1', hjj]

theorem liftEquationIsDistinguished (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : LiftEquationIsDistinguished V n S := by
  intro C j τ₀ hL
  have hW : ∀ i, ∃ W : WittVector p O, IsUnit W ∧
      j (C.coord i) ^ C.α i = WittVector.teichmuller p (τ₀ i ^ C.α i) * W := by
    intro i
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hL.1 i hi
      exact ⟨w ^ C.α i, hw.pow _, by rw [he, mul_pow, map_pow]⟩
    · exact ⟨1, isUnit_one, by rw [C.α_zero i hi, pow_zero, pow_zero, map_one, mul_one]⟩
  choose W _ he using hW
  have hprod : j C.monomial = WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) * ∏ i, W i := by
    rw [StrictLogChart.monomial, map_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow, he]
  rw [StrictLogChart.definingEquation, map_sub, map_mul, map_natCast, hprod, mul_assoc]
  exact isDistinguishedSubTeichmuller V _ _ hL.2.2

theorem existsLiftOfPoint (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : ExistsLiftOfPoint V n S := by
  intro hAC C ξ η hξ hFF hx hπ
  have hon := sharpSurjectiveOfAlgClosed_of_wittIsAdicComplete V (ChartDistanceProperties.untiltNormIsValuation V) (wittIsAdicComplete V) (ChartDistanceProperties.untiltNormalForm V) hAC
  obtain ⟨a, w, ha, -, hξeq⟩ := id hξ
  obtain ⟨ϖ₀, hϖ₀0, hϖ₀1, hda, -⟩ := exists_common_divisor_valuation_lt_one V a a ha ha
  have hξJ := mem_span_p_teichmuller_of_eq_add_mul hξeq hda
  have hI0 : Ideal.span ({WittVector.teichmuller p (0 : O), ξ} : Set (WittVector p O)) ≤
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} : Set (WittVector p O)) := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [WittVector.teichmuller_zero]; exact Submodule.zero_mem _
    · exact hξJ
  have T0 := formalEtaleTarget_wittVector V hξ ϖ₀ 0 hϖ₀0 hϖ₀1 hI0
  rw [span_teichmuller_zero_pair_eq] at T0
  have hb0 := PBasisExpansionLifting.formallyEtaleAdicLifting.{u, w} p hp.out S n (fun i => C.τ (MvPolynomial.X i)) C.fpair _ _ T0.1 T0.2.1
    T0.2.2.1 _ T0.2.2.2.1 T0.2.2.2.2
  have hτ : ∀ i, ∃ c : O, Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p c) = η (C.coord i) := by
    intro i
    obtain ⟨x, hx'⟩ := Ideal.Quotient.mk_surjective (η (C.coord i))
    obtain ⟨c, hc⟩ := hon ξ hξ x
    exact ⟨c, by rw [← hx']; exact (Ideal.Quotient.eq.2 hc).symm⟩
  choose τ₀ hτ₀ using hτ
  obtain ⟨j, hj⟩ := hb0.2 ⟨(η, fun i => WittVector.teichmuller p (τ₀ i)), hτ₀⟩
  have hj1 : (Ideal.Quotient.mk (Ideal.span {ξ})).comp j = η := congrArg (fun q => q.1.1) hj
  have hjt : ∀ i, j (C.coord i) = WittVector.teichmuller p (τ₀ i) := fun i => congrArg (fun q => q.1.2 i) hj
  have hjη : ∀ s, Ideal.Quotient.mk (Ideal.span {ξ}) (j s) = η s := fun s => RingHom.congr_fun hj1 s
  have hτne : ∀ i ∈ C.xs, τ₀ i ≠ 0 := by
    intro i hi h0
    apply hx i hi
    rw [← hτ₀ i, h0, WittVector.teichmuller_zero, map_zero]
  have hprod : j (∏ i, C.coord i ^ C.α i) = WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) := by
    simp only [map_prod, map_pow, hjt]
  have hvne : V.v (∏ i, τ₀ i ^ C.α i) ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [map_pow]
    by_cases hi : i ∈ C.xs
    · exact pow_ne_zero _ fun h => hτne i hi (V.eq_zero _ h)
    · rw [C.α_zero i hi, pow_zero]; exact one_ne_zero
  have hN' := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have hv : V.v (∏ i, τ₀ i ^ C.α i) < 1 := by
    rw [← hN'.1, ← hprod]
    have : untiltRingNorm V ξ (η (∏ i, C.coord i ^ C.α i)) = untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) := by
      unfold untiltRingNorm
      apply hN'.2.2.2.2.2.2.1
      rw [← Ideal.Quotient.eq, Function.surjInv_eq (f := Ideal.Quotient.mk (Ideal.span {ξ})), hjη]
    rw [← this]; exact hπ
  have hLift : IsLift V C j τ₀ :=
    ⟨fun i _ => ⟨1, isUnit_one, by rw [hjt, mul_one]⟩, fun h => hvne (by rw [h, map_zero]), hv⟩
  have hdist := liftEquationIsDistinguished V n S C j τ₀ hLift
  have hmem : j (C.definingEquation p) ∈ Ideal.span {ξ} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hjη, hFF]
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hmem
  have hunit := isUnitOfDistinguishedDvd V ξ (j (C.definingEquation p)) e hξ hdist (by rw [← he, mul_comm])
  refine ⟨j, τ₀, hLift, hjη, ?_⟩
  rw [← he, mul_comm, Ideal.span_singleton_mul_right_unit hunit]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
