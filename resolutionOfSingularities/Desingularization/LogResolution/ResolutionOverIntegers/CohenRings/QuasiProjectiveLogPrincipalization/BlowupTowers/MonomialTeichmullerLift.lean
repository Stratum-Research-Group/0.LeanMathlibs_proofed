import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.VanishingCoordinateIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
namespace VanishingLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
variable {n : ℕ} {S : Type u} [CommRing S]

theorem exists_lift_monomial_eq_teichmuller_mul_unit (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ₀) (b : Fin n → ℕ) (hb : ∀ i, b i ≠ 0 → i ∈ C.xs) :
    ∃ W : WittVector p O, IsUnit W ∧
      j (∏ i, C.coord i ^ b i) = WittVector.teichmuller p (∏ i, τ₀ i ^ b i) * W := by
  classical
  have hw : ∀ i, ∃ w : WittVector p O, IsUnit w ∧
      (j (C.coord i)) ^ b i = (WittVector.teichmuller p (τ₀ i) * w) ^ b i := by
    intro i
    by_cases h0 : b i = 0
    · exact ⟨1, isUnit_one, by rw [h0, pow_zero, pow_zero]⟩
    · obtain ⟨w, hwu, hjw⟩ := hL.1 i (hb i h0)
      exact ⟨w, hwu, by rw [hjw]⟩
  choose w hwu hwe using hw
  refine ⟨∏ i, w i ^ b i, ⟨∏ i, (hwu i).unit ^ b i, by simp [Units.coe_prod]⟩, ?_⟩
  rw [map_prod]
  simp_rw [map_pow, hwe, mul_pow]
  rw [Finset.prod_mul_distrib, map_prod]
  simp_rw [map_pow]
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
variable {m : ℕ} {t : Fin m → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem mk_prod_coord_pow_eq_toQuotient (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (b : Fin c.n → ℕ) (hb : ∀ i, b i ≠ 0 → i ∈ c.C.xs) :
    Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (∏ i, c.C.coord i ^ b i) = c.fch.ι (∏ i, c.xA i ^ b i) := by
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h0 : b i = 0
  · simp [h0]
  · rw [map_pow, map_pow, c.hx i]

theorem mem_vanishingCoordinateIdeal_of_mem_vanishingLogCoordinateIdeal (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (j : c.S →+* WittVector p O) (τ : Fin c.n → O)
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C j τ) (a : c.A) (s : c.S)
    (hs : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) s = c.fch.ι a) (hx : s ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal Vp c.C τ) :
    a ∈ vanishingCoordinateIdeal Vp c τ := by
  classical
  set JA := vanishingCoordinateIdeal Vp c τ with hJA
  let T : Ideal (c.S ⧸ Ideal.span {c.C.definingEquation p}) :=
    { carrier := {z | ∃ r ∈ JA, ∃ y : c.S, z = c.fch.ι r + Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (c.C.monomial * y)}
      add_mem' := by
        rintro _ _ ⟨r, hr, y, rfl⟩ ⟨r', hr', y', rfl⟩
        exact ⟨r + r', JA.add_mem hr hr', y + y', by simp only [map_add, mul_add]; ring⟩
      zero_mem' := ⟨0, JA.zero_mem, 0, by simp⟩
      smul_mem' := by
        rintro w _ ⟨r, hr, y, rfl⟩
        obtain ⟨sw, rfl⟩ := Ideal.Quotient.mk_surjective w
        obtain ⟨r', y', h'⟩ := (c.fch.modπ 1).1 sw
        obtain ⟨sr, hsr⟩ := Ideal.Quotient.mk_surjective (c.fch.ι r)
        obtain ⟨sr', hsr'⟩ := Ideal.Quotient.mk_surjective (c.fch.ι r')
        refine ⟨r' * r, JA.mul_mem_left _ hr, sr' * y + y' * sr + y' * (c.C.monomial * y), ?_⟩
        have hw : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) sw = Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) sr' + Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (c.C.monomial ^ 1 * y') := by rw [hsr', ← h']; ring
        rw [smul_eq_mul, hw, show c.fch.ι (r' * r) = c.fch.ι r' * c.fch.ι r from map_mul _ _ _, ← hsr, ← hsr']
        simp only [map_add, map_mul, pow_one]
        ring }
  have hle : Ideal.map c.fch.ι JA ≤ T :=
    Ideal.map_le_iff_le_comap.2 (fun r hr => ⟨r, hr, 0, by simp⟩)
  have hxT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal Vp c.C τ ≤ Ideal.comap (Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p})) (Ideal.map c.fch.ι JA) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.vanishingLogCoordinateIdeal, Ideal.span_le]
    rintro x (rfl | ⟨i, hi, rfl⟩)
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      have h0 : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (c.C.definingEquation p) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      have h0 : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (p : c.S) =
          Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (c.C.monomial * c.C.g) := by
        rw [← sub_eq_zero, ← map_sub]; exact h0
      rw [h0, map_mul, mk_monomial_eq_toQuotient_prod]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (prod_coordinate_pow_mem_vanishingCoordinateIdeal Vp c j τ hL))
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      have hi' := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
      rw [← c.hx i]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  have h1 := hxT hx
  rw [Ideal.mem_comap, hs] at h1
  obtain ⟨r, hr, y, hy⟩ := hle h1
  have h2 : a - r ∈ Ideal.span {∏ i, c.xA i ^ c.C.α i} ^ 1 :=
    (c.fch.modπ 1).2 (a - r) ⟨y, by rw [map_sub, hy, pow_one]; ring⟩
  rw [pow_one] at h2
  have h3 : a - r ∈ JA :=
    (Ideal.span_le.2 (by rintro _ rfl; exact prod_coordinate_pow_mem_vanishingCoordinateIdeal Vp c j τ hL)) h2
  simpa using JA.add_mem h3 hr

theorem isUnitIn_of_not_v_constantCoeff_lt_one {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) P j τ) {R : Subalgebra Λ K}
    (hPR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) (hAR : ∀ x ∈ c.A, x ∈ R) (a : c.A) (s : c.S)
    (hs : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) s = c.fch.ι a)
    (h1 : ¬ Vp.v (WittVector.constantCoeff (j s)) < 1) : IsUnitIn R (a : K) := by
  by_contra hn
  have hlt := (hPR.2 _ (hAR _ a.2)).2.2 hn
  rw [seminorm_eq_untiltNorm_of_isChartLift hL a s hs] at hlt
  have hd := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C j τ hL.2.1
  exact h1 ((Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltNorm_lt_one_iff hd _).1 (by exact_mod_cast hlt))

theorem seminorm_prod_coordinate_pow_eq_of_isChartLift {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) P j τ) (b : Fin c.n → ℕ)
    (hb : ∀ i, b i ≠ 0 → i ∈ c.C.xs) :
    P.seminorm ((∏ i, c.xA i ^ b i : c.A) : K) = Vp.v (∏ i, τ i ^ b i) := by
  rw [seminorm_eq_untiltNorm_of_isChartLift hL _ _ (mk_prod_coord_pow_eq_toQuotient c b hb)]
  obtain ⟨W, hWu, hW⟩ := exists_lift_monomial_eq_teichmuller_mul_unit Vp c.C j τ hL.2.1 b hb
  have hd := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C j τ hL.2.1
  have UN := ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  rw [hW, UN.2.1, UN.1, UN.2.2.2.2.2.2.2.2.2.1 W hWu, mul_one]
end

end VanishingLogCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
