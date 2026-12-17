import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ChartLiftComposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.UnitsModuloDistinguishedIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace DoubleChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.exists_lift_monomial_eq_teichmuller_mul_unit {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O)
    (τ₀ : Fin n → O) (hL1 : ∀ i ∈ C.xs, ∃ w : WittVector p O, IsUnit w ∧
      j (C.coord i) = WittVector.teichmuller p (τ₀ i) * w) :
    ∃ w : WittVector p O, IsUnit w ∧ j C.monomial = WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) * w := by
  classical
  have hW : ∀ i, ∃ w : WittVector p O, IsUnit w ∧
      j (C.coord i) ^ C.α i = WittVector.teichmuller p (τ₀ i) ^ C.α i * w := by
    intro i
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, hjw⟩ := hL1 i hi
      exact ⟨w ^ C.α i, hw.pow _, by rw [hjw, mul_pow]⟩
    · exact ⟨1, isUnit_one, by rw [C.α_zero i hi, pow_zero, pow_zero, one_mul]⟩
  choose W hWu hWe using hW
  refine ⟨∏ i, W i, Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
    (fun i _ => hWu i), ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, hWe i, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.mem_span_pow_pair_of_mem_span_pair_pow {R : Type*} [CommRing R] (x ξ : R) (M : ℕ) {y : R} (hy : y ∈ Ideal.span {x, ξ} ^ M) :
    y ∈ Ideal.span {x ^ M, ξ} := by
  have hmap : Ideal.map (Ideal.Quotient.mk (Ideal.span {ξ})) (Ideal.span {x, ξ}) ≤
      Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) x} := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with hz | hz
    · rw [hz]; exact Ideal.subset_span (Set.mem_singleton _)
    · rw [Set.mem_singleton_iff] at hz
      rw [hz, SetLike.mem_coe, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))]
      exact Ideal.zero_mem _
  have h1 : Ideal.Quotient.mk (Ideal.span {ξ}) y ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) x ^ M} := by
    rw [← Ideal.span_singleton_pow]
    have h2 : Ideal.Quotient.mk (Ideal.span {ξ}) y ∈ Ideal.map (Ideal.Quotient.mk (Ideal.span {ξ}))
        (Ideal.span {x, ξ} ^ M) := Ideal.mem_map_of_mem _ hy
    rw [Ideal.map_pow] at h2
    exact Ideal.pow_right_mono hmap M h2
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
  obtain ⟨z', rfl⟩ := Ideal.Quotient.mk_surjective z
  have h3 : y - x ^ M * z' ∈ Ideal.span {ξ} := by
    rw [← Ideal.Quotient.eq, map_mul, map_pow, mul_comm]; exact hz.symm
  have e : y = x ^ M * z' + (y - x ^ M * z') := by ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _))) h3)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.mem_span_of_forall_mem_span_teichmuller_pow (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {c : O} (hc : V.v c < 1)
    (x : WittVector p O) (hx : ∀ M : ℕ, x ∈ Ideal.span {WittVector.teichmuller p (c ^ (M + 1)), ξ}) :
    x ∈ Ideal.span {ξ} := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have hle := hN.2.2.2.1
  rw [← hN.2.2.2.2.1]
  by_contra hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hne) hc
  have h1 := (hle x (c ^ (n + 1))).2 (hx n)
  rw [map_pow] at h1
  have h2 : V.v c ^ (n + 1) ≤ V.v c ^ n :=
    pow_le_pow_of_le_one (by positivity) (V.le_one c) (Nat.le_succ n)
  exact lt_irrefl _ (lt_of_le_of_lt (h1.trans h2) hn)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.isUnit_lift_of_untiltPoint_centered (V : PerfectCompleteValuation p O) (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (loc : D.S →+* D'.S) (h : D.S)
    (hle : D.R ≤ D'.R) (hu : IsUnit (loc h)) (e : D.C.xs ≃ D'.C.xs)
    (he : ∀ i : D.C.xs, loc (D.C.coord i.1) = D'.C.coord (e i).1 ∧ D.C.α i.1 = D'.C.α (e i).1)
    (hι : ∀ (x : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι x →
      D'.ι (Subalgebra.inclusion hle x) = Ideal.Quotient.mk _ (loc s))
    (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O) (hle2 : D'.R ≤ P.R)
    (hη : ∀ (x : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι x →
      P.η ⟨(x : K), hle2 (hle x.2)⟩ = algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j s)))
    (hηπ : P.η ⟨((D'.πR : D'.R) : K), hle2 D'.πR.2⟩ =
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j D.C.monomial)))
    (hval : ∀ x : D'.R, ∃ b : WittVector p O,
      P.η ⟨(x : K), hle2 x.2⟩ = algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ b))
    (hsmall : V.v (WittVector.constantCoeff (j D.C.monomial)) < 1) : IsUnit (j h) := by
  obtain ⟨η₂, hη₂⟩ : ∃ η₂ : D'.R →+* UntiltField V P.ξ, ∀ x, η₂ x = P.η ⟨(x : K), hle2 x.2⟩ :=
    ⟨P.η.comp (Subalgebra.inclusion hle2).toRingHom, fun x => rfl⟩
  obtain ⟨x₀, y₀, hx₀⟩ := (D.modπ 1).1 h
  set s₀ := h - D.C.monomial ^ 1 * y₀ with hs₀def
  have hs₀ : Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) s₀ = D.ι x₀ := by
    rw [hs₀def, map_sub, ← hx₀]; ring
  set u₀ := loc s₀ with hu₀def
  have hι₀ : D'.ι (Subalgebra.inclusion hle x₀) = Ideal.Quotient.mk _ u₀ := hι x₀ s₀ hs₀
  have hlu₀ : u₀ = loc h + D'.C.monomial * (-loc y₀) := by
    rw [hu₀def, hs₀def, map_sub, map_mul, map_pow, map_monomial D D' loc e he]; ring
  have huu : IsUnit u₀ := by rw [hlu₀]; exact isUnit_add_monomial_mul D'.C hu _
  obtain ⟨v', hv'⟩ := huu.exists_right_inv
  obtain ⟨y', yy, hy'⟩ := (D'.modπ 1).1 v'
  have hιy : D'.ι y' = Ideal.Quotient.mk _ v' - Ideal.Quotient.mk _ (D'.C.monomial ^ 1 * yy) := by
    rw [← hy']; ring
  have h1 : Ideal.Quotient.mk (Ideal.span {D'.C.definingEquation p}) u₀ * Ideal.Quotient.mk _ v' = 1 := by
    rw [← map_mul, hv', map_one]
  obtain ⟨z, hz⟩ := (D'.modπ 1).2 (Subalgebra.inclusion hle x₀ * y' - 1) ⟨-(u₀ * yy), by
    rw [map_sub, map_mul, map_one, hι₀, hιy]
    simp only [map_mul, map_neg, map_pow]
    linear_combination h1⟩
  obtain ⟨by', hby⟩ := hval y'
  obtain ⟨bz, hbz⟩ := hval z
  have hx₀η : P.η ⟨((Subalgebra.inclusion hle x₀ : D'.R) : K), hle2 (Subalgebra.inclusion hle x₀).2⟩ =
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j s₀)) := hη x₀ s₀ hs₀
  have hE := congrArg η₂ hz
  simp only [map_sub, map_mul, map_one, map_pow] at hE
  rw [hη₂, hη₂, hη₂, hη₂, hx₀η, hby, hbz, hηπ] at hE
  have hE2 : Ideal.Quotient.mk (Ideal.span {P.ξ}) (j s₀ * by' - 1 - j D.C.monomial ^ 1 * bz) = 0 := by
    apply IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ)
    rw [map_zero]; simp only [map_sub, map_mul, map_one, map_pow]; rw [hE]; ring
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hE2
  obtain ⟨d, hd⟩ := hE2
  have hcc := congrArg WittVector.constantCoeff hd
  simp only [map_sub, map_mul, map_one, map_pow] at hcc
  have hsm : V.v (WittVector.constantCoeff (j D.C.monomial) ^ 1 * WittVector.constantCoeff bz +
      WittVector.constantCoeff d * WittVector.constantCoeff P.ξ) < 1 :=
    Valuation.map_add_lt V.v (by rw [pow_one, mul_comm]; exact v_mul_lt_one_of_lt_one V _ hsmall)
      (v_mul_lt_one_of_lt_one V _ (v_constantCoeff_lt_one_of_isDistinguished V P.dist))
  have hprod : V.v (WittVector.constantCoeff (j s₀) * WittVector.constantCoeff by') = 1 := by
    have e3 : WittVector.constantCoeff (j s₀) * WittVector.constantCoeff by' = 1 +
        (WittVector.constantCoeff (j D.C.monomial) ^ 1 * WittVector.constantCoeff bz +
          WittVector.constantCoeff d * WittVector.constantCoeff P.ξ) := by linear_combination -hcc
    rw [e3]; exact v_add_eq_one_of_lt_one V (map_one _) hsm
  have hs₀u : V.v (WittVector.constantCoeff (j s₀)) = 1 := v_eq_one_of_v_mul_eq_one V hprod
  rw [isUnit_iff_v_constantCoeff_eq_one V]
  have e2 : j h = j s₀ + j D.C.monomial ^ 1 * j y₀ := by rw [hs₀def, map_sub, map_mul, map_pow]; ring
  rw [e2, map_add, map_mul, map_pow]
  exact v_add_eq_one_of_lt_one V hs₀u (by rw [pow_one, mul_comm]; exact v_mul_lt_one_of_lt_one V _ hsmall)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.eval_eq_mk_lift_of_localization (V : PerfectCompleteValuation p O) (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (loc : D.S →+* D'.S) (h : D.S)
    (hle : D.R ≤ D'.R)
    (hdense : ∀ (M : ℕ) (s : D'.S), ∃ (a : D.S) (k : ℕ), s * loc h ^ k - loc a ∈ D'.C.completionIdeal ^ M)
    (e : D.C.xs ≃ D'.C.xs)
    (he : ∀ i : D.C.xs, loc (D.C.coord i.1) = D'.C.coord (e i).1 ∧ D.C.α i.1 = D'.C.α (e i).1)
    (hι : ∀ (x : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι x →
      D'.ι (Subalgebra.inclusion hle x) = Ideal.Quotient.mk _ (loc s))
    (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O) (j' : D'.S →+* WittVector p O)
    (hj's : ∀ s, j' (loc s) = j s)
    (J : Ideal (WittVector p O)) (hj'J : ∀ (N : ℕ) (s' : D'.S), s' ∈ D'.C.completionIdeal ^ N → j' s' ∈ J ^ N)
    (hjxJ : j D.C.monomial ∈ J) (hjh : IsUnit (j h)) (hsmall : V.v (WittVector.constantCoeff (j D.C.monomial)) < 1)
    (hle2 : D'.R ≤ P.R)
    (hη : ∀ (x : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι x →
      P.η ⟨(x : K), hle2 (hle x.2)⟩ = algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j s)))
    (hηπ : P.η ⟨((D'.πR : D'.R) : K), hle2 D'.πR.2⟩ =
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j D.C.monomial)))
    (hval : ∀ x : D'.R, ∃ b : WittVector p O,
      P.η ⟨(x : K), hle2 x.2⟩ = algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ b))
    (c : O) (hcv : V.v c < 1) (hJc : J ≤ Ideal.span {WittVector.teichmuller p c, P.ξ})
    (x' : D'.R) (s' : D'.S) (hs' : Ideal.Quotient.mk _ s' = D'.ι x') :
    P.η ⟨(x' : K), hle2 x'.2⟩ = algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j' s')) := by
  obtain ⟨η₂, hη₂⟩ : ∃ η₂ : D'.R →+* UntiltField V P.ξ, ∀ x, η₂ x = P.η ⟨(x : K), hle2 x.2⟩ :=
    ⟨P.η.comp (Subalgebra.inclusion hle2).toRingHom, fun x => rfl⟩
  obtain ⟨bx, hbx⟩ := hval x'
  have hmem : j' s' - bx ∈ Ideal.span {P.ξ} := by
    apply mem_span_of_forall_mem_span_teichmuller_pow V P.dist hcv
    intro M
    have hsub : ∀ y, y ∈ J ^ (M + 1) ⊔ Ideal.span {P.ξ} →
        y ∈ Ideal.span {WittVector.teichmuller p (c ^ (M + 1)), P.ξ} := by
      intro y hy
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
      refine Ideal.add_mem _ ?_ (Ideal.span_mono
        (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hy₂)
      have := mem_span_pow_pair_of_mem_span_pair_pow (WittVector.teichmuller p c) P.ξ (M + 1) (Ideal.pow_right_mono hJc (M + 1) hy₁)
      rwa [← map_pow] at this
    apply hsub
    obtain ⟨a, k, hak⟩ := hdense (M + 1) s'
    obtain ⟨x₁, y₁, hx₁⟩ := (D.modπ (M + 1)).1 a
    obtain ⟨x₀, y₀, hx₀⟩ := (D.modπ (M + 1)).1 h
    set s₀ := h - D.C.monomial ^ (M + 1) * y₀ with hs₀def
    set s₁ := a - D.C.monomial ^ (M + 1) * y₁ with hs₁def
    have hs₀ : Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) s₀ = D.ι x₀ := by
      rw [hs₀def, map_sub, ← hx₀]; ring
    have hs₁ : Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) s₁ = D.ι x₁ := by
      rw [hs₁def, map_sub, ← hx₁]; ring
    have hls₀ : loc s₀ = loc h - D'.C.monomial ^ (M + 1) * loc y₀ := by
      rw [hs₀def, map_sub, map_mul, map_pow, map_monomial D D' loc e he]
    have hls₁ : loc s₁ = loc a - D'.C.monomial ^ (M + 1) * loc y₁ := by
      rw [hs₁def, map_sub, map_mul, map_pow, map_monomial D D' loc e he]
    obtain ⟨y₃, hy₃⟩ := exists_sub_monomial_pow_mul_mem_of_mem_completionIdeal_pow D'.C (Ideal.span {D'.C.definingEquation p}) D'.C.g
      (Ideal.subset_span (Set.mem_singleton_iff.2 rfl)) (M + 1) _ hak
    obtain ⟨g₂, hg₂⟩ := sub_dvd_pow_sub_pow (loc s₀) (loc h) k
    obtain ⟨z, hz⟩ := (D'.modπ (M + 1)).2
      (x' * Subalgebra.inclusion hle x₀ ^ k - Subalgebra.inclusion hle x₁)
      ⟨y₃ + s' * (-(loc y₀) * g₂) + loc y₁, by
        rw [map_sub, map_mul, map_pow, ← hs', hι x₀ s₀ hs₀, hι x₁ s₁ hs₁, ← map_pow, ← map_mul,
          ← map_sub, Ideal.Quotient.eq]
        have key : s' * loc s₀ ^ k - loc s₁ - D'.C.monomial ^ (M + 1) * (y₃ + s' * (-(loc y₀) * g₂) + loc y₁) =
            (s' * loc h ^ k - loc a) - D'.C.monomial ^ (M + 1) * y₃ := by
          linear_combination s' * hg₂ + s' * g₂ * hls₀ - hls₁
        rw [key]; exact hy₃⟩
    obtain ⟨bz, hbz⟩ := hval z
    have hx₀η : P.η ⟨((Subalgebra.inclusion hle x₀ : D'.R) : K), hle2 (Subalgebra.inclusion hle x₀).2⟩ =
        algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j s₀)) := hη x₀ s₀ hs₀
    have hx₁η : P.η ⟨((Subalgebra.inclusion hle x₁ : D'.R) : K), hle2 (Subalgebra.inclusion hle x₁).2⟩ =
        algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j s₁)) := hη x₁ s₁ hs₁
    have hE := congrArg η₂ hz
    simp only [map_sub, map_mul, map_pow] at hE
    rw [hη₂, hη₂, hη₂, hη₂, hη₂, hbx, hx₀η, hx₁η, hηπ, hbz] at hE
    have hξmem : bx * j s₀ ^ k - j s₁ - j D.C.monomial ^ (M + 1) * bz ∈ Ideal.span {P.ξ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ)
      rw [map_zero]; simp only [map_sub, map_mul, map_pow]; rw [hE]; ring
    have hjs₀ : IsUnit (j s₀) := by
      rw [isUnit_iff_v_constantCoeff_eq_one V]
      have e2 : j s₀ = j h + j D.C.monomial ^ (M + 1) * (-(j y₀)) := by
        rw [hs₀def, map_sub, map_mul, map_pow]; ring
      rw [e2, map_add, map_mul, map_pow, map_neg]
      refine v_add_eq_one_of_lt_one V ((isUnit_iff_v_constantCoeff_eq_one V _).1 hjh) ?_
      rw [show ∀ x y : O, x ^ (M + 1) * y = (x ^ M * y) * x from fun x y => by ring]
      exact v_mul_lt_one_of_lt_one V _ hsmall
    obtain ⟨iv, hiv⟩ := (hjs₀.pow k).exists_right_inv
    have e1 : j' s' - bx = ((j' s' * (j s₀ ^ k - j h ^ k) + j' (s' * loc h ^ k - loc a) + (j a - j s₁) -
        j D.C.monomial ^ (M + 1) * bz) - (bx * j s₀ ^ k - j s₁ - j D.C.monomial ^ (M + 1) * bz)) * iv := by
      rw [map_sub j', map_mul j', map_pow j', hj's, hj's]
      linear_combination (-(j' s' - bx)) * hiv
    rw [e1]
    refine Ideal.mul_mem_right _ _ (Ideal.sub_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right hξmem))
    refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ (hj'J _ _ hak)) ?_)
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hjxJ _))
    · obtain ⟨g₃, hg₃⟩ := sub_dvd_pow_sub_pow (j s₀) (j h) k
      rw [hg₃]
      refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ ?_)
      have e4 : j s₀ - j h = -(j D.C.monomial ^ (M + 1) * j y₀) := by
        rw [hs₀def, map_sub, map_mul, map_pow]; ring
      rw [e4]; exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hjxJ _))
    · have e5 : j a - j s₁ = j D.C.monomial ^ (M + 1) * j y₁ := by
        rw [hs₁def, map_sub, map_mul, map_pow]; ring
      rw [e5]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hjxJ _)
  rw [hbx, Ideal.Quotient.eq.2 hmem]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.exists_isChartLift_comp_eq (V : PerfectCompleteValuation p O) (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (loc : D.S →+* D'.S) (h : D.S)
    (hle : D.R ≤ D'.R) (hu : IsUnit (loc h))
    (hdense : ∀ (M : ℕ) (s : D'.S), ∃ (a : D.S) (k : ℕ), s * loc h ^ k - loc a ∈ D'.C.completionIdeal ^ M)
    (hstrict : ∀ (M : ℕ) (a : D.S), loc a ∈ D'.C.completionIdeal ^ M → ∃ k : ℕ, h ^ k * a ∈ D.C.completionIdeal ^ M)
    (hFF : loc (D.C.definingEquation p) = D'.C.definingEquation p) (hπR : ((D'.πR : D'.R) : K) = ((D.πR : D.R) : K))
    (e : D.C.xs ≃ D'.C.xs)
    (he : ∀ i : D.C.xs, loc (D.C.coord i.1) = D'.C.coord (e i).1 ∧ D.C.α i.1 = D'.C.α (e i).1)
    (hι : ∀ (x : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι x →
      D'.ι (Subalgebra.inclusion hle x) = Ideal.Quotient.mk _ (loc s))
    (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O) (hj : D.IsChartLift V P j)
    (hc : ∀ x : D'.R, ∃ hx : (x : K) ∈ P.R,
      P.η ⟨(x : K), hx⟩ ∈ Set.range (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ))) :
    ∃ j', D'.IsChartLift V P j' ∧ j'.comp loc = j := by
  obtain ⟨hR, ⟨τ₀, hL1, hL2, hLift3⟩, hD, hsp, hη⟩ := hj
  obtain ⟨wx, hwx, hjx⟩ := exists_lift_monomial_eq_teichmuller_mul_unit D.C j τ₀ hL1
  have hT0 : WittVector.constantCoeff (WittVector.teichmuller p (∏ i, τ₀ i ^ D.C.α i)) =
      ∏ i, τ₀ i ^ D.C.α i := by
    rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  have hsmall : V.v (WittVector.constantCoeff (j D.C.monomial)) < 1 := by
    rw [hjx, map_mul, hT0, mul_comm]; exact v_mul_lt_one_of_lt_one V _ hLift3
  have hJ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.isAdicComplete_span_p_teichmuller V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V) _ hL2 hLift3
  have hjxJ : j D.C.monomial ∈ Ideal.span ({(p : WittVector p O),
      WittVector.teichmuller p (∏ i, τ₀ i ^ D.C.α i)} : Set (WittVector p O)) := by
    rw [hjx]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hgI : ∀ x ∈ D.C.completionIdeal, j x ∈ Ideal.span ({(p : WittVector p O),
      WittVector.teichmuller p (∏ i, τ₀ i ^ D.C.α i)} : Set (WittVector p O)) := by
    intro x hx
    have hmap : Ideal.map j D.C.completionIdeal ≤ Ideal.span ({(p : WittVector p O),
        WittVector.teichmuller p (∏ i, τ₀ i ^ D.C.α i)} : Set (WittVector p O)) := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.completionIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      rcases hy with rfl | rfl
      · rw [SetLike.mem_coe, map_natCast]; exact Ideal.subset_span (Set.mem_insert _ _)
      · exact hjxJ
    exact hmap (Ideal.mem_map_of_mem j hx)
  have hle2 : D'.R ≤ P.R := fun x hx => (hc ⟨x, hx⟩).1
  have hval : ∀ x : D'.R, ∃ b : WittVector p O,
      P.η ⟨(x : K), hle2 x.2⟩ = algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ b) := by
    intro x
    obtain ⟨_, b, hb⟩ := hc x
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨b', hb.symm⟩
  have hη' : ∀ (x : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι x →
      P.η ⟨(x : K), hle2 (hle x.2)⟩ = algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j s)) :=
    fun x s hs => hη x s hs
  have hηπ : P.η ⟨((D'.πR : D'.R) : K), hle2 D'.πR.2⟩ =
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j D.C.monomial)) := by
    have hsub : (⟨((D'.πR : D'.R) : K), hle2 D'.πR.2⟩ : P.R) = ⟨((D.πR : D.R) : K), hR D.πR⟩ :=
      Subtype.ext hπR
    rw [hsub]; exact hη D.πR D.C.monomial D.hπ.symm
  have hjh := isUnit_lift_of_untiltPoint_centered V D D' loc h hle hu e he hι P j hle2 hη' hηπ hval hsmall
  obtain ⟨j', hj'c, hj'J⟩ := AdicExtension.exists_ringHom_comp_eq_of_isAdicComplete loc h D.C.completionIdeal D'.C.completionIdeal j _ hdense hstrict hgI hjh hJ
  have hj's : ∀ s, j' (loc s) = j s := fun s => by rw [← RingHom.comp_apply, hj'c]
  obtain ⟨aξ, wξ, haξ, hwξ, hξ⟩ := P.dist
  obtain ⟨c, hcv, hca, hcϖ⟩ : ∃ c : O, V.v c < 1 ∧ c ∣ aξ ∧ c ∣ ∏ i, τ₀ i ^ D.C.α i := by
    rcases le_total (V.v aξ) (V.v (∏ i, τ₀ i ^ D.C.α i)) with h' | h'
    · exact ⟨_, hLift3, V.dvd_of_le _ _ h', dvd_rfl⟩
    · exact ⟨aξ, haξ, dvd_rfl, V.dvd_of_le _ _ h'⟩
  have hJc : Ideal.span ({(p : WittVector p O),
      WittVector.teichmuller p (∏ i, τ₀ i ^ D.C.α i)} : Set (WittVector p O)) ≤
      Ideal.span {WittVector.teichmuller p c, P.ξ} := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · obtain ⟨d₁, hd₁⟩ := hca
      obtain ⟨wi, hwi⟩ := hwξ.exists_left_inv
      have hTd : WittVector.teichmuller p aξ =
          WittVector.teichmuller p c * WittVector.teichmuller p d₁ := by rw [hd₁, map_mul]
      have e6 : (p : WittVector p O) =
          WittVector.teichmuller p c * (-(wi * WittVector.teichmuller p d₁)) + wi * P.ξ := by
        linear_combination (-wi) * hξ - wi * hTd - (p : WittVector p O) * hwi
      rw [SetLike.mem_coe, e6]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · obtain ⟨d₂, hd₂⟩ := hcϖ
      rw [SetLike.mem_coe, hd₂, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  have hprod : (∏ i, (fun i => if hi : i ∈ D'.C.xs then τ₀ (e.symm ⟨i, hi⟩).1 else 1) i ^ D'.C.α i) =
      ∏ i, τ₀ i ^ D.C.α i :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedQuotientUnits.prod_pow_eq_of_equiv _ _ _ _ D'.C.α_zero D.C.α_zero e.symm _ _
      (fun i => ⟨by simp [i.2], by rw [(he (e.symm i)).2, Equiv.apply_symm_apply]⟩)
  refine ⟨j', ⟨fun x => (hc x).1, ?_, by rw [← hFF, hj's]; exact hD, by rw [← hFF, hj's]; exact hsp,
    fun x' s' hs' => eval_eq_mk_lift_of_localization V D D' loc h hle hdense e he hι P j j' hj's _ hj'J hjxJ hjh hsmall hle2
      hη' hηπ hval c hcv hJc x' s' hs'⟩, hj'c⟩
  refine ⟨fun i => if hi : i ∈ D'.C.xs then τ₀ (e.symm ⟨i, hi⟩).1 else 1, ?_, by rw [hprod]; exact hL2,
    by rw [hprod]; exact hLift3⟩
  intro i hi
  obtain ⟨w, hw, hw'⟩ := hL1 (e.symm ⟨i, hi⟩).1 (e.symm ⟨i, hi⟩).2
  refine ⟨w, hw, ?_⟩
  have ht := (he (e.symm ⟨i, hi⟩)).1
  rw [Equiv.apply_symm_apply] at ht
  rw [← ht, hj's, hw']; simp only [dif_pos hi]

end DoubleChartLocalization
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
