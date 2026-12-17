import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.HomogeneousComponents
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.AdicCompletedAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ZeroSectionRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.AwayReducedModMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.LiftToFractionField
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

section
variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S SB : Type u} [CommRing S] [CommRing SB] {C : StrictLogChart p n S}
  {CB : StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ} {S₁ : Type u} [CommRing S₁] (G₀ : NaturalPolydiscAlgebra p B N S₁) (g₀ : S₁)

noncomputable def toFractionRingAway [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))] :
    S₁ →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) :=
  (algebraMap _ _).comp ((algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))).comp
    (Ideal.Quotient.mk (Ideal.span {G₀.FFn})))

variable [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]

theorem toFractionRingAway_apply (x : S₁) : toFractionRingAway G₀ g₀ x = algebraMap _ _ (algebraMap _
    (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) x)) := rfl

theorem toFractionRingAway_eq_zero_iff (x : S₁) : toFractionRingAway G₀ g₀ x = 0 ↔ ∃ m : ℕ, g₀ ^ m * x ∈ Ideal.span {G₀.FFn} := by
  rw [toFractionRingAway_apply, IsFractionRing.to_map_eq_zero_iff,
    IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]
  constructor
  · rintro ⟨⟨_, m, rfl⟩, hm⟩
    refine ⟨m, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_mul, map_pow]; exact hm
  · rintro ⟨m, hm⟩
    refine ⟨⟨_, m, rfl⟩, ?_⟩
    have := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rwa [map_mul, map_pow] at this

theorem zeroSectionModMonomial_eq_zero_of_toFractionRingAway_eq_zero (hg : ZeroSection.zeroSectionModMonomial G₀ g₀ = 1) (x : S₁) (hx : toFractionRingAway G₀ g₀ x = 0) : ZeroSection.zeroSectionModMonomial G₀ x = 0 := by
  obtain ⟨m, hm⟩ := (toFractionRingAway_eq_zero_iff G₀ g₀ x).mp hx
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hm
  have := congrArg (ZeroSection.zeroSectionModMonomial G₀) ha
  rwa [map_mul, map_mul, ZeroSection.zeroSectionModMonomial_naturalEquation, mul_zero, map_pow, hg, one_pow, one_mul, eq_comm] at this

end

section
variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S SB : Type u} [CommRing S] [CommRing SB] {C : StrictLogChart p n S}
  {CB : StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ} {S₁ : Type u} [CommRing S₁] (G₀ : NaturalPolydiscAlgebra p B N S₁) (g₀ : S₁)
  [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]

def HasPowDenominator (g : S₁) (X : FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) : Prop :=
  ∃ z : S₁, ∃ n : ℕ, X * toFractionRingAway G₀ g₀ g ^ n = toFractionRingAway G₀ g₀ z

variable {G₀ g₀}

theorem HasPowDenominator.mul_right {g : S₁} {X} (h : HasPowDenominator G₀ g₀ g X) (f : S₁) : HasPowDenominator G₀ g₀ (g * f) X := by
  obtain ⟨z, n, h⟩ := h
  exact ⟨z * f ^ n, n, by rw [map_mul, mul_pow, ← mul_assoc, h, map_mul, map_pow]⟩

theorem HasPowDenominator.add {g : S₁} {X Y} (hX : HasPowDenominator G₀ g₀ g X) (hY : HasPowDenominator G₀ g₀ g Y) : HasPowDenominator G₀ g₀ g (X + Y) := by
  obtain ⟨z, n, hz⟩ := hX
  obtain ⟨z', n', hz'⟩ := hY
  refine ⟨z * g ^ n' + z' * g ^ n, n + n', ?_⟩
  simp only [map_add, map_mul, map_pow, pow_add, ← hz, ← hz']; ring

theorem HasPowDenominator.mul {g : S₁} {X Y} (hX : HasPowDenominator G₀ g₀ g X) (hY : HasPowDenominator G₀ g₀ g Y) : HasPowDenominator G₀ g₀ g (X * Y) := by
  obtain ⟨z, n, hz⟩ := hX
  obtain ⟨z', n', hz'⟩ := hY
  refine ⟨z * z', n + n', ?_⟩
  simp only [map_mul, pow_add, ← hz, ← hz']; ring

theorem HasPowDenominator.toFractionRingAway (g z : S₁) : HasPowDenominator G₀ g₀ g (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback.toFractionRingAway G₀ g₀ z) := ⟨z, 0, by simp⟩

theorem exists_mul_toFractionRingAway_eq_of_mul_eq (hg : ZeroSection.zeroSectionModMonomial G₀ g₀ = 1) (X : FractionRing
    (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
    (x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) (h : X * algebraMap _ _ y = algebraMap _ _ x) :
    ∃ w z : S₁, X * toFractionRingAway G₀ g₀ w = toFractionRingAway G₀ g₀ z ∧ ZeroSection.zeroSectionModMonomial G₀ w = ZeroSection.zeroSectionAway G₀ g₀ hg y ∧
      ZeroSection.zeroSectionModMonomial G₀ z = ZeroSection.zeroSectionAway G₀ g₀ hg x := by
  obtain ⟨k, y₀, hy⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀) y
  obtain ⟨k', x₀, hx⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀) x
  obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective y₀
  obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective x₀
  have hy' : toFractionRingAway G₀ g₀ y₁ = algebraMap _ _ y * toFractionRingAway G₀ g₀ g₀ ^ k := by
    rw [toFractionRingAway_apply, ← hy, map_mul, map_pow]; rfl
  have hx' : toFractionRingAway G₀ g₀ x₁ = algebraMap _ _ x * toFractionRingAway G₀ g₀ g₀ ^ k' := by
    rw [toFractionRingAway_apply, ← hx, map_mul, map_pow]; rfl
  have ey : ZeroSection.zeroSectionModMonomial G₀ y₁ = ZeroSection.zeroSectionAway G₀ g₀ hg y := by
    rw [← ZeroSection.zeroSectionAway_algebraMap_mk G₀ g₀ hg, ← hy, map_mul, map_pow, ZeroSection.zeroSectionAway_algebraMap_mk, hg, one_pow, mul_one]
  have ex : ZeroSection.zeroSectionModMonomial G₀ x₁ = ZeroSection.zeroSectionAway G₀ g₀ hg x := by
    rw [← ZeroSection.zeroSectionAway_algebraMap_mk G₀ g₀ hg, ← hx, map_mul, map_pow, ZeroSection.zeroSectionAway_algebraMap_mk, hg, one_pow, mul_one]
  refine ⟨y₁ * g₀ ^ k', x₁ * g₀ ^ k, ?_, ?_, ?_⟩
  · rw [map_mul, map_mul, map_pow, map_pow, hy', hx', ← h]; ring
  · rw [map_mul, map_pow, hg, one_pow, mul_one, ey]
  · rw [map_mul, map_pow, hg, one_pow, mul_one, ex]

end

section
variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S SB : Type u} [CommRing S] [CommRing SB] {C : StrictLogChart p n S}
  {CB : StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ} {S₁ : Type u} [CommRing S₁] (G₀ : NaturalPolydiscAlgebra p B N S₁) (g₀ : S₁)
  [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))] (g : S₁) (hgι : toFractionRingAway G₀ g₀ g ≠ 0)

noncomputable def awayLiftToFractionRing : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g) →+*
    FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)) :=
  IsLocalization.Away.lift (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g)
    (g := (algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))).comp
      (algebraMap (S₁ ⧸ Ideal.span {G₀.FFn}) (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))))
    (by exact Ne.isUnit hgι)

theorem awayLiftToFractionRing_algebraMap_mk (z : S₁) : awayLiftToFractionRing G₀ g₀ g hgι (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) z)) =
    toFractionRingAway G₀ g₀ z :=
  IsLocalization.Away.lift_eq _ _ _

theorem awayLiftToFractionRing_injective (hdiv : ∃ f, g = g₀ * f) : Function.Injective (awayLiftToFractionRing G₀ g₀ g hgι) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨m, a₀, han⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g) a
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a₀
  have h1 : toFractionRingAway G₀ g₀ z = 0 := by rw [← awayLiftToFractionRing_algebraMap_mk G₀ g₀ g hgι, ← han, map_mul, ha, zero_mul]
  obtain ⟨k, hk⟩ := (toFractionRingAway_eq_zero_iff G₀ g₀ z).mp h1
  obtain ⟨f, hf⟩ := hdiv
  have h2 : algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g))
      (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) z) = 0 := by
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g))]
    refine ⟨⟨_, k, rfl⟩, ?_⟩
    show Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g ^ k * Ideal.Quotient.mk (Ideal.span {G₀.FFn}) z = 0
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, hf, mul_pow, mul_comm (g₀ ^ k), mul_assoc]
    exact Ideal.mul_mem_left _ _ hk
  rw [h2] at han
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away
    (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g)).pow m
  exact hu.mul_left_eq_zero.mp han

theorem exists_awayLiftToFractionRing_eq {X : FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))} {z : S₁}
    {m : ℕ} (h : X * toFractionRingAway G₀ g₀ g ^ m = toFractionRingAway G₀ g₀ z) :
    ∃ a, awayLiftToFractionRing G₀ g₀ g hgι a = X ∧ a * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g) ^ m =
      algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) z) := by
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away
    (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g)).pow m
  obtain ⟨w, hw⟩ : ∃ w, w * algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g))
      (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g) ^ m = 1 := ⟨_, hu.val_inv_mul⟩
  have ha : algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) z) * w * algebraMap _
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g)) (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g) ^ m =
      algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) z) := by rw [mul_assoc, hw, mul_one]
  refine ⟨_, ?_, ha⟩
  apply mul_right_cancel₀ (pow_ne_zero m hgι)
  have := congrArg (awayLiftToFractionRing G₀ g₀ g hgι) ha
  rw [map_mul, map_pow, awayLiftToFractionRing_algebraMap_mk, awayLiftToFractionRing_algebraMap_mk] at this
  rw [h, this]

end

section
variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S SB : Type u} [CommRing S] [CommRing SB] {C : StrictLogChart p n S}
  {CB : StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ} {S₁ : Type u} [CommRing S₁] (G : NaturalPolydiscAlgebra p B N S₁)

theorem exists_naturalEquation_eq_sub_monomial_mul : ∃ g', G.FFn = (p : S₁) - G.ι₁ C.monomial * g' := by
  have : Ideal.span (Set.range fun i => G.ι₁ (∏ k, C.coord k ^ C.α k) * G.ι₁ (baseMonomialPow p B N) * G.bv i) ≤ Ideal.span {G.ι₁ C.monomial} :=
    Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (this G.hFFmod)
  refine ⟨G.ι₁ C.g - c, ?_⟩
  rw [StrictLogChart.definingEquation, map_sub, map_mul, map_natCast] at hc
  linear_combination -hc

theorem adicIdeal_eq_span_monomial : adicIdeal p G = Ideal.span {Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ C.monomial)} := by
  obtain ⟨g', hg⟩ := exists_naturalEquation_eq_sub_monomial_mul G
  have h0 : Ideal.Quotient.mk (Ideal.span {G.FFn}) G.FFn = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [adicIdeal, Ideal.span_insert, sup_eq_right, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
  refine ⟨Ideal.Quotient.mk _ g', ?_⟩
  replace h0 := (congrArg (Ideal.Quotient.mk (Ideal.span {G.FFn})) hg).symm.trans h0
  rw [map_sub, map_mul, map_natCast, sub_eq_zero] at h0
  rw [h0, mul_comm]

theorem isDomain_quotient_naturalEquation (hN : 1 ≤ N) (hd : ∀ i ∈ C.xs, IsDomain (S ⧸ Ideal.span {(p : S), C.coord i}))
    (hne : Ideal.span (insert (p : S) (C.coord '' C.xs)) ≠ ⊤) : IsDomain (S₁ ⧸ Ideal.span {G.FFn}) := by
  obtain ⟨g', hg⟩ := exists_naturalEquation_eq_sub_monomial_mul G
  let C₁ : StrictLogChart p (n + nB) S₁ := { ZeroSectionRegularity.extendedChart p G with g := g' }
  have ht : ∀ i, C₁.coord (Fin.castAdd nB i) = G.ι₁ (C.coord i) := fun i => by simp [C₁, StrictLogChart.coord, ZeroSectionRegularity.extendedChart]
  have hx : C₁.monomial = G.ι₁ C.monomial := by
    simp [C₁, StrictLogChart.monomial, StrictLogChart.coord, ZeroSectionRegularity.extendedChart, Fin.prod_univ_add, map_prod]
  have hF : C₁.definingEquation p = G.FFn := by rw [StrictLogChart.definingEquation, hx, hg]
  rw [← hF]
  refine isDomain_quotient_definingEquation C₁ (fun i hi => ?_) fun h => hne ?_
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    have := hd j hj
    have hxj : C.monomial ∈ Ideal.span {(p : S), C.coord j} :=
      Ideal.mem_of_dvd _ ((dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (C.α_pos j hj))).trans
        (Finset.dvd_prod_of_mem (fun k => C.coord k ^ C.α k) (Finset.mem_univ j))) (Ideal.subset_span (by simp))
    have hle : Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k} ≤ Ideal.span {(p : S), C.coord j} := Ideal.span_le.2 (by
      rintro _ (rfl | rfl); exacts [Ideal.subset_span (by simp), hxj])
    let Ψ := (MvPolynomial.map (Ideal.Quotient.factor hle)).comp (ZeroSection.toReducedPoly G hN)
    have hΨ : ∀ y, Ψ (MvPolynomial.eval₂Hom G.ι₁ G.bv y) = MvPolynomial.map (Ideal.Quotient.mk _) y := fun y => by
      have : Ψ.comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) = MvPolynomial.map (Ideal.Quotient.mk _) :=
        MvPolynomial.ringHom_ext (fun s => by simp [Ψ, ZeroSection.toReducedPoly_chartMap]) fun i => by simp [Ψ, ZeroSection.φ_polydiscVar]
      exact DFunLike.congr_fun this y
    have hJ : (Ideal.span {(p : S), C.coord j}).map G.ι₁ = Ideal.span {(p : S₁), G.ι₁ (C.coord j)} := by
      rw [Ideal.map_span, Set.image_pair, map_natCast]
    have hk : RingHom.ker Ψ = Ideal.span {(p : S₁), G.ι₁ (C.coord j)} := by
      have h1 : Ideal.span {(p : S₁), G.ι₁ (C.coord j)} ≤ RingHom.ker Ψ := by
        rw [← hJ, Ideal.map_le_iff_le_comap]
        intro s hs
        have := hΨ (MvPolynomial.C s)
        rw [MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.2 hs, map_zero] at this
        exact this
      refine le_antisymm (fun z hz => ?_) h1
      obtain ⟨y, hy⟩ := G.c3 1 z
      have hcc : z - MvPolynomial.eval₂Hom G.ι₁ G.bv y ∈ Ideal.span {(p : S₁), G.ι₁ (C.coord j)} := by
        rw [pow_one] at hy
        refine (Ideal.span_le.2 ?_ : Ideal.span {(p : S₁), G.ι₁ C.monomial} ≤ _) hy
        rintro _ (rfl | rfl)
        exacts [Ideal.subset_span (by simp), hJ ▸ Ideal.mem_map_of_mem _ hxj]
      have h2 := h1 hcc
      rw [RingHom.mem_ker, map_sub, hΨ, RingHom.mem_ker.1 hz, zero_sub, neg_eq_zero] at h2
      have h3 : MvPolynomial.eval₂Hom G.ι₁ G.bv y ∈ Ideal.span {(p : S₁), G.ι₁ (C.coord j)} := by
        rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq, ← hJ]
        refine Ideal.sum_mem _ fun d _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
        have := congrArg (MvPolynomial.coeff d) h2
        rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem] at this
      simpa using add_mem hcc h3
    have hp : (Ideal.span {(p : S₁), G.ι₁ (C.coord j)}).IsPrime := hk ▸ RingHom.ker_isPrime Ψ
    rw [show C₁.coord (Fin.castAddEmb nB j) = G.ι₁ (C.coord j) from ht j]
    exact (Ideal.Quotient.isDomain_iff_prime _).2 hp
  · rw [Ideal.eq_top_iff_one] at h ⊢
    have := Ideal.mem_map_of_mem (ZeroSection.zeroSection G) h
    rw [map_one, Ideal.map_span] at this
    refine Ideal.span_mono ?_ this
    rintro _ ⟨_, rfl | ⟨i, hi, rfl⟩, rfl⟩
    · exact Or.inl (map_natCast _ _)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      exact Or.inr ⟨j, hj, by rw [show C₁.coord (Fin.castAddEmb nB j) = G.ι₁ (C.coord j) from ht j, ZeroSection.zeroSection_chartMap]⟩

theorem mem_span_of_zeroSectionModMonomial_eq_zero {z : S₁} (hz : ZeroSection.zeroSectionModMonomial G z = 0) : z ∈ Ideal.span (insert (G.ι₁ (C.definingEquation p)) (Set.range G.bv)) := by
  set J := Ideal.span (insert (G.ι₁ (C.definingEquation p)) (Set.range G.bv))
  have := G.noeth
  have hH : IsHausdorff (Ideal.span {(p : S₁), G.ι₁ C.monomial}) (S₁ ⧸ J) :=
    IsHausdorff.of_le_jacobson _ _ G.complete.le_jacobson
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hz)
  refine Ideal.Quotient.eq_zero_iff_mem.1 (IsHausdorff.haus hH _ fun M => ?_)
  obtain ⟨y, hy⟩ := G.c3 M z
  have h1 : MvPolynomial.eval₂Hom G.ι₁ G.bv y - G.ι₁ (MvPolynomial.constantCoeff y) ∈ J := by
    have : (Ideal.Quotient.mk J).comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) =
        ((Ideal.Quotient.mk J).comp G.ι₁).comp MvPolynomial.constantCoeff :=
      MvPolynomial.ringHom_ext (fun s => by simp) fun i => by
        have : G.bv i ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
        simpa using Ideal.Quotient.eq_zero_iff_mem.2 this
    exact Ideal.Quotient.eq.1 (DFunLike.congr_fun this y)
  have h2 : G.ι₁ (ZeroSection.zeroSection G z) - G.ι₁ (MvPolynomial.constantCoeff y) ∈ Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ M := by
    have := Ideal.mem_map_of_mem G.ι₁ (Ideal.Quotient.eq.1 ((ZeroSection.mk_zeroSection G M z).trans (ZeroSection.zeroSectionMod_eq_of_sub_mem_pow G M z y hy)))
    rwa [Ideal.map_pow, Ideal.map_span, Set.image_pair, map_natCast, map_sub] at this
  have h3 : G.ι₁ (ZeroSection.zeroSection G z) ∈ J := by
    rw [← hc, map_mul]; exact J.mul_mem_left _ (Ideal.subset_span (Or.inl rfl))
  have e : Ideal.Quotient.mk J z = (z - MvPolynomial.eval₂Hom G.ι₁ G.bv y -
      (G.ι₁ (ZeroSection.zeroSection G z) - G.ι₁ (MvPolynomial.constantCoeff y))) • (1 : S₁ ⧸ J) := by
    rw [← Algebra.algebraMap_eq_smul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
    convert add_mem h1 h3 using 1; ring
  rw [SModEq.zero, e]
  exact Submodule.smul_mem_smul (sub_mem hy h2) trivial
end

theorem exists_weight_zero_denominator_eq_one {R L Q : Type*} [CommRing R] [Field L] [CommRing Q] {l : ℕ} {𝒜 : (Fin l → ℤ) → AddSubgroup R}
    [SetLike.GradedMonoid 𝒜] (K : HomogeneousComponents 𝒜) {ι : R →+* L} (hker : ∀ x, ι x = 0 → ∀ c, ι (K.cp c x) = 0) (e : R →+* Q)
    (he : Function.Surjective e) (hkere : ∀ x, e x = 0 → e (K.cp 0 x) = 0) {d} {x : L} (hx : IsHomogeneousFraction 𝒜 ι d x)
    (hreg : ∀ (u : Ideal Q) [u.IsPrime], ∃ w z : R, e w ∉ u ∧ x * ι w = ι z) :
    ∃ f ∈ 𝒜 0, e f = 1 ∧ ∃ z, x * ι f = ι z := by
  obtain ⟨w, z, n, hw, h⟩ := exists_denominator_eq_one_of_forall_prime (ι := ι) (g₀ := 1) e he (x := x) fun u _ => by
    obtain ⟨w, z, h1, h2⟩ := hreg u
    exact ⟨w, z, 0, h1, by simpa using h2⟩
  refine ⟨K.cp 0 w, K.mem _ _, ?_, _, mul_component_zero_eq_component_of_mul_eq K hker hx (by simpa using h)⟩
  have h1 := hkere (w - 1) (by rw [map_sub, hw, map_one, sub_self])
  rwa [K.sub, K.same 0 1 SetLike.GradedOne.one_mem, map_sub, map_one, sub_eq_zero] at h1
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.AwayPullback
