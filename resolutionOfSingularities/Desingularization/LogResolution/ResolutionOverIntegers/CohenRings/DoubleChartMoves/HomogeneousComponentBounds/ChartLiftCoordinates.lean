import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.PulledCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem constantCoeff_teichmuller (a : O) : WittVector.constantCoeff (WittVector.teichmuller p a) = a := by
  rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

theorem v_constantCoeff_lt_one_of_mem_span (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x : WittVector p O}
    (hx : x ∈ Ideal.span {ξ}) :
    V.v (WittVector.constantCoeff x) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  have h2 : WittVector.constantCoeff (p : WittVector p O) = 0 := by
    rw [map_natCast, CharP.cast_eq_zero]
  have h3 : WittVector.constantCoeff (y * (WittVector.teichmuller p a + (p : WittVector p O) * w)) =
      WittVector.constantCoeff y * a := by
    rw [map_mul, map_add, map_mul, constantCoeff_teichmuller, h2, zero_mul, add_zero]
  rw [h3, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) ha

theorem v_eq_one_of_mul_eq_one (V : PerfectCompleteValuation p O) {a b : O} (h : V.v a * V.v b = 1) : V.v a = 1 := by
  refine le_antisymm (V.le_one _) ?_
  by_contra hc
  exact absurd h (ne_of_lt (mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (not_le.1 hc) (V.le_one _)))

theorem v_eq_one_of_isUnit (V : PerfectCompleteValuation p O) {a : O} (ha : IsUnit a) : V.v a = 1 := by
  obtain ⟨u, rfl⟩ := ha
  have h := congrArg V.v u.mul_inv
  rw [map_mul, map_one] at h
  exact v_eq_one_of_mul_eq_one V h

theorem isUnit_of_v_constantCoeff_eq_one (V : PerfectCompleteValuation p O) (y : WittVector p O) (h : V.v (WittVector.constantCoeff y) = 1) :
    IsUnit y := by
  have hc : IsUnit (y.coeff 0) := by
    apply isUnit_of_dvd_one
    apply V.dvd_of_le
    rw [← WittVector.constantCoeff_apply, h, map_one]
  obtain ⟨u, hu⟩ := hc
  exact (WittVector.mkUnit hu.symm).isUnit

theorem isUnit_of_isUnit_mk_span (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x : WittVector p O}
    (hx : IsUnit (Ideal.Quotient.mk (Ideal.span {ξ}) x)) : IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : WittVector p O ⧸ Ideal.span {ξ})
  have hm : x * y - 1 ∈ Ideal.span {ξ} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hy, ← hu, Units.mul_inv, map_one, sub_self]
  have hlt := v_constantCoeff_lt_one_of_mem_span V hξ hm
  have h1 : V.v (WittVector.constantCoeff (x * y)) = 1 := by
    have : WittVector.constantCoeff (x * y) = 1 + WittVector.constantCoeff (x * y - 1) := by
      rw [map_sub, map_one]; ring
    rw [this, V.v.map_add_eq_of_lt_left (by rwa [map_one]), map_one]
  rw [map_mul, map_mul] at h1
  exact isUnit_of_v_constantCoeff_eq_one V x (v_eq_one_of_mul_eq_one V h1)

theorem v_eq_one_of_eq_teichmuller_mul (V : PerfectCompleteValuation p O) {x w : WittVector p O} {τ : O} (hx : IsUnit x) (hw : IsUnit w)
    (h : x = WittVector.teichmuller p τ * w) :
    V.v τ = 1 := by
  have hT : IsUnit (WittVector.teichmuller p τ) := by
    have : WittVector.teichmuller p τ = x * ↑(hw.unit⁻¹) := by
      rw [h, mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [this]; exact hx.mul (hw.unit⁻¹).isUnit
  have := hT.map (WittVector.constantCoeff : WittVector p O →+* O)
  rw [constantCoeff_teichmuller] at this
  exact v_eq_one_of_isUnit V this

theorem exists_ringHom_lift_of_mk_eq_coord (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ)
    (η : S →+* WittVector p O ⧸ Ideal.span {ξ}) (a : Fin n → WittVector p O)
    (ha : ∀ l, Ideal.Quotient.mk _ (a l) = η (C.coord l)) :
    ∃ jz : S →+* WittVector p O, (∀ l, jz (C.coord l) = a l) ∧ ∀ s, Ideal.Quotient.mk _ (jz s) = η s := by
  obtain ⟨a₀, w, ha₀, -, hξeq⟩ := id hξ
  obtain ⟨ϖ₀, h0, h1, hda, -⟩ := exists_common_divisor_valuation_lt_one V a₀ a₀ ha₀ ha₀
  have T0 := FormallyEtaleTargets.formalEtaleTarget_wittVector V hξ ϖ₀ 0 h0 h1 (by
    rw [FormallyEtaleTargets.span_teichmuller_zero_pair_eq, Ideal.span_le, Set.singleton_subset_iff]; exact mem_span_p_teichmuller_of_eq_add_mul hξeq hda)
  rw [FormallyEtaleTargets.span_teichmuller_zero_pair_eq] at T0
  obtain ⟨j, hj, hjt⟩ := formalEtaleLiftExists p S n _ C.fpair (WittVector p O) _ _ T0 η a ha
  exact ⟨j, hjt, fun s => RingHom.congr_fun hj s⟩

theorem untiltNorm_sub_mul_inv_div_le_max (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : IsDistinguished V ξ) (X X' l l' : WittVector p O)
    (hl : IsUnit l) (hl' : IsUnit l') :
    untiltNorm V ξ (X' * (hl'.unit⁻¹ : (WittVector p O)ˣ) - X * (hl.unit⁻¹ : (WittVector p O)ˣ)) /
        untiltNorm V ξ (X * (hl.unit⁻¹ : (WittVector p O)ˣ)) ≤
      max (untiltNorm V ξ (X' - X) / untiltNorm V ξ X) (untiltNorm V ξ (l' - l)) := by
  obtain ⟨-, hmul, hadd, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  set u : WittVector p O := ((hl.unit⁻¹ : (WittVector p O)ˣ) : WittVector p O) with hu
  set u' : WittVector p O := ((hl'.unit⁻¹ : (WittVector p O)ˣ) : WittVector p O) with hu'
  have h1 : u * l = 1 := hl.val_inv_mul
  have h2 : u' * l' = 1 := hl'.val_inv_mul
  have huN : untiltNorm V ξ u = 1 := hunit _ (Units.isUnit _)
  have hu'N : untiltNorm V ξ u' = 1 := hunit _ (Units.isUnit _)
  have key : X' * u' - X * u = u * u' * ((X' - X) * l + X * (l - l')) := by
    linear_combination (-(X' * u')) * h1 + (X * u) * h2
  have hneg : untiltNorm V ξ (l - l') = untiltNorm V ξ (l' - l) := by
    rw [show l - l' = (-1) * (l' - l) by ring, hmul, hunit _ isUnit_one.neg, one_mul]
  have hnum : untiltNorm V ξ (X' * u' - X * u) ≤
      max (untiltNorm V ξ (X' - X)) (untiltNorm V ξ X * untiltNorm V ξ (l' - l)) := by
    rw [key, hmul, hmul, huN, hu'N, one_mul, one_mul]
    refine (hadd _ _).trans (max_le_max ?_ ?_)
    · rw [hmul, hunit _ hl, mul_one]
    · rw [hmul, hneg]
  have hden : untiltNorm V ξ (X * u) = untiltNorm V ξ X := by rw [hmul, huN, mul_one]
  rw [hden]
  rcases eq_or_ne (untiltNorm V ξ X) 0 with h0 | h0
  · rw [h0, div_zero]; exact zero_le
  · have hpos : 0 < untiltNorm V ξ X := pos_iff_ne_zero.2 h0
    rw [div_le_iff₀ hpos, max_mul_of_nonneg _ _ zero_le, div_mul_cancel₀ _ h0, mul_comm (untiltNorm V ξ (l' - l))]
    exact hnum

variable {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [CommRing kb]
  [Field Kb] [Algebra kb Kb] {m : ℕ} {t : Fin m → Λ}

theorem map_definingEquation_mem_span_untiltGenerator {V : PerfectCompleteValuation p O} {D : DoubleChart p Λ Kh kb Kb} {P : UntiltPoint V Λ Kh t} {j : D.S →+* WittVector p O}
    (hP : D.IsChartLift V P j) : j (D.C.definingEquation p) ∈ Ideal.span {P.ξ} := by
  obtain ⟨-, -, -, hsp, -⟩ := hP
  rw [← hsp]; exact Ideal.subset_span rfl

theorem mk_apply_eq_of_mk_definingEquation_eq {V : PerfectCompleteValuation p O} {D : DoubleChart p Λ Kh kb Kb} {P : UntiltPoint V Λ Kh t} {j : D.S →+* WittVector p O}
    (hP : D.IsChartLift V P j) {s s' : D.S}
    (h : Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) s = Ideal.Quotient.mk _ s') :
    Ideal.Quotient.mk (Ideal.span {P.ξ}) (j s) = Ideal.Quotient.mk _ (j s') := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  rw [Ideal.Quotient.eq, ← map_sub, ← hr, map_mul]; exact Ideal.mul_mem_left _ _ (map_definingEquation_mem_span_untiltGenerator hP)

theorem isUnit_apply_of_isUnit_mk_definingEquation {V : PerfectCompleteValuation p O} {D : DoubleChart p Λ Kh kb Kb} {P : UntiltPoint V Λ Kh t} {j : D.S →+* WittVector p O}
    (hP : D.IsChartLift V P j) {s : D.S} (hs : IsUnit (Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) s)) :
    IsUnit (j s) := by
  obtain ⟨y, hy⟩ := hs.exists_right_inv
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have := mk_apply_eq_of_mk_definingEquation_eq hP (s := s * y) (s' := 1) (by rw [map_mul, hy, map_one])
  rw [map_mul, map_mul, map_one, map_one] at this
  exact isUnit_of_isUnit_mk_span V P.dist (IsUnit.of_mul_eq_one _ this)

variable {π : IdealSheaf Λ K} {U : PointSpace Λ K}

structure ProductIndexData (c : ZariskiChart p π U) (ι : K →ₐ[Λ] Kh) (D : DoubleChart p Λ Kh kb Kb) where
  hA : ∀ a ∈ c.A, ι a ∈ D.R
  Φ : c.S →+* D.S
  hΦ : ∀ (a : c.A) (x : D.R) (s₀ : c.S), (x : Kh) = ι (a : K) → c.fch.ι a = Ideal.Quotient.mk _ s₀ →
    D.ι x = Ideal.Quotient.mk _ (Φ s₀)
  J : Finset (Fin c.n)
  hJ : J ⊆ c.C.xs
  m1 : Fin c.n → Fin D.n
  m2 : Fin c.n → Fin D.n
  ho : ∀ l ∉ J, Φ (c.C.coord l) = D.C.coord (m1 l)
  hu : ∀ l ∈ c.C.xs, l ∉ J → IsUnit (Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) (D.C.coord (m1 l)))
  hX : ∀ l ∈ J, m1 l ∈ D.C.xs
  hlam : ∀ l ∈ J, IsUnit (Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) (D.C.coord (m2 l)))
  hXlam : ∀ l ∈ J, Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) (Φ (c.C.coord l) * D.C.coord (m2 l)) =
    Ideal.Quotient.mk _ (D.C.coord (m1 l))
  hrest : ∀ m ∈ D.C.xs, (∃ l ∈ J, m1 l = m) ∨ IsUnit (Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) (D.C.coord m))

variable {c : ZariskiChart p π U} {ι : K →ₐ[Λ] Kh} {D : DoubleChart p Λ Kh kb Kb}

noncomputable def pulledCoord (ix : ProductIndexData c ι D) (j : D.S →+* WittVector p O) (l : Fin c.n) : WittVector p O :=
  if l ∈ ix.J then j (D.C.coord (ix.m1 l)) * Ring.inverse (j (D.C.coord (ix.m2 l))) else j (D.C.coord (ix.m1 l))

theorem mk_pulledCoord {V : PerfectCompleteValuation p O} (ix : ProductIndexData c ι D) {P : UntiltPoint V Λ Kh t} {j : D.S →+* WittVector p O}
    (hP : D.IsChartLift V P j)
    (l : Fin c.n) :
    Ideal.Quotient.mk (Ideal.span {P.ξ}) (pulledCoord ix j l) = Ideal.Quotient.mk _ (j (ix.Φ (c.C.coord l))) := by
  unfold pulledCoord
  split_ifs with hl
  · have hu := isUnit_apply_of_isUnit_mk_definingEquation hP (ix.hlam l hl)
    rw [map_mul, ← mk_apply_eq_of_mk_definingEquation_eq hP (ix.hXlam l hl), ← map_mul, map_mul j, mul_assoc,
      Ring.mul_inverse_cancel _ hu, mul_one]
  · rw [ix.ho l hl]

noncomputable def tiltCoord (ix : ProductIndexData c ι D) (τD : Fin D.n → O) (l : Fin c.n) : O :=
  if l ∈ ix.J then τD (ix.m1 l) else 1

theorem prod_tiltCoord_pow_exponent_ne_zero (V : PerfectCompleteValuation p O) (ix : ProductIndexData c ι D) {j : D.S →+* WittVector p O} {τD : Fin D.n → O}
    (hτD : IsLift V D.C j τD) : (∏ l, tiltCoord ix τD l ^ c.C.α l) ≠ 0 := by
  have hv : ∀ l, V.v (tiltCoord ix τD l) ≠ 0 := fun l => by
    unfold tiltCoord
    split_ifs with hJ
    · intro h0; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.logCoord_ne_zero_of_isLift V D.C hτD (ix.hX l hJ) (V.eq_zero _ h0)
    · rw [map_one]; exact one_ne_zero
  intro h0
  have := congrArg V.v h0
  rw [map_prod, map_zero] at this
  obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.1 this
  rw [map_pow] at hl
  exact hv l (pow_eq_zero_iff'.1 hl).1

theorem v_prod_tiltCoord_pow_exponent_lt_one (V : PerfectCompleteValuation p O) (ix : ProductIndexData c ι D) {P : UntiltPoint V Λ Kh t} {j : D.S →+* WittVector p O}
    (hP : D.IsChartLift V P j)
    {τD : Fin D.n → O} (hτD : IsLift V D.C j τD) : V.v (∏ l, tiltCoord ix τD l ^ c.C.α l) < 1 := by
  have hD1 := hτD.2.2
  have hex : ∃ l ∈ ix.J, V.v (τD (ix.m1 l)) < 1 := by
    by_contra hno
    have hall : ∀ m, V.v (τD m ^ D.C.α m) = 1 := fun m => by
      by_cases hm : m ∈ D.C.xs
      · rcases ix.hrest m hm with ⟨l, hl, rfl⟩ | hu
        · have : ¬ V.v (τD (ix.m1 l)) < 1 := fun h => hno ⟨l, hl, h⟩
          rw [map_pow, le_antisymm (V.le_one _) (not_lt.1 this), one_pow]
        · obtain ⟨w, hw, hwe⟩ := hτD.1 m hm
          rw [map_pow, v_eq_one_of_eq_teichmuller_mul V (isUnit_apply_of_isUnit_mk_definingEquation hP hu) hw hwe, one_pow]
      · rw [D.C.α_zero m hm, pow_zero, map_one]
    rw [map_prod, Finset.prod_eq_one (fun m _ => hall m)] at hD1
    exact lt_irrefl _ hD1
  obtain ⟨l₀, hl₀, hlt⟩ := hex
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
  have h1 : ∏ l ∈ Finset.univ.erase l₀, V.v (tiltCoord ix τD l ^ c.C.α l) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => by rw [map_pow]; exact pow_le_one₀ zero_le (V.le_one _))
  have h2 : V.v (tiltCoord ix τD l₀ ^ c.C.α l₀) < 1 := by
    unfold tiltCoord
    rw [if_pos hl₀, map_pow]
    exact pow_lt_one₀ zero_le hlt (by have := c.C.α_pos l₀ (ix.hJ hl₀); omega)
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h1) h2

theorem exists_isChartLift_coord_eq_pulledCoord (V : PerfectCompleteValuation p O) (ix : ProductIndexData c ι D) {P : UntiltPoint V Λ Kh t} {j : D.S →+* WittVector p O}
    (hP : D.IsChartLift V P j) :
    ∃ (jz : c.S →+* WittVector p O) (τ : Fin c.n → O), IsChartLift c ι P jz τ ∧ (∀ l, jz (c.C.coord l) = pulledCoord ix j l) ∧
      ∀ s, jz s - j (ix.Φ s) ∈ Ideal.span {P.ξ} := by
  obtain ⟨jz, hjt, hjs⟩ := exists_ringHom_lift_of_mk_eq_coord V c.C P.dist ((Ideal.Quotient.mk _).comp (j.comp ix.Φ)) (pulledCoord ix j)
    (fun l => mk_pulledCoord ix hP l)
  obtain ⟨hR, ⟨τD, hτD⟩, -, -, hη⟩ := id hP
  refine ⟨jz, tiltCoord ix τD, ⟨?_, ⟨?_, prod_tiltCoord_pow_exponent_ne_zero V ix hτD, v_prod_tiltCoord_pow_exponent_lt_one V ix hP hτD⟩, ?_⟩, hjt,
    fun s => Ideal.Quotient.eq.1 (hjs s)⟩
  · intro a ha
    refine ⟨hR ⟨ι a, ix.hA a ha⟩, ?_⟩
    unfold UntiltPoint.seminorm
    rw [dif_pos (hR ⟨ι a, ix.hA a ha⟩)]
    obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨ι a, ix.hA a ha⟩)
    have he : P.η ⟨ι a, hR ⟨ι a, ix.hA a ha⟩⟩ = _ := hη ⟨ι a, ix.hA a ha⟩ s' hs'
    rw [he]
    exact_mod_cast (UntiltFieldNorm.untiltFieldNorm_le_one_iff V P.ξ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) P.dist _).2 ⟨_, rfl⟩
  · intro l hl
    rw [hjt l]
    unfold pulledCoord tiltCoord
    by_cases hJ : l ∈ ix.J
    · rw [if_pos hJ, if_pos hJ]
      obtain ⟨w, hw, hwe⟩ := hτD.1 _ (ix.hX l hJ)
      have hu := isUnit_apply_of_isUnit_mk_definingEquation hP (ix.hlam l hJ)
      refine ⟨w * Ring.inverse (j (D.C.coord (ix.m2 l))), hw.mul ?_, ?_⟩
      · rw [Ring.inverse_of_isUnit hu]; exact (hu.unit⁻¹).isUnit
      · rw [hwe, mul_assoc]
    · rw [if_neg hJ, if_neg hJ, map_one]
      exact ⟨_, isUnit_apply_of_isUnit_mk_definingEquation hP (ix.hu l hl hJ), (one_mul _).symm⟩
  · intro a s hs
    refine ⟨hR ⟨ι a, ix.hA a a.2⟩, ?_⟩
    rw [hjs s]
    exact (hη ⟨ι a, ix.hA a a.2⟩ _ (ix.hΦ a _ s rfl hs.symm).symm).symm

theorem mk_ringHom_definingEquation_eq_zero (ix : ProductIndexData c ι D) :
    Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) (ix.Φ (c.C.definingEquation p)) = Ideal.Quotient.mk _ 0 := by
  have h0 : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (c.C.definingEquation p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have := ix.hΦ 0 0 (c.C.definingEquation p) (by simp) (by rw [map_zero, h0])
  rw [← this, map_zero, map_zero]

theorem exists_isChartLift_isNear_chartDistance_le (V : PerfectCompleteValuation p O) (ix : ProductIndexData c ι D) {P Q : UntiltPoint V Λ Kh t}
    {jP jQ : D.S →+* WittVector p O} (hP : D.IsChartLift V P jP) (hQ : D.IsChartLift V Q jQ)
    (hS : IsNear V D.C jP jQ) :
    ∃ (jz jz' : c.S →+* WittVector p O) (τ τ' : Fin c.n → O), IsChartLift c ι P jz τ ∧ IsChartLift c ι Q jz' τ' ∧
      IsNear V c.C jz jz' ∧ chartDistance V c.C jz jz' ≤ chartDistance V D.C jP jQ := by
  obtain ⟨jz, τ, hL, hjt, hjc⟩ := exists_isChartLift_coord_eq_pulledCoord V ix hP
  obtain ⟨jz', τ', hL', hjt', hjc'⟩ := exists_isChartLift_coord_eq_pulledCoord V ix hQ
  have hspc : Ideal.span {jz' (c.C.definingEquation p)} = Ideal.span {Q.ξ} := by
    have hmem : jz' (c.C.definingEquation p) ∈ Ideal.span {Q.ξ} := by
      have h0 := mk_apply_eq_of_mk_definingEquation_eq hQ (mk_ringHom_definingEquation_eq_zero ix)
      rw [map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem] at h0
      simpa using add_mem (hjc' (c.C.definingEquation p)) h0
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    have hd : IsDistinguished V (jz' (c.C.definingEquation p)) := liftEquationIsDistinguished V c.n c.S c.C jz' τ' hL'.2.1
    have hu := isUnitOfDistinguishedDvd V Q.ξ _ y Q.dist hd (by rw [← hy, mul_comm])
    rw [← hy, mul_comm]
    exact Ideal.span_singleton_mul_right_unit hu _
  refine ⟨jz, jz', τ, τ', hL, hL', ?_, ?_⟩
  · obtain ⟨ϖ, hϖ, hn⟩ := hS
    have key : ∀ (ξ x : WittVector p O), Ideal.Quotient.mk (Ideal.span {ξ}) x ∈
        Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p ϖ)} ↔
          x ∈ Ideal.span {WittVector.teichmuller p ϖ} ⊔ Ideal.span {ξ} := fun ξ x => by
      rw [← Set.image_singleton, ← Ideal.map_span, Ideal.mem_quotient_iff_mem_sup]
    have hn' : ∀ s, jQ s - jP s ∈ Ideal.span {WittVector.teichmuller p ϖ} ⊔ Ideal.span {Q.ξ} := fun s => by
      rw [← hQ.2.2.2.1, ← key, map_sub]; exact hn s
    have hξ : Ideal.span {P.ξ} ≤ Ideal.span {WittVector.teichmuller p ϖ} ⊔ Ideal.span {Q.ξ} := by
      rw [← hP.2.2.2.1, Ideal.span_le, Set.singleton_subset_iff]
      have h1 : jQ (D.C.definingEquation p) ∈ Ideal.span {WittVector.teichmuller p ϖ} ⊔ Ideal.span {Q.ξ} :=
        Ideal.mem_sup_right (map_definingEquation_mem_span_untiltGenerator hQ)
      have h2 := sub_mem h1 (hn' (D.C.definingEquation p))
      rwa [sub_sub_cancel] at h2
    refine ⟨ϖ, hϖ, fun s => ?_⟩
    rw [RingHom.comp_apply, ← map_sub, key, hspc]
    have h1 : jz' s - jQ (ix.Φ s) ∈ Ideal.span {WittVector.teichmuller p ϖ} ⊔ Ideal.span {Q.ξ} :=
      Ideal.mem_sup_right (hjc' s)
    have e : jz' s - jz s = jz' s - jQ (ix.Φ s) + (jQ (ix.Φ s) - jP (ix.Φ s)) - (jz s - jP (ix.Φ s)) := by ring
    rw [e]; exact sub_mem (add_mem h1 (hn' (ix.Φ s))) (hξ (hjc s))
  · have hQ' := hQ
    obtain ⟨-, -, -, hspD, -⟩ := hQ'
    have hP' := hP
    obtain ⟨-, ⟨τD, hτD⟩, -, -, -⟩ := hP'
    have UN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V Q.ξ Q.dist
    have hN1 : ∀ x, IsUnit x → untiltNorm V Q.ξ x = 1 := UN.2.2.2.2.2.2.2.2.2.1
    have hle1 : ∀ x, untiltNorm V Q.ξ x ≤ 1 := UN.2.2.2.2.2.1
    have key : ∀ m, untiltNorm V Q.ξ (jQ (D.C.coord m) - jP (D.C.coord m)) / untiltNorm V Q.ξ (jP (D.C.logFactor m)) ≤
        chartDistance V D.C jP jQ := by
      intro m
      unfold chartDistance
      rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_congr_of_span_eq V hspD, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_congr_of_span_eq V hspD]
      exact Finset.le_sup (f := fun m => untiltNorm V (jQ (D.C.definingEquation p)) (jQ (D.C.coord m) - jP (D.C.coord m)) /
        untiltNorm V (jQ (D.C.definingEquation p)) (jP (D.C.logFactor m))) (Finset.mem_univ m)
    have hνD1 : ∀ m, IsUnit (Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) (D.C.coord m)) →
        untiltNorm V Q.ξ (jP (D.C.logFactor m)) = 1 := by
      intro m hm
      unfold StrictLogChart.logFactor
      split_ifs
      · exact hN1 _ (isUnit_apply_of_isUnit_mk_definingEquation hP hm)
      · rw [map_one]; exact hN1 _ isUnit_one
    have hνD : ∀ m, 0 < untiltNorm V Q.ξ (jP (D.C.logFactor m)) := by
      intro m
      unfold StrictLogChart.logFactor
      split_ifs with hm
      · obtain ⟨w, hw, hwe⟩ := hτD.1 m hm
        rw [hwe, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_teichmuller_mul_unit V Q.dist _ hw]
        exact pos_iff_ne_zero.2 (fun h0 => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.logCoord_ne_zero_of_isLift V D.C hτD hm (V.eq_zero _ h0))
      · rw [map_one, hN1 _ isUnit_one]; exact one_pos
    refine Finset.sup_le (fun l _ => ?_)
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_congr_of_span_eq V hspc, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_congr_of_span_eq V hspc]
    by_cases hJ : l ∈ ix.J
    · have hν : c.C.logFactor l = c.C.coord l := if_pos (ix.hJ hJ)
      rw [hν, hjt l, hjt' l]
      unfold pulledCoord
      rw [if_pos hJ, if_pos hJ]
      have hu := isUnit_apply_of_isUnit_mk_definingEquation hP (ix.hlam l hJ)
      have hu' := isUnit_apply_of_isUnit_mk_definingEquation hQ (ix.hlam l hJ)
      rw [Ring.inverse_of_isUnit hu, Ring.inverse_of_isUnit hu']
      refine (untiltNorm_sub_mul_inv_div_le_max V Q.ξ Q.dist _ _ _ _ hu hu').trans (max_le ?_ ?_)
      · have := key (ix.m1 l)
        rwa [show D.C.logFactor (ix.m1 l) = D.C.coord (ix.m1 l) from if_pos (ix.hX l hJ)] at this
      · have := key (ix.m2 l)
        rwa [hνD1 _ (ix.hlam l hJ), div_one] at this
    · by_cases hx : l ∈ c.C.xs
      · have hν : c.C.logFactor l = c.C.coord l := if_pos hx
        rw [hν, hjt l, hjt' l]
        unfold pulledCoord
        rw [if_neg hJ, if_neg hJ, hN1 _ (isUnit_apply_of_isUnit_mk_definingEquation hP (ix.hu l hx hJ))]
        have := key (ix.m1 l)
        rwa [hνD1 _ (ix.hu l hx hJ)] at this
      · have hν : c.C.logFactor l = 1 := if_neg hx
        rw [hν, map_one, hN1 _ isUnit_one, div_one, hjt l, hjt' l]
        unfold pulledCoord
        rw [if_neg hJ, if_neg hJ]
        exact le_trans ((le_div_iff₀ (hνD _)).2 (mul_le_of_le_one_right zero_le (hle1 _))) (key _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.PulledCoordinates
