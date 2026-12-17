import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.BallExpansionCoordinates.AdicApproximation

open MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

section
variable {R Q G : Type*} [CommRing R] [CommRing Q] [CommRing G]

def IsAdicApprox (ιf : R →+* Q) (a0 : R) (θ : R →+* G) (T : G) (q : Q) (x : G) : Prop :=
  ∀ (m : ℕ) (r : R) (y : Q), q - ιf r = ιf a0 ^ m * y → ∃ z, x - θ r = T ^ m * z

variable {ιf : R →+* Q} {a0 : R} {θ : R →+* G} {T : G}

theorem exists_map_eq_pow_mul_of_eq_pow_mul (hi : ∀ (m : ℕ) (r : R) (y : Q), ιf r = ιf a0 ^ m * y → ∃ z, r = a0 ^ m * z)
    (hT : ∃ w, θ a0 = T * w) {m : ℕ} {r : R} {y : Q} (h : ιf r = ιf a0 ^ m * y) : ∃ z, θ r = T ^ m * z := by
  obtain ⟨z, rfl⟩ := hi m r y h
  obtain ⟨w, hw⟩ := hT
  exact ⟨w ^ m * θ z, by rw [map_mul, map_pow, hw, mul_pow, mul_assoc]⟩

theorem exists_isAdicApprox (hs : ∀ (m : ℕ) (q : Q), ∃ r y, q - ιf r = ιf a0 ^ m * y)
    (hi : ∀ (m : ℕ) (r : R) (y : Q), ιf r = ιf a0 ^ m * y → ∃ z, r = a0 ^ m * z) (hT : ∃ w, θ a0 = T * w)
    (hpre : ∀ f : ℕ → G, (∀ m, ∃ y, f (m + 1) - f m = T ^ m * y) → ∃ L, ∀ m, ∃ y, f m - L = T ^ m * y)
    (q : Q) : ∃ x, IsAdicApprox ιf a0 θ T q x := by
  choose r y hr using fun m => hs m q
  obtain ⟨L, hL⟩ := hpre (fun m => θ (r m)) (fun m => by
    have e : ιf (r (m + 1) - r m) = ιf a0 ^ m * (y m - ιf a0 * y (m + 1)) := by
      rw [map_sub]; linear_combination (hr m) - (hr (m + 1))
    obtain ⟨z, hz⟩ := exists_map_eq_pow_mul_of_eq_pow_mul hi hT e
    exact ⟨z, by rw [← map_sub, hz]⟩)
  refine ⟨L, fun m r' y' h' => ?_⟩
  have e : ιf (r m - r') = ιf a0 ^ m * (y' - y m) := by rw [map_sub]; linear_combination h' - hr m
  obtain ⟨z, hz⟩ := exists_map_eq_pow_mul_of_eq_pow_mul hi hT e
  obtain ⟨u, hu⟩ := hL m
  rw [map_sub] at hz
  exact ⟨z - u, by linear_combination hz - hu⟩

theorem isAdicApprox_unique (hs : ∀ (m : ℕ) (q : Q), ∃ r y, q - ιf r = ιf a0 ^ m * y)
    (hsep : ∀ x : G, (∀ m, ∃ y, x = T ^ m * y) → x = 0) {q : Q} {x x' : G}
    (h : IsAdicApprox ιf a0 θ T q x) (h' : IsAdicApprox ιf a0 θ T q x') : x = x' := by
  rw [← sub_eq_zero]
  refine hsep _ fun m => ?_
  obtain ⟨r, y, hr⟩ := hs m q
  obtain ⟨z, hz⟩ := h m r y hr
  obtain ⟨z', hz'⟩ := h' m r y hr
  exact ⟨z - z', by linear_combination hz - hz'⟩

theorem isAdicApprox_add (hs : ∀ (m : ℕ) (q : Q), ∃ r y, q - ιf r = ιf a0 ^ m * y) {q q' : Q} {x x' : G}
    (h : IsAdicApprox ιf a0 θ T q x) (h' : IsAdicApprox ιf a0 θ T q' x') : IsAdicApprox ιf a0 θ T (q + q') (x + x') := by
  intro m r y hr
  obtain ⟨r1, y1, h1⟩ := hs m q
  have h2 : q' - ιf (r - r1) = ιf a0 ^ m * (y - y1) := by rw [map_sub]; linear_combination hr - h1
  obtain ⟨z1, hz1⟩ := h m r1 y1 h1
  obtain ⟨z2, hz2⟩ := h' m (r - r1) (y - y1) h2
  rw [map_sub] at hz2
  exact ⟨z1 + z2, by linear_combination hz1 + hz2⟩

theorem isAdicApprox_mul (hs : ∀ (m : ℕ) (q : Q), ∃ r y, q - ιf r = ιf a0 ^ m * y)
    (hi : ∀ (m : ℕ) (r : R) (y : Q), ιf r = ιf a0 ^ m * y → ∃ z, r = a0 ^ m * z) (hT : ∃ w, θ a0 = T * w)
    {q q' : Q} {x x' : G}
    (h : IsAdicApprox ιf a0 θ T q x) (h' : IsAdicApprox ιf a0 θ T q' x') : IsAdicApprox ιf a0 θ T (q * q') (x * x') := by
  intro m r y hr
  obtain ⟨r1, y1, h1⟩ := hs m q
  obtain ⟨r2, y2, h2⟩ := hs m q'
  obtain ⟨z1, hz1⟩ := h m r1 y1 h1
  obtain ⟨z2, hz2⟩ := h' m r2 y2 h2
  have e : ιf (r1 * r2 - r) = ιf a0 ^ m * (y - y1 * q' - ιf r1 * y2) := by
    rw [map_sub, map_mul]; linear_combination hr - q' * h1 - ιf r1 * h2
  obtain ⟨z3, hz3⟩ := exists_map_eq_pow_mul_of_eq_pow_mul hi hT e
  rw [map_sub, map_mul] at hz3
  exact ⟨z1 * x' + θ r1 * z2 + z3, by linear_combination x' * hz1 + θ r1 * hz2 + hz3⟩

theorem isAdicApprox_map (hi : ∀ (m : ℕ) (r : R) (y : Q), ιf r = ιf a0 ^ m * y → ∃ z, r = a0 ^ m * z)
    (hT : ∃ w, θ a0 = T * w) (r0 : R) : IsAdicApprox ιf a0 θ T (ιf r0) (θ r0) := by
  intro m r y hr
  rw [← map_sub] at hr
  obtain ⟨z, hz⟩ := exists_map_eq_pow_mul_of_eq_pow_mul hi hT hr
  exact ⟨z, by rw [← map_sub]; exact hz⟩

theorem exists_ringHom_comp_eq_of_isAdicApprox (hs : ∀ (m : ℕ) (q : Q), ∃ r y, q - ιf r = ιf a0 ^ m * y)
    (hi : ∀ (m : ℕ) (r : R) (y : Q), ιf r = ιf a0 ^ m * y → ∃ z, r = a0 ^ m * z) (hT : ∃ w, θ a0 = T * w)
    (hpre : ∀ f : ℕ → G, (∀ m, ∃ y, f (m + 1) - f m = T ^ m * y) → ∃ L, ∀ m, ∃ y, f m - L = T ^ m * y)
    (hsep : ∀ x : G, (∀ m, ∃ y, x = T ^ m * y) → x = 0) :
    ∃ ι : Q →+* G, ∀ r, ι (ιf r) = θ r := by
  choose F hF using exists_isAdicApprox hs hi hT hpre
  have U : ∀ {q : Q} {x x' : G}, IsAdicApprox ιf a0 θ T q x → IsAdicApprox ιf a0 θ T q x' → x = x' :=
    fun h h' => isAdicApprox_unique hs hsep h h'
  have h1 : IsAdicApprox ιf a0 θ T 1 1 := by have := isAdicApprox_map hi hT 1; rwa [map_one, map_one] at this
  have h0 : IsAdicApprox ιf a0 θ T 0 0 := by have := isAdicApprox_map hi hT 0; rwa [map_zero, map_zero] at this
  let ι : Q →+* G :=
    { toFun := F
      map_one' := U (hF 1) h1
      map_mul' := fun q q' => U (hF _) (isAdicApprox_mul hs hi hT (hF q) (hF q'))
      map_zero' := U (hF 0) h0
      map_add' := fun q q' => U (hF _) (isAdicApprox_add hs (hF q) (hF q')) }
  exact ⟨ι, fun r => U (hF _) (isAdicApprox_map hi hT r)⟩

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def partialSum {X : Type*} [CommRing X] (c f0 : X) (Y : ℕ → X) : ℕ → X
  | 0 => f0
  | m + 1 => partialSum c f0 Y m + c ^ m * Y m

theorem exists_partialSum_eq_add_pow_mul {X : Type*} [CommRing X] (c f0 : X) (Y : ℕ → X) {m m' : ℕ} (h : m ≤ m') :
    ∃ Z, partialSum c f0 Y m' = partialSum c f0 Y m + c ^ m * Z := by
  induction m', h using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ k hk ih =>
    obtain ⟨Z, hZ⟩ := ih
    refine ⟨Z + c ^ (k - m) * Y k, ?_⟩
    have e : c ^ k = c ^ m * c ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hk]
    show partialSum c f0 Y k + c ^ k * Y k = _
    rw [hZ, e]; ring

theorem exists_limit_of_teichmuller_pow_dvd_sub (V : PerfectCompleteValuation p O) {n : ℕ} {π₀ : O} (hπ0 : π₀ ≠ 0) (hπ : V.v π₀ < 1)
    (Φ : MvPowerSeries (Fin n) (WittVector p O))
    (f : ℕ → MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})
    (hf : ∀ m, ∃ y, f (m + 1) - f m =
      Ideal.Quotient.mk _ (algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀)) ^ m * y) :
    ∃ L, ∀ m, ∃ y, f m - L =
      Ideal.Quotient.mk _ (algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀)) ^ m * y := by
  classical
  set c := algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p π₀)
    with hc
  have : IsAdicComplete (Ideal.span {WittVector.teichmuller p π₀}) (WittVector p O) := wittIsAdicComplete V π₀ hπ0 hπ
  choose y hy using hf
  choose Y hY using fun m => Ideal.Quotient.mk_surjective (I := Ideal.span {Φ}) (y m)
  obtain ⟨f0, hf0⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {Φ}) (f 0)
  have hgf : ∀ m, Ideal.Quotient.mk (Ideal.span {Φ}) (partialSum c f0 Y m) = f m := by
    intro m
    induction m with
    | zero => exact hf0
    | succ k ih =>
      show Ideal.Quotient.mk _ (partialSum c f0 Y k + c ^ k * Y k) = _
      rw [map_add, map_mul, map_pow, ih, hY]
      linear_combination -(hy k)
  have hcoef : ∀ (d : Fin n →₀ ℕ) (m m' : ℕ), m ≤ m' →
      MvPowerSeries.coeff d (partialSum c f0 Y m) - MvPowerSeries.coeff d (partialSum c f0 Y m') ∈
        Ideal.span {WittVector.teichmuller p π₀} ^ m := by
    intro d m m' h
    obtain ⟨Z, hZ⟩ := exists_partialSum_eq_add_pow_mul c f0 Y h
    rw [hZ, map_add, sub_add_cancel_left, Ideal.neg_mem_iff, hc, ← map_pow, UntiltNormKernel.coeff_algebraMap_mul,
      Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hlim : ∀ d : Fin n →₀ ℕ, ∃ Ld : WittVector p O, ∀ m,
      MvPowerSeries.coeff d (partialSum c f0 Y m) - Ld ∈ Ideal.span {WittVector.teichmuller p π₀} ^ m := by
    intro d
    obtain ⟨L, hL⟩ := (IsAdicComplete.toIsPrecomplete (I := Ideal.span {WittVector.teichmuller p π₀})
      (M := WittVector p O)).prec (f := fun m => MvPowerSeries.coeff d (partialSum c f0 Y m)) (fun {m m'} hmm => by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact hcoef d m m' hmm)
    refine ⟨L, fun m => ?_⟩
    have := hL m
    rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
  choose Ld hLd using hlim
  have hq : ∀ (m : ℕ) (d : Fin n →₀ ℕ), ∃ q : WittVector p O,
      MvPowerSeries.coeff d (partialSum c f0 Y m) - Ld d = WittVector.teichmuller p π₀ ^ m * q := by
    intro m d
    have := hLd d m
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at this
    obtain ⟨q, hq⟩ := this
    exact ⟨q, by rw [← hq, mul_comm]⟩
  choose qq hqq using hq
  let Gs : MvPowerSeries (Fin n) (WittVector p O) := fun d => Ld d
  refine ⟨Ideal.Quotient.mk _ Gs, fun m => ?_⟩
  let Qm : MvPowerSeries (Fin n) (WittVector p O) := fun d => qq m d
  refine ⟨Ideal.Quotient.mk _ Qm, ?_⟩
  rw [← hgf m, ← map_sub, ← map_pow, ← map_mul]
  congr 1
  refine MvPowerSeries.ext fun d => ?_
  rw [map_sub, hc, ← map_pow, UntiltNormKernel.coeff_algebraMap_mul]
  exact hqq m d

theorem eq_zero_of_forall_teichmuller_pow_dvd (V : PerfectCompleteValuation p O) {n : ℕ} {π₀ : O} (hπ0 : π₀ ≠ 0) (hπ : V.v π₀ < 1)
    (h : MvPowerSeries (Fin n) (WittVector p O))
    (x : MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h})
    (hx : ∀ m, ∃ y, x =
      Ideal.Quotient.mk _ (algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀)) ^ m * y) : x = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine UntiltNormKernel.mem_span_distinguishedPowerSeries_of_forall_mem_span_pow V (gaussQuotTeichmullerTorsionFree V n) (wittIsAdicComplete V) hπ hπ0 le_rfl hπ fun k => ?_
  obtain ⟨y, hy⟩ := hx k
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hy
  obtain ⟨a, ha⟩ := hy
  exact Ideal.mem_span_pair.2 ⟨g, a, by rw [ha]; ring⟩

theorem isUnit_mk_one_sub_mul (V : PerfectCompleteValuation p O) {n : ℕ} {π₀ : O} (hπ : V.v π₀ < 1) (h g k : MvPowerSeries (Fin n) (WittVector p O))
    (hd : IsDistinguished V (constantCoeff (distinguishedPowerSeries π₀ h)))
    (hg : untiltNorm V (constantCoeff (distinguishedPowerSeries π₀ h)) (constantCoeff g) < 1) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (1 - g * k)) := by
  obtain ⟨-, hmul, hult, -, -, hle1, -, -, -, hU, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hd
  have h1 : untiltNorm V (constantCoeff (distinguishedPowerSeries π₀ h)) (constantCoeff (1 - g * k)) = 1 := by
    rw [map_sub, map_one, map_mul]
    refine le_antisymm (hle1 _) ?_
    have e1 : untiltNorm V (constantCoeff (distinguishedPowerSeries π₀ h)) (1 : WittVector p O) = 1 := hU 1 isUnit_one
    have hgk : untiltNorm V (constantCoeff (distinguishedPowerSeries π₀ h)) (constantCoeff g * constantCoeff k) < 1 := by
      rw [hmul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (hle1 _)) hg
    by_contra hlt
    push Not at hlt
    have := hult (1 - constantCoeff g * constantCoeff k) (constantCoeff g * constantCoeff k)
    rw [sub_add_cancel, e1] at this
    exact absurd this (not_le.2 (max_lt hlt hgk))
  obtain ⟨w, k', hw, hwk⟩ := ChartDistanceProperties.powerSeriesQuotientDistinguishedIsLocal V n π₀ h (1 - g * k) hπ h1
  rw [hwk, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul, add_zero]
  exact hw.map _

theorem mem_span_singleton_of_forall_sub_pow_mul_mem (V : PerfectCompleteValuation p O) {ξ d e : WittVector p O} (hξ : IsDistinguished V ξ) (he : untiltNorm V ξ e < 1)
    (h : ∀ m : ℕ, ∃ y, d - e ^ m * y ∈ Ideal.span {ξ}) : d ∈ Ideal.span {ξ} := by
  obtain ⟨-, hmul, -, -, hzero, hle1, hcong, -, -, hU, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hξ
  have hpow : ∀ m : ℕ, untiltNorm V ξ (e ^ m) = untiltNorm V ξ e ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]; exact hU 1 isUnit_one
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
  have hb : ∀ m : ℕ, untiltNorm V ξ d ≤ untiltNorm V ξ e ^ m := by
    intro m
    obtain ⟨y, hy⟩ := h m
    rw [hcong _ _ hy, hmul, hpow]
    exact mul_le_of_le_one_right (by positivity) (hle1 _)
  rw [← hzero]
  by_contra hne
  have hpos : 0 < untiltNorm V ξ d := pos_iff_ne_zero.2 hne
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos he
  exact absurd (hb m) (not_le.2 hm)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.BallExpansionCoordinates.AdicApproximation
