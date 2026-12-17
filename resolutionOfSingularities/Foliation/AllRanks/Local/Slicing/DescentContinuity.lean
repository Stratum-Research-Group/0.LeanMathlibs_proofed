import Foliation.AllRanks.Local.Slicing.DescentModuleStatements
import Foliation.AllRanks.Local.Slicing.AdjointDerivationLemmas
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodEtaleInvariance

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

theorem derivation_mem_pow_of_mem_pow_succ {A : Type*} [CommRing A] {k : Type*} [CommRing k] [Algebra k A] (Dd : Derivation k A A)
    (m : Ideal A) : ∀ N : ℕ, ∀ x ∈ m ^ (N + 1), Dd x ∈ m ^ N := by
  intro N
  induction N with
  | zero => intro x _; simp
  | succ N ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hb (ih a ha)
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem _ hx hy

theorem mem_of_forall_sub_mem_pow {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (I m : Ideal A)
    (hm : m ≠ ⊤) (x : A) (h : ∀ N : ℕ, ∃ i ∈ I, x - i ∈ m ^ N) : x ∈ I := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := A) (M := A ⧸ I) (I := m) hm
  have hx : (Ideal.Quotient.mk I x) ∈ (⨅ N : ℕ, m ^ N • ⊤ : Submodule A (A ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro N
    obtain ⟨i, hi, hxi⟩ := h N
    have e : Ideal.Quotient.mk I x = (x - i) • (1 : A ⧸ I) := by
      rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, map_sub,
        Ideal.Quotient.eq_zero_iff_mem.2 hi, sub_zero]
    rw [e]
    exact Submodule.smul_mem_smul hxi Submodule.mem_top
  rw [hK, Submodule.mem_bot] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.1 hx

theorem leibniz_eq_zero_of_localIndEtale {P R B : Type*} [CommRing P] [CommRing R] [CommRing B] [Algebra P R]
    (h : Algebra.LocalIndEtale P R) (ψ : R →+* B) (δ : R →+ B)
    (hl : ∀ x y, δ (x * y) = ψ x * δ y + ψ y * δ x) (h0 : ∀ a : P, δ (algebraMap P R a) = 0) (r : R) :
    δ r = 0 := by
  letI : Algebra R B := ψ.toAlgebra
  letI : Algebra P B := (ψ.comp (algebraMap P R)).toAlgebra
  haveI : IsScalarTower P R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : δ 1 = 0 := by
    have := hl 1 1
    rw [mul_one, map_one ψ, one_mul] at this
    have h2 : δ 1 + δ 1 = δ 1 + 0 := by rw [add_zero]; exact this.symm
    exact add_left_cancel h2
  let Dd : Derivation P R B :=
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun a x => by
        rw [Algebra.smul_def, hl, h0, mul_zero, add_zero, RingHom.id_apply, Algebra.smul_def]
        rfl
      map_one_eq_zero' := h1
      leibniz' := fun x y => by
        rw [Algebra.smul_def, Algebra.smul_def]
        show δ (x * y) = ψ x * δ y + ψ y * δ x
        exact hl x y }
  have := GoodLocus.derivation_eq_zero_of_localIndEtale h Dd
  exact congrArg (fun D : Derivation P R B => D r) this

end Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

theorem apply_uth_eq_zero_of_mem_completedSliceTangentDerivations (P : SliceChoices D) {cmp : P.chart.R →+* ChartCompletion P.chart} {uth : ChartCompletion P.chart} (hu : IsCompletionImage P.chart cmp P.sliceElement uth)
    {Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hY : Y ∈ P.completedSliceTangentDerivations cmp) : Y uth = 0 := by
  obtain ⟨hutR, hcu⟩ := hu
  refine Submodule.span_induction (p := fun Y _ => Y uth = 0) ?_ ?_ ?_ ?_ hY
  · rintro Y ⟨θ, ⟨-, hθ0⟩, hY⟩
    have h0 : θ P.sliceElement ∈ P.chart.R := by rw [hθ0]; exact Subalgebra.zero_mem _
    have e : (⟨θ P.sliceElement, h0⟩ : P.chart.R) = 0 := Subtype.ext hθ0
    rw [← hcu, hY ⟨P.sliceElement, hutR⟩ h0, e, map_zero]
  · simp
  · intro Y Z _ _ hY hZ
    rw [Derivation.add_apply, hY, hZ, add_zero]
  · intro a Y _ hY
    rw [Derivation.smul_apply, hY, smul_zero]

theorem derivation_natCast_inv_eq_zero (P : SliceChoices D) (Ψ : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (n : ℕ) :
    Ψ (MvPowerSeries.C ((n : P.chart.κ))⁻¹) = 0 := by
  have e : (MvPowerSeries.C ((n : P.chart.κ))⁻¹ : ChartCompletion P.chart) = algebraMap k (ChartCompletion P.chart) ((n : k)⁻¹) := by
    rw [MvPowerSeries.algebraMap_apply, map_inv₀ (algebraMap k P.chart.κ), map_natCast]
  rw [e]
  exact Ψ.map_algebraMap _

theorem derivation_taylor_term (P : SliceChoices D) (Ψ : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) {uth : ChartCompletion P.chart} (hΨ : Ψ uth = 0) (n j : ℕ)
    (F : ChartCompletion P.chart) :
    Ψ (MvPowerSeries.C ((n : P.chart.κ))⁻¹ * F * uth ^ j) = MvPowerSeries.C ((n : P.chart.κ))⁻¹ * uth ^ j * Ψ F := by
  rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hΨ, derivation_natCast_inv_eq_zero]
  simp only [smul_zero, smul_eq_mul, mul_zero, add_zero]
  ring

theorem chartCompletionMaxIdeal_ne_top (C : RationalChart D) : chartCompletionMaxIdeal C ≠ ⊤ := by
  intro h
  have h1 : (1 : ChartCompletion C) ∈ chartCompletionMaxIdeal C := h ▸ Submodule.mem_top
  have hle : chartCompletionMaxIdeal C ≤ RingHom.ker (MvPowerSeries.constantCoeff (R := C.κ) (σ := ChartVars C)) := by
    rw [chartCompletionMaxIdeal, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    simp [RingHom.mem_ker]
  have := hle h1
  rw [RingHom.mem_ker, map_one] at this
  exact one_ne_zero this

end Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

theorem exists_mul_eq_derivation_of_mem_MB (P : SliceChoices D) (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
    (epsh : ChartCompletion P.chart →+* Ω) {uth : ChartCompletion P.chart} (hu : IsCompletionImage P.chart cmp P.sliceElement uth)
    {Dd : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)} (hD : Dd ∈ localizedCommutingLogDerivations P cmp Vh epsh) :
    ∃ s : ChartCompletion P.chart, epsh s ≠ 0 ∧ ∃ Ψ : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), Ψ uth = 0 ∧
      ∀ g, toPowerSeriesLocalization (k := k) (RingHom.ker epsh) s * Dd (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) g) =
        toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (Ψ g) := by
  refine Submodule.span_induction (p := fun Dd _ => ∃ s : ChartCompletion P.chart, epsh s ≠ 0 ∧
      ∃ Ψ : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), Ψ uth = 0 ∧
      ∀ g, toPowerSeriesLocalization (k := k) (RingHom.ker epsh) s * Dd (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) g) =
        toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (Ψ g)) ?_ ?_ ?_ ?_ hD
  · rintro _ ⟨Y, hY, rfl⟩
    refine ⟨1, by rw [map_one]; exact one_ne_zero, Y, apply_uth_eq_zero_of_mem_completedSliceTangentDerivations P hu hY.1, fun g => ?_⟩
    rw [map_one, one_mul]
    exact localizedDerivation_algebraMap _ Y g
  · exact ⟨1, by rw [map_one]; exact one_ne_zero, 0, rfl, fun g => by simp⟩
  · rintro D1 D2 - - ⟨s1, hs1, Ψ1, hΨ1, h1⟩ ⟨s2, hs2, Ψ2, hΨ2, h2⟩
    refine ⟨s1 * s2, by rw [map_mul]; exact mul_ne_zero hs1 hs2, s2 • Ψ1 + s1 • Ψ2, by simp [hΨ1, hΨ2],
      fun g => ?_⟩
    rw [Derivation.add_apply, Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul,
      smul_eq_mul, map_add]
    simp only [map_mul]
    rw [← h1, ← h2]
    ring
  · rintro b D1 - ⟨s, hs, Ψ, hΨ, h1⟩
    haveI := isLocalization_powerSeriesLocalization (k := k) (RingHom.ker epsh)
    obtain ⟨⟨c, t⟩, rfl⟩ := IsLocalization.mk'_surjective (RingHom.ker epsh).primeCompl b
    have e : toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (t : ChartCompletion P.chart) * IsLocalization.mk' (localizedCompletion P.chart epsh) c t =
        toPowerSeriesLocalization (k := k) (RingHom.ker epsh) c := by
      rw [mul_comm]; exact IsLocalization.mk'_spec (localizedCompletion P.chart epsh) c t
    have ht : epsh (t : ChartCompletion P.chart) ≠ 0 := fun h => t.2 (RingHom.mem_ker.2 h)
    refine ⟨t * s, by rw [map_mul]; exact mul_ne_zero ht hs, c • Ψ, by simp [hΨ], fun g => ?_⟩
    rw [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ← h1, ← e]
    ring

end Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

theorem sliceExtensionContinuous (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    SliceExtensionContinuous k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hj cmp hc Vh hVh uth hu epsh heps sb hsb ext hext hmem X hX hXm g
  haveI := isLocalRing_sharpSliceLocalRing P jH hP hc hVh hu epsh hj
  letI := (sharpSliceLocalMap P jH hP hc hVh hu epsh hj).toAlgebra
  show ext X g ∈ (maximalIdeal (sharpSliceLocalRing P jH hP hc hVh hu epsh)).map (sharpSliceLocalMap P jH hP hc hVh hu epsh hj)

  obtain ⟨hle, hind⟩ := hP.2.2.2.1.2.2.1
  letI : Algebra (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let J : Ideal (localizedCompletion P.chart epsh) := (maximalIdeal (sharpSliceLocalRing P jH hP hc hVh hu epsh)).map (sharpSliceLocalMap P jH hP hc hVh hu epsh hj)
  let φ0 : P.chart.R →+* localizedCompletion P.chart epsh := (toPowerSeriesLocalization (k := k) (RingHom.ker epsh)).comp ((phiLRingHom P hP hc hVh hu).comp cmp)
  have hφ0 : ∀ z, φ0 z = toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (completionFlow Vh uth (cmp z)) := fun z => rfl
  let δ : P.chart.R →+ localizedCompletion P.chart epsh ⧸ J := AddMonoidHom.mk' (fun z => Ideal.Quotient.mk J (ext X (φ0 z)))
    (fun x y => by rw [φ0.map_add, map_add (ext X), (Ideal.Quotient.mk J).map_add])
  have hE : ∀ z : P.chart.R, ext X (φ0 z) ∈ J := by
    intro z
    have h := leibniz_eq_zero_of_localIndEtale hind ((Ideal.Quotient.mk J).comp φ0) δ ?_ ?_ z
    · exact Ideal.Quotient.eq_zero_iff_mem.1 h
    · intro x y
      simp only [δ, AddMonoidHom.mk'_apply, RingHom.comp_apply]
      rw [φ0.map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, (Ideal.Quotient.mk J).map_add,
        (Ideal.Quotient.mk J).map_mul, (Ideal.Quotient.mk J).map_mul]
    · intro a
      simp only [δ, AddMonoidHom.mk'_apply]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hz : (((algebraMap (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R a : P.chart.R)) : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := a.2
      have hmemO : jH (algebraMap (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R a) ∈ P.sliceScaledNormalization jH :=
        (mem_sliceScaledNormalization_iff P jH).2 ⟨_, hz, rfl⟩
      have hO : jH (algebraMap (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R a) ∈ sharpSliceLocalRing P jH hP hc hVh hu epsh :=
        le_localizationAt _ _ (isPrime_Qsh P jH hP hc hVh hu epsh hj) hmemO
      have hi := sharpSliceLocalMap_sliceMap P jH hP hc hVh hu epsh hj _ hz hO
      rw [hφ0, ← hi]
      have hc' : ext X (sharpSliceLocalMap P jH hP hc hVh hu epsh hj ⟨_, hO⟩) =
          sharpSliceLocalMap P jH hP hc hVh hu epsh hj (X ⟨_, hO⟩) := hext.apply_algebraMap X hX _
      rw [hc']
      exact Ideal.mem_map_of_mem _ (hXm _)

  obtain ⟨s, hs, Ψ, hΨ, hrep⟩ := exists_mul_eq_derivation_of_mem_MB P cmp Vh epsh hu (hmem X hX)
  have hsu : IsUnit (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) s) := isUnit_toPowerSeriesLocalization_of_ne_zero P epsh hs
  have hC : ∀ z : P.chart.R, Ψ (completionFlow Vh uth (cmp z)) ∈ J.comap (toPowerSeriesLocalization (k := k) (RingHom.ker epsh)) := by
    intro z
    rw [Ideal.mem_comap, ← hrep]
    exact Ideal.mul_mem_left _ _ (hE z)

  obtain ⟨-, -, hVΦ, -, -, -, hdense, htay, -⟩ := completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu
  have hum : uth ∈ chartCompletionMaxIdeal P.chart := completion_image_ut_mem_varsIdeal P hP hc hu
  have hR : ∀ f : ChartCompletion P.chart, Ψ f ∈ J.comap (toPowerSeriesLocalization (k := k) (RingHom.ker epsh)) := by
    intro f
    refine mem_of_forall_sub_mem_pow _ (chartCompletionMaxIdeal P.chart) (chartCompletionMaxIdeal_ne_top P.chart) _ fun N => ?_
    have hz : ∀ j : ℕ, ∃ z : P.chart.R, completionFlow Vh uth (cmp z) - completionFlow Vh uth ((⇑Vh)^[j] f) ∈ chartCompletionMaxIdeal P.chart ^ (N + 1) :=
      fun j => hdense _ (hVΦ _) (N + 1)
    choose zf hzf using hz
    refine ⟨∑ j ∈ Finset.range (N + 1),
      MvPowerSeries.C ((Nat.factorial j : P.chart.κ))⁻¹ * uth ^ j * Ψ (completionFlow Vh uth (cmp (zf j))), ?_, ?_⟩
    · exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hC _)
    · have ht := htay f (N + 1)
      have hw : Ψ (f - ∑ j ∈ Finset.range (N + 1),
          MvPowerSeries.C ((Nat.factorial j : P.chart.κ))⁻¹ * completionFlow Vh uth ((⇑Vh)^[j] f) * uth ^ j) ∈ chartCompletionMaxIdeal P.chart ^ N :=
        derivation_mem_pow_of_mem_pow_succ Ψ _ N _ (Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem _).2 hum) (N + 1) ht)
      have key : Ψ f - ∑ j ∈ Finset.range (N + 1),
            MvPowerSeries.C ((Nat.factorial j : P.chart.κ))⁻¹ * uth ^ j * Ψ (completionFlow Vh uth (cmp (zf j))) =
          Ψ (f - ∑ j ∈ Finset.range (N + 1),
            MvPowerSeries.C ((Nat.factorial j : P.chart.κ))⁻¹ * completionFlow Vh uth ((⇑Vh)^[j] f) * uth ^ j) -
          ∑ j ∈ Finset.range (N + 1), MvPowerSeries.C ((Nat.factorial j : P.chart.κ))⁻¹ * uth ^ j *
            Ψ (completionFlow Vh uth (cmp (zf j)) - completionFlow Vh uth ((⇑Vh)^[j] f)) := by
        rw [map_sub Ψ f, map_sum]
        simp only [derivation_taylor_term P Ψ hΨ, map_sub, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [key]
      exact Ideal.sub_mem _ hw (Ideal.sum_mem _ fun j _ =>
        Ideal.mul_mem_left _ _ (derivation_mem_pow_of_mem_pow_succ Ψ _ N _ (hzf j)))
  have hRB : ∀ f : ChartCompletion P.chart, ext X (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) f) ∈ J := by
    intro f
    have h := hR f
    rw [Ideal.mem_comap, ← hrep] at h
    exact (Ideal.unit_mul_mem_iff_mem _ hsu).1 h

  haveI := isLocalization_powerSeriesLocalization (k := k) (RingHom.ker epsh)
  obtain ⟨⟨c, t⟩, rfl⟩ := IsLocalization.mk'_surjective (RingHom.ker epsh).primeCompl g
  have e : IsLocalization.mk' (localizedCompletion P.chart epsh) c t * toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (t : ChartCompletion P.chart) =
      toPowerSeriesLocalization (k := k) (RingHom.ker epsh) c := IsLocalization.mk'_spec (localizedCompletion P.chart epsh) c t
  have htu : IsUnit (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (t : ChartCompletion P.chart)) :=
    isUnit_toPowerSeriesLocalization_of_ne_zero P epsh fun h => t.2 (RingHom.mem_ker.2 h)
  have h1 := congrArg (ext X) e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  refine (Ideal.unit_mul_mem_iff_mem _ htu).1 ?_
  have h2 : toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (t : ChartCompletion P.chart) * ext X (IsLocalization.mk' (localizedCompletion P.chart epsh) c t) =
      ext X (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) c) -
        IsLocalization.mk' (localizedCompletion P.chart epsh) c t * ext X (toPowerSeriesLocalization (k := k) (RingHom.ker epsh) (t : ChartCompletion P.chart)) := by
    rw [← h1]; ring
  rw [h2]
  exact Ideal.sub_mem _ (hRB c) (Ideal.mul_mem_left _ _ (hRB t))

end Foliation.AllRanks.Local.Slicing
