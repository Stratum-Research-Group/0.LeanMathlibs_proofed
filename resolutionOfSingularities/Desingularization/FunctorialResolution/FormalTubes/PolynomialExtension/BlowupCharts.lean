import Desingularization.FunctorialResolution.FormalTubes.RegularityConditions
import Desingularization.FunctorialResolution.FormalTubes.ChartGenerators
import Desingularization.FunctorialResolution.FormalTubes.PolynomialRegularity.LocalRings
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.PolynomialExtension

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.PolynomialRegularity

variable {S : Type u} [CommRing S]

theorem blowupChart_isNoetherianRing [IsNoetherianRing S] (J : Ideal S) (j : S) : IsNoetherianRing (blowupChart J j) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J : J.FG)
  let φ : S →ₗ[S] Localization.Away j :=
    (LinearMap.mulRight S (IsLocalization.Away.invSelf j)).comp (Algebra.linearMap S (Localization.Away j))
  have hφ : ∀ a, φ a = algebraMap S (Localization.Away j) a * IsLocalization.Away.invSelf j := fun _ => rfl
  have heq : blowupChart J j = Algebra.adjoin S (φ '' (s : Set S)) := by
    rw [blowupChart.eq_1]
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x ⟨a, ha, rfl⟩
      apply Algebra.span_le_adjoin
      rw [← Submodule.map_span, ← hφ]
      exact Submodule.mem_map_of_mem (hs.symm ▸ ha : a ∈ Submodule.span S (s : Set S))
    · apply Algebra.adjoin_le
      rintro _ ⟨a, ha, rfl⟩
      apply Algebra.subset_adjoin
      exact ⟨a, hs ▸ Submodule.subset_span ha, hφ a⟩
  have hfg : (blowupChart J j).FG := ⟨s.image φ, by rw [Finset.coe_image, heq]⟩
  haveI : Algebra.FiniteType S (blowupChart J j) := (Subalgebra.fg_iff_finiteType _).mp hfg
  exact Algebra.FiniteType.isNoetherianRing S _

section
variable (J : Ideal S) (j : S) (c : ℕ)

noncomputable def awayToPolynomialAway : Localization.Away j →+* Localization.Away (MvPolynomial.C j : MvPolynomial (Fin c) S) :=
  IsLocalization.Away.lift j (g := (algebraMap (MvPolynomial (Fin c) S) _).comp MvPolynomial.C)
    (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.C j : MvPolynomial (Fin c) S))

lemma awayToPolynomialAway_algebraMap (a : S) : awayToPolynomialAway j c (algebraMap S _ a) =
    algebraMap (MvPolynomial (Fin c) S) (Localization.Away (MvPolynomial.C j : MvPolynomial (Fin c) S))
      (MvPolynomial.C a) := by
  simp [awayToPolynomialAway, IsLocalization.Away.lift, IsLocalization.lift_eq]

lemma awayToPolynomialAway_invSelf : awayToPolynomialAway j c (IsLocalization.Away.invSelf j) = IsLocalization.Away.invSelf (MvPolynomial.C j : MvPolynomial (Fin c) S) := by
  have h1 : algebraMap (MvPolynomial (Fin c) S) (Localization.Away (MvPolynomial.C j : MvPolynomial (Fin c) S))
      (MvPolynomial.C j) * awayToPolynomialAway j c (IsLocalization.Away.invSelf j) = 1 := by
    rw [← awayToPolynomialAway_algebraMap, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have h2 := IsLocalization.Away.mul_invSelf (S := Localization.Away (MvPolynomial.C j : MvPolynomial (Fin c) S))
    (MvPolynomial.C j : MvPolynomial (Fin c) S)
  calc awayToPolynomialAway j c (IsLocalization.Away.invSelf j)
      = awayToPolynomialAway j c (IsLocalization.Away.invSelf j) *
          (algebraMap (MvPolynomial (Fin c) S) _ (MvPolynomial.C j) *
            IsLocalization.Away.invSelf (MvPolynomial.C j : MvPolynomial (Fin c) S)) := by rw [h2, mul_one]
    _ = (algebraMap (MvPolynomial (Fin c) S) _ (MvPolynomial.C j) * awayToPolynomialAway j c (IsLocalization.Away.invSelf j)) *
          IsLocalization.Away.invSelf (MvPolynomial.C j : MvPolynomial (Fin c) S) := by ring
    _ = _ := by rw [h1, one_mul]

lemma awayToPolynomialAway_generator (a : S) : awayToPolynomialAway j c (algebraMap S _ a * IsLocalization.Away.invSelf j) =
    algebraMap (MvPolynomial (Fin c) S) _ (MvPolynomial.C a) *
      IsLocalization.Away.invSelf (MvPolynomial.C j : MvPolynomial (Fin c) S) := by
  rw [map_mul, awayToPolynomialAway_algebraMap, awayToPolynomialAway_invSelf]

lemma awayToPolynomialAway_mem (z : Localization.Away j) (hz : z ∈ blowupChart J j) :
    awayToPolynomialAway j c z ∈ blowupChart (J.map (MvPolynomial.C : S →+* MvPolynomial (Fin c) S)) (MvPolynomial.C j) := by
  rw [blowupChart.eq_1] at hz ⊢
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [awayToPolynomialAway_generator]
    exact Algebra.subset_adjoin ⟨MvPolynomial.C a, Ideal.mem_map_of_mem _ ha, rfl⟩
  | algebraMap r =>
    rw [awayToPolynomialAway_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

noncomputable def chartToPolynomialChart : blowupChart J j →+*
    blowupChart (J.map (MvPolynomial.C : S →+* MvPolynomial (Fin c) S)) (MvPolynomial.C j) :=
  ((awayToPolynomialAway j c).comp (blowupChart J j).val.toRingHom).codRestrict _ (fun x => awayToPolynomialAway_mem J j c x x.2)

noncomputable def polynomialChartHom : MvPolynomial (Fin c) (blowupChart J j) →+*
    blowupChart (J.map (MvPolynomial.C : S →+* MvPolynomial (Fin c) S)) (MvPolynomial.C j) :=
  MvPolynomial.eval₂Hom (chartToPolynomialChart J j c) (fun i => algebraMap (MvPolynomial (Fin c) S) _ (MvPolynomial.X i))

lemma polynomialChartHom_map (p : MvPolynomial (Fin c) S) : polynomialChartHom J j c (MvPolynomial.map (algebraMap S (blowupChart J j)) p) =
    algebraMap (MvPolynomial (Fin c) S) _ p := by
  have key : (polynomialChartHom J j c).comp (MvPolynomial.map (algebraMap S (blowupChart J j))) =
      algebraMap (MvPolynomial (Fin c) S)
        (blowupChart (J.map (MvPolynomial.C : S →+* MvPolynomial (Fin c) S)) (MvPolynomial.C j)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      apply Subtype.ext
      simp only [RingHom.comp_apply, MvPolynomial.map_C, polynomialChartHom, MvPolynomial.eval₂Hom_C]
      exact awayToPolynomialAway_algebraMap j c r
    · intro i
      simp [polynomialChartHom]
  exact RingHom.congr_fun key p

lemma polynomialChartHom_coe (x : MvPolynomial (Fin c) (blowupChart J j)) : (polynomialChartHom J j c x : Localization.Away (MvPolynomial.C j : MvPolynomial (Fin c) S)) =
    MvPolynomial.eval₂Hom (awayToPolynomialAway j c) (fun i => algebraMap (MvPolynomial (Fin c) S) _ (MvPolynomial.X i))
      (MvPolynomial.map (blowupChart J j).val.toRingHom x) := by
  have key : ((blowupChart (J.map (MvPolynomial.C : S →+* MvPolynomial (Fin c) S)) (MvPolynomial.C j)).val.toRingHom).comp
      (polynomialChartHom J j c) =
      (MvPolynomial.eval₂Hom (awayToPolynomialAway j c)
        (fun i => algebraMap (MvPolynomial (Fin c) S) _ (MvPolynomial.X i))).comp
        (MvPolynomial.map (blowupChart J j).val.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [polynomialChartHom, chartToPolynomialChart]
    · intro i
      simp [polynomialChartHom]
  exact RingHom.congr_fun key x

lemma polynomialChartHom_injective : Function.Injective (polynomialChartHom J j c) := by
  letI : Algebra (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) (Localization.Away j)) :=
    MvPolynomial.algebraMvPolynomial
  haveI hA : IsLocalization (Submonoid.powers (MvPolynomial.C j : MvPolynomial (Fin c) S))
      (MvPolynomial (Fin c) (Localization.Away j)) := by
    rw [← Submonoid.map_powers]
    exact MvPolynomial.isLocalization (Submonoid.powers j) (Localization.Away j)
  let ψ : MvPolynomial (Fin c) (Localization.Away j) →+*
      Localization.Away (MvPolynomial.C j : MvPolynomial (Fin c) S) :=
    MvPolynomial.eval₂Hom (awayToPolynomialAway j c)
      (fun i => algebraMap (MvPolynomial (Fin c) S) _ (MvPolynomial.X i))
  let e := IsLocalization.algEquiv (Submonoid.powers (MvPolynomial.C j : MvPolynomial (Fin c) S))
      (MvPolynomial (Fin c) (Localization.Away j)) (Localization.Away (MvPolynomial.C j : MvPolynomial (Fin c) S))
  have hψ : ψ = e.toRingEquiv.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.C j : MvPolynomial (Fin c) S))
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1 : algebraMap (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) (Localization.Away j)) (MvPolynomial.C r) =
          MvPolynomial.C (algebraMap S (Localization.Away j) r) := MvPolynomial.map_C _ _
      simp only [RingHom.comp_apply, h1, ψ, MvPolynomial.eval₂Hom_C, awayToPolynomialAway_algebraMap]
      rw [← h1]
      exact (e.commutes _).symm
    · intro i
      have h1 : algebraMap (MvPolynomial (Fin c) S) (MvPolynomial (Fin c) (Localization.Away j)) (MvPolynomial.X i) =
          MvPolynomial.X i := MvPolynomial.map_X _ _
      simp only [RingHom.comp_apply, h1, ψ, MvPolynomial.eval₂Hom_X']
      rw [← h1]
      exact (e.commutes _).symm
  have hψi : Function.Injective ψ := by
    rw [hψ]; exact e.injective
  intro x y hxy
  have h : (polynomialChartHom J j c x : Localization.Away (MvPolynomial.C j : MvPolynomial (Fin c) S)) =
      (polynomialChartHom J j c y : Localization.Away (MvPolynomial.C j : MvPolynomial (Fin c) S)) := by
    rw [hxy]
  simp only [polynomialChartHom_coe] at h
  exact MvPolynomial.map_injective _ (fun a b hab => Subtype.ext hab) (hψi h)

lemma polynomialChartHom_C (s : S) : polynomialChartHom J j c (MvPolynomial.C (algebraMap S (blowupChart J j) s)) =
    algebraMap (MvPolynomial (Fin c) S) _ (MvPolynomial.C s) := by
  rw [← MvPolynomial.map_C, polynomialChartHom_map]

lemma polynomialChartHom_surjective : Function.Surjective (polynomialChartHom J j c) := by
  rintro ⟨y, hy⟩
  suffices h : ∃ p, (polynomialChartHom J j c p : Localization.Away (MvPolynomial.C j : MvPolynomial (Fin c) S)) = y by
    obtain ⟨p, hp⟩ := h
    exact ⟨p, Subtype.ext hp⟩
  rw [blowupChart.eq_1] at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have ha' : a ∈ Submodule.span (MvPolynomial (Fin c) S) (MvPolynomial.C '' (J : Set S)) := ha
    clear ha
    induction ha' using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨a0, ha0, rfl⟩ := hb
      refine ⟨MvPolynomial.C ⟨_, generator_mem_blowupChart (j := j) J ha0⟩, ?_⟩
      rw [polynomialChartHom_coe, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
      exact awayToPolynomialAway_generator j c a0
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      exact ⟨p + q, by rw [map_add, Subalgebra.coe_add, hp, hq, map_add, add_mul]⟩
    | smul r a _ ha =>
      obtain ⟨p, hp⟩ := ha
      refine ⟨MvPolynomial.map (algebraMap S (blowupChart J j)) r * p, ?_⟩
      rw [map_mul, Subalgebra.coe_mul, polynomialChartHom_map, hp, smul_eq_mul, map_mul, mul_assoc]
      rfl
  | algebraMap r =>
    exact ⟨MvPolynomial.map (algebraMap S (blowupChart J j)) r, by rw [polynomialChartHom_map]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, by rw [map_add, Subalgebra.coe_add, hp, hq]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, by rw [map_mul, Subalgebra.coe_mul, hp, hq]⟩

noncomputable def polynomialChartEquiv : MvPolynomial (Fin c) (blowupChart J j) ≃+*
    blowupChart (J.map (MvPolynomial.C : S →+* MvPolynomial (Fin c) S)) (MvPolynomial.C j) :=
  RingEquiv.ofBijective (polynomialChartHom J j c) ⟨polynomialChartHom_injective J j c, polynomialChartHom_surjective J j c⟩

lemma polynomialChartEquiv_C (s : S) : polynomialChartEquiv J j c (MvPolynomial.C (algebraMap S (blowupChart J j) s)) =
    algebraMap (MvPolynomial (Fin c) S) _ (MvPolynomial.C s) := by
  exact polynomialChartHom_C J j c s

end

theorem _root_.Desingularization.FunctorialResolution.FormalTubes.regularOverPolynomialExtension : BlowupRegularityPolynomialInvariance.{u} := by
  intro S _ _ c t J
  constructor
  · intro h
    apply regularOver_of_span (J.map (MvPolynomial.C : S →+* MvPolynomial (Fin c) S)) (MvPolynomial.C t)
      (MvPolynomial.C '' (J : Set S)) rfl
    rintro _ ⟨j, hj, rfl⟩ Q hQ
    haveI := blowupChart_isNoetherianRing J j
    let e := polynomialChartEquiv J j c
    rw [← isRegularLocalRing_comap_ringEquiv_iff e Q.asIdeal]
    apply isRegularLocalRing_mvPolynomial_of_comap_C c
    apply h j hj ⟨Ideal.comap MvPolynomial.C (Ideal.comap e Q.asIdeal), inferInstance⟩
    show e (MvPolynomial.C (algebraMap S (blowupChart J j) t)) ∈ Q.asIdeal
    rw [polynomialChartEquiv_C]
    exact hQ
  · intro h
    apply regularOver_of_span J t J (Ideal.span_eq J)
    intro j hj P hP
    haveI := blowupChart_isNoetherianRing J j
    let e := polynomialChartEquiv J j c
    let P2 : Ideal (MvPolynomial (Fin c) (blowupChart J j)) :=
      Ideal.comap MvPolynomial.constantCoeff P.asIdeal
    apply isRegularLocalRing_of_mvPolynomial_constantCoeff c
    let Q := Ideal.comap e.symm P2
    have hQ : Ideal.comap e Q = P2 := by
      ext x
      simp [Q]
    rw [← isRegularLocalRing_congr_iff hQ, isRegularLocalRing_comap_ringEquiv_iff e Q]
    apply h (MvPolynomial.C j) (Ideal.mem_map_of_mem _ hj) ⟨Q, inferInstance⟩
    show MvPolynomial.constantCoeff (e.symm (algebraMap _ _ (MvPolynomial.C t))) ∈ P.asIdeal
    rw [← polynomialChartEquiv_C, RingEquiv.symm_apply_apply, MvPolynomial.constantCoeff_C]
    exact hP

end Desingularization.FunctorialResolution.FormalTubes.PolynomialExtension
