import Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.NormalizedChartLocalization
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.AdicApproximation MvPolynomial Desingularization.FunctorialResolution.FormalTubes.PolynomialRegularity

section

variable {R : Type u} [CommRing R] {σ : Type} (b : σ → R)

noncomputable def shiftDown : MvPolynomial σ R →+* MvPolynomial σ R := eval₂Hom C (fun z => X z - C (b z))

noncomputable def shiftUp : MvPolynomial σ R →+* MvPolynomial σ R := eval₂Hom C (fun z => X z + C (b z))

noncomputable def shiftEquiv : MvPolynomial σ R ≃+* MvPolynomial σ R :=
  RingEquiv.ofRingHom (shiftDown b) (shiftUp b)
    (MvPolynomial.ringHom_ext (fun r => by simp [shiftDown, shiftUp]) (fun z => by simp [shiftDown, shiftUp]))
    (MvPolynomial.ringHom_ext (fun r => by simp [shiftDown, shiftUp]) (fun z => by simp [shiftDown, shiftUp]))

theorem shiftEquiv_apply (p : MvPolynomial σ R) : shiftEquiv b p = shiftDown b p := rfl

end

theorem isRegularLocalRing_of_localization_away {P N : Type u} [CommRing P] [CommRing N] [Algebra P N] (x : P)
    [IsLocalization (Submonoid.powers x) N] (Q₃ : Ideal P) [Q₃.IsPrime]
    (hd : Disjoint (Submonoid.powers x : Set P) (Q₃ : Set P)) [hQ : (Q₃.map (algebraMap P N)).IsPrime]
    (h : IsRegularLocalRing (Localization.AtPrime (Q₃.map (algebraMap P N)))) :
    IsRegularLocalRing (Localization.AtPrime Q₃) := by
  classical
  let Q := Q₃.map (algebraMap P N)
  let T := Localization.AtPrime Q
  have hT : IsLocalization.AtPrime T (Q.comap (algebraMap P N)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers x) T Q
  have hc : Q.comap (algebraMap P N) = Q₃ :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) N ‹_› hd
  have e : Localization.AtPrime (Q.comap (algebraMap P N)) ≃+* T :=
    (IsLocalization.algEquiv (Q.comap (algebraMap P N)).primeCompl _ T).toRingEquiv
  have : IsRegularLocalRing T := h
  have : IsRegularLocalRing (Localization.AtPrime (Q.comap (algebraMap P N))) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  exact (isRegularLocalRing_congr_iff hc).1 this

theorem isRegularLocalRing_of_comap_shift {R : Type u} [CommRing R] [IsNoetherianRing R] (c : ℕ) (σZ : Type) [Fintype σZ]
    (Qp : Ideal R) [Qp.IsPrime] (b : σZ → MvPolynomial (Fin c) R)
    (ev : MvPolynomial σZ (MvPolynomial (Fin c) R) →+* R)
    (hev : ev.comp (shiftDown b) = (MvPolynomial.constantCoeff).comp (MvPolynomial.constantCoeff))
    (h : IsRegularLocalRing (Localization.AtPrime (Qp.comap ev))) : IsRegularLocalRing (Localization.AtPrime Qp) := by
  classical
  let A := MvPolynomial (Fin c) R
  let P' : Ideal A := Qp.comap (constantCoeff : A →+* R)
  have key : (Qp.comap ev).comap (shiftEquiv b) = P'.comap (constantCoeff : MvPolynomial σZ A →+* A) := by
    ext p
    simp only [Ideal.mem_comap, P']
    rw [show ev (shiftEquiv b p) = constantCoeff (constantCoeff p) from RingHom.congr_fun hev p]
  have h₁ : IsRegularLocalRing (Localization.AtPrime (P'.comap (constantCoeff : MvPolynomial σZ A →+* A))) :=
    (isRegularLocalRing_congr_iff key).1 ((isRegularLocalRing_comap_ringEquiv_iff (shiftEquiv b) _).2 h)
  let f := MvPolynomial.renameEquiv A (Fintype.equivFin σZ).symm
  have key₂ : (P'.comap (constantCoeff : MvPolynomial σZ A →+* A)).comap f.toRingEquiv =
      P'.comap (constantCoeff : MvPolynomial (Fin (Fintype.card σZ)) A →+* A) := by
    ext p
    simp only [Ideal.mem_comap, f, AlgEquiv.coe_ringEquiv,
      MvPolynomial.renameEquiv_apply, constantCoeff_rename]
  have h₂ : IsRegularLocalRing (Localization.AtPrime (P'.comap (constantCoeff : MvPolynomial (Fin (Fintype.card σZ)) A →+* A))) :=
    (isRegularLocalRing_congr_iff key₂).1 ((isRegularLocalRing_comap_ringEquiv_iff f.toRingEquiv _).2 h₁)
  exact isRegularLocalRing_of_mvPolynomial_constantCoeff c Qp
    (isRegularLocalRing_of_mvPolynomial_constantCoeff (Fintype.card σZ) P' h₂)

private theorem algebraMap_baseInclusion_eq_polynomialEval {k : Type u} [Field k] {A₁ : Type u} [CommRing A₁]
    [Algebra k A₁] (c : ℕ) (σZ : Type) (s : MvPolynomial σZ k) (J : Ideal A₁) (j a : A₁) :
    algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedNormalizedChart c σZ s J j)
        (baseInclusion k A₁ c σZ s a) =
      normalizedChartPolynomialEval c σZ s J j (C (C (algebraMap A₁ (normalizedBlowupChart J j) a))) := by
  rw [normalizedChartPolynomialEval.eq_1, eval₂Hom_C, eval₂Hom_C]
  apply Subtype.ext
  simp only [normalizedChartMap, extendedChartMap, RingHom.codRestrict_apply, RingHom.comp_apply]
  rw [IsLocalization.Away.map]
  change _ = IsLocalization.map (ExtendedChartLocalization c σZ s j) (baseInclusion k A₁ c σZ s) _
    (algebraMap A₁ (Localization.Away j) a)
  rw [IsLocalization.map_eq]
  rfl

set_option synthInstance.maxHeartbeats 150000 in
theorem _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.normalized_regularity_descends : Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedRegularityDescends.{u} := by
  classical
  intro k _ _ A₁ _ _ _ _ _ c σZ _ s hz TA JFF H j hj Qp hTA
  obtain ⟨z₀, hz₀⟩ := hz
  have hj0 : j ≠ 0 := by
    rintro rfl
    have : Subsingleton (Localization.Away (0 : A₁)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : A₁)) (Submonoid.mem_powers _)
    have : Subsingleton (normalizedBlowupChart JFF (0 : A₁)) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Qp.isPrime.ne_top (Subsingleton.elim _ _)
  have hs : s ≠ 0 := by
    rintro rfl
    exact hz₀ (by simp)
  have : IsNoetherianRing (normalizedBlowupChart JFF j) := by
    rw [normalizedBlowupChart.eq_1]
    exact FormalTubes.NoetherianCharts.isNoetherianRing_integralClosure_restrictScalars
      FiniteNormalization.finite_integralClosure_of_finiteType k j (blowupChart JFF j) (blowupChart_fg JFF j)
  let f : k →+* normalizedBlowupChart JFF j := ChartDescent.fieldToNormalizedChart JFF j
  letI i1 : CommRing (MvPolynomial (Fin c) (normalizedBlowupChart JFF j)) := inferInstance
  letI iP : CommRing (MvPolynomial σZ (MvPolynomial (Fin c) (normalizedBlowupChart JFF j))) := inferInstance
  let b : σZ → MvPolynomial (Fin c) (normalizedBlowupChart JFF j) := fun z => C (f (z₀ z))
  let ev : MvPolynomial σZ (MvPolynomial (Fin c) (normalizedBlowupChart JFF j)) →+* normalizedBlowupChart JFF j :=
    (constantCoeff.comp constantCoeff).comp (ChartDescent.shiftUp b)
  have hev : ev.comp (ChartDescent.shiftDown b) = constantCoeff.comp constantCoeff := by
    refine RingHom.ext fun p => ?_
    simp only [ev, RingHom.comp_apply]
    rw [show ChartDescent.shiftUp b (ChartDescent.shiftDown b p) = p from (ChartDescent.shiftEquiv b).symm_apply_apply p]
  have hevC : ∀ y, ev (C (C y)) = y := by
    intro y
    simp [ev, ChartDescent.shiftUp]
  have hevd : ev (ChartDescent.denominatorOverNormalizedChart c σZ s JFF j) = f (eval z₀ s) := by
    have : ev.comp (map (C.comp f)) = f.comp (eval z₀) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [ev, ChartDescent.shiftUp]
      · intro z
        simp [ev, ChartDescent.shiftUp, b]
    exact RingHom.congr_fun this s
  let Q₃ := Qp.asIdeal.comap ev
  have hd : Disjoint (Submonoid.powers (ChartDescent.denominatorOverNormalizedChart c σZ s JFF j) : Set (MvPolynomial σZ (MvPolynomial (Fin c) (normalizedBlowupChart JFF j)))) (Q₃ : Set (MvPolynomial σZ (MvPolynomial (Fin c) (normalizedBlowupChart JFF j)))) := by
    rw [Set.disjoint_left]
    rintro y ⟨n, rfl⟩ hy
    have hu : IsUnit (ev (ChartDescent.denominatorOverNormalizedChart c σZ s JFF j ^ n)) := by
      rw [map_pow, hevd]
      exact ((Ne.isUnit hz₀).map f).pow n
    exact Qp.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hy hu)
  let _ : Algebra (MvPolynomial σZ (MvPolynomial (Fin c) (normalizedBlowupChart JFF j))) (ChartDescent.ExtendedNormalizedChart c σZ s JFF j) :=
    (ChartDescent.normalizedChartPolynomialEval c σZ s JFF j).toAlgebra
  have := ChartDescent.isLocalization_normalizedChartPolynomialEval c σZ s JFF j hj0 hs
  have hQ := IsLocalization.isPrime_of_isPrime_disjoint _ (ChartDescent.ExtendedNormalizedChart c σZ s JFF j) Q₃ inferInstance hd
  refine ChartDescent.isRegularLocalRing_of_comap_shift c σZ Qp.asIdeal b ev hev ?_
  refine ChartDescent.isRegularLocalRing_of_localization_away (N := ChartDescent.ExtendedNormalizedChart c σZ s JFF j) (ChartDescent.denominatorOverNormalizedChart c σZ s JFF j) Q₃ hd ?_
  refine H _ (Ideal.mem_map_of_mem _ hj) ⟨_, hQ⟩ ?_
  have hmem : C (C (algebraMap A₁ (normalizedBlowupChart JFF j) TA)) ∈ Q₃ := by
    show ev _ ∈ Qp.asIdeal
    rw [hevC]
    exact hTA
  show _ ∈ Q₃.map _
  rw [algebraMap_baseInclusion_eq_polynomialEval, ← RingHom.algebraMap_toAlgebra (normalizedChartPolynomialEval c σZ s JFF j)]
  exact Ideal.mem_map_of_mem _ hmem

end Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent
