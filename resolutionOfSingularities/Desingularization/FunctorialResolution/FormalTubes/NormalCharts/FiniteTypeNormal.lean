import Desingularization.FunctorialResolution.FormalTubes.ChartConditions
import Desingularization.FunctorialResolution.FormalTubes.NoetherianCharts.IntegralClosure
import Desingularization.FunctorialResolution.NormalizationBaseChange.NormalizationUnderSmoothBaseChange
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NormalCharts

open Desingularization.FunctorialResolution.FormalTubes

theorem isIntegrallyClosed_of_smooth (k L : Type u) [Field k] [CommRing L] [Algebra k L] [Algebra.Smooth k L] :
    IsIntegrallyClosed L := by
  refine Desingularization.FunctorialResolution.NormalizationBaseChange.isIntegrallyClosed_of_localization_cover (ι := PrimeSpectrum L)
    (fun p => p.asIdeal.primeCompl) (fun p => Localization.AtPrime p.asIdeal) (fun p => ?_) (fun p => ?_) ?_
  · exact Localization.isLocalization
  · exact (Desingularization.FunctorialResolution.SmoothOverNormal.isNormal_localization_of_smooth_of_domain (A := k) p.asIdeal).2
  · intro m hm
    exact ⟨⟨m, hm.isPrime⟩, fun x hx => hx⟩

theorem isIntegrallyClosed_chart {R L : Type u} [CommRing R] [CommRing L] [Algebra R L] [IsIntegrallyClosed L]
    (S : Subalgebra R L) (t : R) (ht : IsUnit (algebraMap R L t))
    (hgen : ∀ l : L, ∃ n : ℕ, algebraMap R L t ^ n * l ∈ S) :
    IsIntegrallyClosed ((integralClosure S L).restrictScalars R) := by
  have hSC : ∀ s ∈ S, s ∈ integralClosure S L := fun s hs => by
    have : IsIntegral S (algebraMap S L ⟨s, hs⟩) := isIntegral_algebraMap
    exact this
  have H : IsIntegrallyClosed (integralClosure S L) := by
    refine Desingularization.FunctorialResolution.NormalizationBaseChange.isIntegrallyClosed_of_integralClosure_range (B := S) (integralClosure S L).val Subtype.val_injective
      (fun x hx => ⟨⟨x, hx⟩, rfl⟩) (fun s => s.2) ?_
    intro c hc
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_right]
    intro l hl
    obtain ⟨n, hn⟩ := hgen l
    have h0 : (⟨_, hSC _ hn⟩ : integralClosure S L) * c = 0 := by
      apply Subtype.val_injective
      change algebraMap R L t ^ n * l * (c : L) = 0
      rw [mul_assoc]
      have : l * (c : L) = 0 := hl
      rw [this, mul_zero]
    have h1 := (mem_nonZeroDivisors_iff_right.mp hc) _ h0
    have h2 : algebraMap R L t ^ n * l = 0 := congrArg Subtype.val h1
    exact ((ht.pow n).mul_right_eq_zero).mp h2
  exact H

theorem integralClosure_chart_finite (hNF : Desingularization.FunctorialResolution.Ingredients.NormalizationFinite.{u}) (k : Type u) {R L : Type u} [Field k] [PerfectField k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [CommRing L] [IsReduced L] [Algebra R L] (f : R)
    [IsLocalization.Away f L] (S : Subalgebra R L) (hS : S.FG) :
    Module.Finite S (integralClosure S L) := by
  classical
  letI : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  haveI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType R S := (Subalgebra.fg_iff_finiteType S).1 hS
  haveI : Algebra.FiniteType k S := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  haveI : IsReduced S := isReduced_of_injective S.val Subtype.val_injective
  haveI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  haveI : Module.Finite S (integralClosure S (FractionRing S)) := hNF k S
  let s : S := algebraMap R S f
  have hsL : ∀ n : ℕ, algebraMap S L (s ^ n) = algebraMap R L f ^ n := fun n => by
    rw [map_pow]; rfl
  have hsu : IsUnit (algebraMap R L f) := IsLocalization.Away.algebraMap_isUnit f
  have hsnz : s ∈ nonZeroDivisors S := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply Subtype.val_injective
    have h1 : (x : L) * algebraMap R L f = 0 := congrArg Subtype.val hx
    simpa using (hsu.mul_left_eq_zero).1 h1
  haveI : IsLocalization.Away s L := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      rw [hsL]
      exact hsu.pow n
    · intro z
      obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers f) z
      refine ⟨(algebraMap R S a, ⟨s ^ n, n, rfl⟩), ?_⟩
      rw [hsL]
      simpa [map_pow] using h
    · intro x y h
      exact ⟨1, by rw [Subtype.val_injective h]⟩
  have hunits : ∀ y : Submonoid.powers s, IsUnit (Algebra.ofId S (FractionRing S) y) := fun y =>
    IsLocalization.map_units (FractionRing S)
      (⟨y, (Submonoid.powers_le (P := nonZeroDivisors S)).2 hsnz y.2⟩ : nonZeroDivisors S)
  let ψ : L →ₐ[S] FractionRing S := IsLocalization.liftAlgHom (M := Submonoid.powers s) (S := L) hunits
  have hψ : Function.Injective ψ := by
    rw [IsLocalization.coe_liftAlgHom, IsLocalization.lift_injective_iff]
    intro x y
    change (x : L) = y ↔ algebraMap S (FractionRing S) x = algebraMap S (FractionRing S) y
    rw [(IsFractionRing.injective S (FractionRing S)).eq_iff, Subtype.coe_inj]
  let Φ : integralClosure S L →ₗ[S] integralClosure S (FractionRing S) :=
    { toFun := fun x => ⟨ψ x, x.2.map ψ⟩
      map_add' := fun x y => Subtype.ext (map_add ψ (x : L) y)
      map_smul' := fun c x => Subtype.ext (map_smul ψ c (x : L)) }
  have hΦ : Function.Injective Φ := fun x y h => Subtype.ext (hψ (congrArg Subtype.val h))
  haveI : IsNoetherian S (integralClosure S L) := isNoetherian_of_injective Φ hΦ
  infer_instance

theorem finiteType_integralClosure_chart (hNF : Desingularization.FunctorialResolution.Ingredients.NormalizationFinite.{u}) (k : Type u) {R L : Type u} [Field k] [PerfectField k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [CommRing L] [IsReduced L] [Algebra R L] (f : R)
    [IsLocalization.Away f L] (S : Subalgebra R L) (hS : S.FG) :
    letI : Algebra k ((integralClosure S L).restrictScalars R) :=
      ((algebraMap R ((integralClosure S L).restrictScalars R)).comp (algebraMap k R)).toAlgebra
    Algebra.FiniteType k ((integralClosure S L).restrictScalars R) := by
  have hfin := integralClosure_chart_finite hNF k f S hS
  have h0 : (algebraMap k R).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have h1 : (algebraMap R S).FiniteType :=
    RingHom.finiteType_algebraMap.mpr ((Subalgebra.fg_iff_finiteType S).1 hS)
  have h2 : (algebraMap S (integralClosure S L)).FiniteType :=
    RingHom.Finite.finiteType (RingHom.finite_algebraMap.mpr hfin)
  have h3 : (algebraMap R ((integralClosure S L).restrictScalars R)).FiniteType := h2.comp h1
  exact h3.comp h0

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {A : Type u} [CommRing A] [Algebra k A]

theorem smooth_of_extensionData {F : GenericallySmoothFamily k B} (E : EtaleCoordinateChart F A) : Algebra.Smooth k A := by
  letI : Algebra (MvPolynomial (Fin (E.numCoords + 1)) k) A :=
    (MvPolynomial.aeval (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A)).toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin (E.numCoords + 1)) k) A := E.etale_coordinates
  haveI : IsScalarTower k (MvPolynomial (Fin (E.numCoords + 1)) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (MvPolynomial.aeval_C _ r).symm
  haveI : Algebra.Smooth k (MvPolynomial (Fin (E.numCoords + 1)) k) := {}
  exact Algebra.Smooth.comp k (MvPolynomial (Fin (E.numCoords + 1)) k) A

theorem smooth_away_parameter (F : GenericallySmoothFamily k B) : Algebra.Smooth k (Localization.Away F.parameter) := by
  letI := polynomialAlgebraOf (k := k) F.parameter
  haveI : Algebra.Smooth k[X] (Localization.Away F.parameter) := F.smooth_away_parameter
  haveI : IsScalarTower k k[X] (Localization.Away F.parameter) := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k[X] B (Localization.Away F.parameter),
      IsScalarTower.algebraMap_apply k B (Localization.Away F.parameter)]
    congr 1
    exact (Polynomial.aeval_C F.parameter r).symm
  haveI : Algebra.Smooth k k[X] := {}
  exact Algebra.Smooth.comp k k[X] _

theorem isIntegrallyClosed_away_of_smooth {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] (x : R) :
    IsIntegrallyClosed (Localization.Away x) := by
  haveI : Algebra.Smooth R (Localization.Away x) := Algebra.Smooth.of_isLocalization_Away x
  haveI : Algebra.Smooth k (Localization.Away x) := Algebra.Smooth.comp k R _
  exact isIntegrallyClosed_of_smooth k _

theorem isIntegrallyClosed_away_parameter_mul (F : GenericallySmoothFamily k B) (b : B) : IsIntegrallyClosed (Localization.Away (F.parameter * b)) := by
  haveI := smooth_away_parameter F
  let C := Localization.Away F.parameter
  let L := Localization.Away (algebraMap B C b)
  haveI : IsIntegrallyClosed L := isIntegrallyClosed_away_of_smooth (k := k) (algebraMap B C b)
  haveI : IsLocalization.Away (F.parameter * b) L := IsLocalization.Away.mul' C L F.parameter b
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv (Submonoid.powers (F.parameter * b)) L (Localization.Away (F.parameter * b))).toRingEquiv

end Desingularization.FunctorialResolution.FormalTubes.NormalCharts

namespace Desingularization.FunctorialResolution.FormalTubes

open Desingularization.FunctorialResolution.FormalTubes.NormalCharts Desingularization.FunctorialResolution.FormalTubes.NoetherianCharts

theorem chartsFiniteTypeAndNormal : ChartsFiniteTypeNormal.{u} := by
  intro k B _ _ _ _ F A _ _ E N M₄ M δ
  haveI : Algebra.FiniteType k A := finiteType_of_etaleCoordinateChart E
  haveI : IsReduced A := isReduced_of_etaleCoordinateChart E
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Algebra.FiniteType k B := finiteType_of_genericallySmoothFamily F
  haveI : IsReduced B := F.reduced
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  haveI := smooth_of_extensionData E
  haveI : IsIntegrallyClosed (Localization.Away (E.parameter * δ)) := isIntegrallyClosed_away_of_smooth (k := k) (E.parameter * δ)
  haveI : IsIntegrallyClosed (Localization.Away (F.parameter * E.restriction δ)) := isIntegrallyClosed_away_parameter_mul F (E.restriction δ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [EtaleCoordinateChart.ambientChart]
    refine finiteType_integralClosure_chart Desingularization.FunctorialResolution.FiniteNormalization.finite_integralClosure_of_finiteType k (E.parameter * δ) _ ?_
    rw [Algebra.adjoin_union, Algebra.adjoin_union]
    refine ((fg_adjoin_image_of_additive _ _ ?_ ?_).sup (fg_adjoin_image_of_additive _ _ ?_ ?_)).sup (fg_adjoin_image_of_additive _ _ ?_ ?_)
    all_goals intros; simp only [add_mul, map_add, map_mul]; try ring
  · dsimp only [EtaleCoordinateChart.ambientChart]
    refine isIntegrallyClosed_chart _ E.parameter ?_ ?_
    · have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (E.parameter * δ)) (E.parameter * δ)
      rw [map_mul] at this
      exact isUnit_of_mul_isUnit_left this
    · intro l
      obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (E.parameter * δ) l
      refine ⟨n * (F.fittingExponent + 2), ?_⟩
      have hmul := IsLocalization.Away.mul_invSelf (S := Localization.Away (E.parameter * δ)) (E.parameter * δ)
      have hj : E.parameter ^ (F.fittingExponent + 1) ∈ E.jacobianIdeal N := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      have key : algebraMap A (Localization.Away (E.parameter * δ)) E.parameter ^ (n * (F.fittingExponent + 2)) * l =
          algebraMap A _ a * (algebraMap A _ (E.parameter ^ (F.fittingExponent + 1) * E.parameter) *
            IsLocalization.Away.invSelf (S := Localization.Away (E.parameter * δ)) (E.parameter * δ)) ^ n := by
        rw [← ha]
        simp only [map_mul, map_pow] at hmul ⊢
        calc _ = algebraMap A (Localization.Away (E.parameter * δ)) E.parameter ^ (n * (F.fittingExponent + 2)) * l *
              (algebraMap A _ E.parameter * algebraMap A _ δ *
                IsLocalization.Away.invSelf (S := Localization.Away (E.parameter * δ)) (E.parameter * δ)) ^ n := by
              rw [hmul, one_pow, mul_one]
          _ = _ := by ring
      rw [key]
      refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin ?_) n)
      · exact Subalgebra.algebraMap_mem _ a
      · exact Or.inl (Or.inr ⟨_, hj, rfl⟩)
  · dsimp only [EtaleCoordinateChart.fittingChart]
    refine finiteType_integralClosure_chart Desingularization.FunctorialResolution.FiniteNormalization.finite_integralClosure_of_finiteType k (F.parameter * E.restriction δ) _ ?_
    refine fg_adjoin_image_of_additive _ _ ?_ ?_
    all_goals intros; simp only [add_mul, map_add, map_mul]; try ring
  · dsimp only [EtaleCoordinateChart.fittingChart]
    refine isIntegrallyClosed_chart _ F.parameter ?_ ?_
    · have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (F.parameter * E.restriction δ)) (F.parameter * E.restriction δ)
      rw [map_mul] at this
      exact isUnit_of_mul_isUnit_left this
    · intro l
      obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (F.parameter * E.restriction δ) l
      refine ⟨n * (F.fittingExponent + 1), ?_⟩
      have hmul := IsLocalization.Away.mul_invSelf (S := Localization.Away (F.parameter * E.restriction δ)) (F.parameter * E.restriction δ)
      have key : algebraMap B (Localization.Away (F.parameter * E.restriction δ)) F.parameter ^ (n * (F.fittingExponent + 1)) * l =
          algebraMap B _ b * (algebraMap B _ (F.parameter ^ F.fittingExponent * F.parameter) *
            IsLocalization.Away.invSelf (S := Localization.Away (F.parameter * E.restriction δ)) (F.parameter * E.restriction δ)) ^ n := by
        rw [← hb]
        simp only [map_mul, map_pow] at hmul ⊢
        calc _ = algebraMap B (Localization.Away (F.parameter * E.restriction δ)) F.parameter ^ (n * (F.fittingExponent + 1)) * l *
              (algebraMap B _ F.parameter * algebraMap B _ (E.restriction δ) *
                IsLocalization.Away.invSelf (S := Localization.Away (F.parameter * E.restriction δ)) (F.parameter * E.restriction δ)) ^ n := by
              rw [hmul, one_pow, mul_one]
          _ = _ := by ring
      rw [key]
      refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin ?_) n)
      · exact Subalgebra.algebraMap_mem _ b
      · exact ⟨_, F.parameter_pow_mem_fittingIdeal, rfl⟩

end Desingularization.FunctorialResolution.FormalTubes
