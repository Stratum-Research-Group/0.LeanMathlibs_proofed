import Desingularization.FunctorialResolution.FormalTubes.FittingConditions
import Desingularization.FunctorialResolution.Ingredients.NormalizationProperties
import Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.ReducednessOfSmoothAlgebras
import Desingularization.FunctorialResolution.FiniteNormalization.FinitenessOverFiniteType
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NoetherianCharts

open Desingularization.FunctorialResolution.FormalTubes

set_option maxHeartbeats 850000 in
theorem isNoetherianRing_integralClosure (hNF : Desingularization.FunctorialResolution.Ingredients.NormalizationFinite.{u}) (k : Type u) {R L : Type u} [Field k] [PerfectField k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [CommRing L] [IsReduced L] [Algebra R L] (f : R)
    [IsLocalization.Away f L] (S : Subalgebra R L) (hS : S.FG) :
    IsNoetherianRing (integralClosure S L) := by
  classical
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  letI : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  haveI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType R S := (Subalgebra.fg_iff_finiteType S).mp hS
  haveI : Algebra.FiniteType k S :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k R) (inferInstance : Algebra.FiniteType R S)
  haveI : IsReduced S := isReduced_of_injective S.val Subtype.val_injective
  haveI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  haveI hfin : Module.Finite S (integralClosure S (FractionRing S)) := hNF k S
  
  have hunit : ∀ n : ℕ, IsUnit (algebraMap R L (f ^ n)) := fun n => by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit f).pow n
  have hnzd : ∀ n : ℕ, algebraMap R S (f ^ n) ∈ nonZeroDivisors S := by
    intro n
    have key : ∀ x : S, x * algebraMap R S (f ^ n) = 0 → x = 0 := by
      intro x hx
      apply Subtype.val_injective
      have h1 : (x : L) * algebraMap R L (f ^ n) = 0 := congrArg Subtype.val hx
      exact (hunit n).mul_left_eq_zero.mp h1
    exact mem_nonZeroDivisors_iff.mpr ⟨fun x hx => key x (by rwa [mul_comm] at hx), key⟩
  
  let g : R →+* FractionRing S := (algebraMap S (FractionRing S)).comp (algebraMap R S)
  have hg : ∀ y : Submonoid.powers f, IsUnit (g y) := by
    rintro ⟨y, n, rfl⟩
    exact IsLocalization.map_units (FractionRing S) (⟨algebraMap R S (f ^ n), hnzd n⟩ : nonZeroDivisors S)
  let ψ : L →+* FractionRing S := IsLocalization.lift (M := Submonoid.powers f) (S := L) hg
  have hψS : ∀ s : S, ψ (s : L) = algebraMap S (FractionRing S) s := by
    intro s
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers f) (s : L)
    dsimp only at hrm
    have hS' : s * algebraMap R S m = algebraMap R S r := Subtype.val_injective hrm
    apply (hg m).mul_left_injective
    calc ψ (s : L) * g m = ψ ((s : L) * algebraMap R L m) := by
          rw [map_mul, IsLocalization.lift_eq (M := Submonoid.powers f) (S := L) hg]
      _ = g r := by rw [hrm, IsLocalization.lift_eq (M := Submonoid.powers f) (S := L) hg]
      _ = algebraMap S (FractionRing S) s * g m := by
          simp only [g, RingHom.comp_apply]
          rw [← map_mul, hS']
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers f) x
    dsimp only at hrm
    have h1 : algebraMap S (FractionRing S) (algebraMap R S r) = 0 := by
      show g r = 0
      rw [← IsLocalization.lift_eq (M := Submonoid.powers f) (S := L) hg r]
      change ψ (algebraMap R L r) = 0
      rw [← hrm, map_mul, hx, zero_mul]
    have h2 : algebraMap R S r = 0 :=
      IsFractionRing.injective S (FractionRing S) (by rw [h1, map_zero])
    have h3 : algebraMap R L r = 0 := congrArg Subtype.val h2
    obtain ⟨n, hn⟩ := m.2
    have hn' : f ^ n = (m : R) := hn
    have h4 : x * algebraMap R L (f ^ n) = 0 := by rw [hn', hrm, h3]
    exact (hunit n).mul_left_eq_zero.mp h4
  let ψA : L →ₐ[S] FractionRing S := { ψ with commutes' := fun s => hψS s }
  let Φ : integralClosure S L →ₗ[S] integralClosure S (FractionRing S) :=
    { toFun := fun x => ⟨ψA x, IsIntegral.map ψA x.2⟩
      map_add' := fun x y => Subtype.ext (map_add ψA (x : L) y)
      map_smul' := fun c x => Subtype.ext (map_smul ψA c (x : L)) }
  have hΦ : Function.Injective Φ := fun x y h =>
    Subtype.ext (hψinj (congrArg Subtype.val h))
  let C := integralClosure S L
  letI : CommRing C := C.toCommRing
  let aSC : Algebra S C := C.algebra
  letI : Algebra S C := aSC
  letI : Module S C := aSC.toModule
  letI : Module.Finite S C := Module.Finite.of_injective Φ hΦ
  let nSC : IsNoetherian S C := isNoetherian_of_isNoetherianRing_of_finite S C
  let cModule : Module C C := @Semiring.toModule C C.toSemiring
  letI : SMul S C := aSC.toSMul
  letI : SMul C C := cModule.toSMul
  let tower : @IsScalarTower S C C aSC.toSMul cModule.toSMul aSC.toSMul := by
    constructor
    intro a b d
    change (algebraMap S C a * b) * d = algebraMap S C a * (b * d)
    exact mul_assoc _ _ _
  have nCC : IsNoetherian C C :=
    @isNoetherian_of_tower S C C S.toSemiring C.toSemiring C.toAddCommMonoid
      aSC.toSMul cModule aSC.toModule tower nSC
  exact isNoetherianRing_iff.mpr nCC

theorem isNoetherianRing_integralClosure_restrictScalars (hNF : Desingularization.FunctorialResolution.Ingredients.NormalizationFinite.{u}) (k : Type u) {R L : Type u} [Field k] [PerfectField k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [CommRing L] [IsReduced L] [Algebra R L] (f : R)
    [IsLocalization.Away f L] (S : Subalgebra R L) (hS : S.FG) :
    IsNoetherianRing ((integralClosure S L).restrictScalars R) := by
  exact isNoetherianRing_integralClosure hNF k f S hS

theorem fg_adjoin_image_of_additive {R L : Type u} [CommRing R] [IsNoetherianRing R] [CommRing L] [Algebra R L]
    (I : Ideal R) (Fm : R → L) (hadd : ∀ x y, Fm (x + y) = Fm x + Fm y)
    (hmul : ∀ r x, Fm (r * x) = algebraMap R L r * Fm x) :
    (Algebra.adjoin R {x | ∃ i ∈ I, x = Fm i}).FG := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  have h0 : Fm 0 = 0 := by simpa using hadd 0 0
  refine ⟨s.image Fm, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have hiI : i ∈ I := by
      rw [← hs]
      exact Submodule.subset_span (Finset.mem_coe.mpr hi)
    exact Algebra.subset_adjoin ⟨i, hiI, rfl⟩
  · apply Algebra.adjoin_le
    rintro x ⟨i, hi, rfl⟩
    rw [← hs] at hi
    induction hi using Submodule.span_induction with
    | mem y hy =>
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem Fm (Finset.mem_coe.mp hy)))
    | zero =>
      rw [h0]
      exact Subalgebra.zero_mem _
    | add y z _ _ hy hz =>
      rw [hadd]
      exact Subalgebra.add_mem _ hy hz
    | smul a y _ hy =>
      rw [smul_eq_mul, hmul]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) hy

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {A : Type u} [CommRing A] [Algebra k A]

theorem finiteType_of_genericallySmoothFamily (F : GenericallySmoothFamily k B) : Algebra.FiniteType k B := by
  obtain ⟨b, -, -, -, -, hft, -, -, -⟩ := F
  letI : Algebra k[X] B := polynomialAlgebraOf b
  haveI : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap k B c = Polynomial.aeval b (Polynomial.C c)
    rw [Polynomial.aeval_C]
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k k[X]) hft

theorem finiteType_of_etaleCoordinateChart {F : GenericallySmoothFamily k B} (E : EtaleCoordinateChart F A) : Algebra.FiniteType k A := by
  obtain ⟨p, n, c, -, -, het, -, -, -, -, -⟩ := E
  letI : Algebra (MvPolynomial (Fin (n + 1)) k) A :=
    (MvPolynomial.aeval (Fin.cons p c : Fin (n + 1) → A)).toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin (n + 1)) k) A := het
  haveI : IsScalarTower k (MvPolynomial (Fin (n + 1)) k) A := IsScalarTower.of_algebraMap_eq fun x => by
    show algebraMap k A x = MvPolynomial.aeval (Fin.cons p c : Fin (n + 1) → A) (MvPolynomial.C x)
    rw [MvPolynomial.aeval_C]
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin (n + 1)) k))
    (inferInstance : Algebra.FiniteType (MvPolynomial (Fin (n + 1)) k) A)

theorem isReduced_of_etaleCoordinateChart {F : GenericallySmoothFamily k B} (E : EtaleCoordinateChart F A) : IsReduced A := by
  obtain ⟨p, n, c, -, -, het, -, -, -, -, -⟩ := E
  letI : Algebra (MvPolynomial (Fin (n + 1)) k) A :=
    (MvPolynomial.aeval (Fin.cons p c : Fin (n + 1) → A)).toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin (n + 1)) k) A := het
  exact Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.isReduced_of_etale
    (P := MvPolynomial (Fin (n + 1)) k)

end Desingularization.FunctorialResolution.FormalTubes.NoetherianCharts

namespace Desingularization.FunctorialResolution.FormalTubes

open Desingularization.FunctorialResolution.FormalTubes.NoetherianCharts

theorem charts_isNoetherianRing_of_normalization_finite (hNF : Desingularization.FunctorialResolution.Ingredients.NormalizationFinite.{u}) : ChartsNoetherian.{u} := by
  intro k B _ _ _ _ F A _ _ E N M₄ M g J
  haveI : Algebra.FiniteType k B := finiteType_of_genericallySmoothFamily F
  haveI : Algebra.FiniteType k A := finiteType_of_etaleCoordinateChart E
  haveI : IsReduced A := isReduced_of_etaleCoordinateChart E
  haveI : IsReduced B := F.4
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  unfold EtaleCoordinateChart.ambientChartAt EtaleCoordinateChart.fittingChartAt
    EtaleCoordinateChart.ambientChart EtaleCoordinateChart.fittingChart
  dsimp only
  constructor
  · refine isNoetherianRing_integralClosure_restrictScalars hNF k (E.parameter * E.jacobianDet g J) _ ?_
    rw [Algebra.adjoin_union, Algebra.adjoin_union]
    refine (Subalgebra.FG.sup ?_ ?_).sup ?_
    · refine fg_adjoin_image_of_additive _ _ (fun x y => ?_) (fun r x => ?_)
      · simp only [add_mul, map_add]
      · simp only [map_mul]
        ring
    · refine fg_adjoin_image_of_additive _ _ (fun x y => ?_) (fun r x => ?_)
      · simp only [add_mul, map_add]
      · simp only [map_mul]
        ring
    · refine fg_adjoin_image_of_additive _ _ (fun x y => ?_) (fun r x => ?_)
      · simp only [add_mul, map_add]
      · simp only [map_mul]
        ring
  · refine isNoetherianRing_integralClosure_restrictScalars hNF k
      (F.parameter * E.restriction (E.jacobianDet g J)) _ ?_
    refine fg_adjoin_image_of_additive _ _ (fun x y => ?_) (fun r x => ?_)
    · simp only [add_mul, map_add]
    · simp only [map_mul]
      ring

theorem charts_isNoetherianRing : ChartsNoetherian.{u} := by
  exact charts_isNoetherianRing_of_normalization_finite
    Desingularization.FunctorialResolution.FiniteNormalization.finite_integralClosure_of_finiteType

end Desingularization.FunctorialResolution.FormalTubes
