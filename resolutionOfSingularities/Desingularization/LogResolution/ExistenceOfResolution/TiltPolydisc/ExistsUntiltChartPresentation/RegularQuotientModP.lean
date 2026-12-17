import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.RegularSystemOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.CoordinatePolynomialRing
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.CoordinateQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.RegularQuotientModP
section
section
open IsLocalRing
universe u

section
variable {n : ℕ} {S : Type u} [CommRing S] (p : ℕ) [hp : Fact p.Prime] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.natCast_p_eq_zero_quotient : ((p : ℕ) : S ⧸ Ideal.span {(p : S)}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : S)}))]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.zmodToQuotient [Nontrivial (S ⧸ Ideal.span {(p : S)})] :
    ULift.{u} (ZMod p) →+* (S ⧸ Ideal.span {(p : S)}) :=
  haveI : CharP (S ⧸ Ideal.span {(p : S)}) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.natCast_p_eq_zero_quotient p)
  (ZMod.castHom (dvd_refl p) _).comp ULift.ringEquiv.toRingHom

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.coordPolynomialToQuotient [Nontrivial (S ⧸ Ideal.span {(p : S)})] : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n →+* (S ⧸ Ideal.span {(p : S)}) :=
  MvPolynomial.eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.zmodToQuotient p) (fun j => Ideal.Quotient.mk _ (C.coord j.down))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.reduceModP : MvPolynomial (Fin n) ℤ →+* _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun i => MvPolynomial.X (ULift.up i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.reduceModP_surjective : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.reduceModP (n := n) p) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨MvPolynomial.C (a.down.val : ℤ), ?_⟩
    have ha : a = ((a.down.val : ℕ) : ULift (ZMod p)) :=
      ULift.ext (by rw [ULift.down_natCast, ZMod.natCast_zmod_val])
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.reduceModP, MvPolynomial.eval₂Hom_C, eq_intCast, Int.cast_natCast]
    conv_rhs => rw [ha]
    exact (map_natCast _ _).symm
  | add f g hf hg =>
    obtain ⟨f', rfl⟩ := hf
    obtain ⟨g', rfl⟩ := hg
    exact ⟨f' + g', map_add _ _ _⟩
  | mul_X f j hf =>
    obtain ⟨f', rfl⟩ := hf
    exact ⟨f' * MvPolynomial.X j.down, by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.reduceModP]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.coordPolynomialToQuotient_reduceModP [Nontrivial (S ⧸ Ideal.span {(p : S)})] (x : MvPolynomial (Fin n) ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.coordPolynomialToQuotient p C (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.reduceModP p x) = Ideal.Quotient.mk _ (C.τ x) := by
  have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.coordPolynomialToQuotient p C).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.reduceModP p) = (Ideal.Quotient.mk _).comp C.τ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact congrArg (fun f : ℤ →+* (S ⧸ Ideal.span {(p : S)}) => f r)
        (RingHom.ext_int (((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.coordPolynomialToQuotient p C).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.reduceModP p)).comp MvPolynomial.C)
          (((Ideal.Quotient.mk _).comp C.τ).comp MvPolynomial.C))
    · intro i
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.coordPolynomialToQuotient, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.reduceModP, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]
  exact congrArg (fun f => f x) this
end

section
variable {n : ℕ} {S : Type u} [CommRing S] (p : ℕ) [hp : Fact p.Prime] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.natCast_p_eq_zero_coordPolynomial : ((p : ℕ) : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n) = 0 := by
  rw [← map_natCast (MvPolynomial.C : ULift.{u} (ZMod p) →+* MvPolynomial (ULift (Fin n)) (ULift.{u} (ZMod p)))]
  have : ((p : ℕ) : ULift.{u} (ZMod p)) = 0 := ULift.ext (by simp)
  rw [this, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.etale_quotient_p [Nontrivial (S ⧸ Ideal.span {(p : S)})]
    (hft : (Int.castRingHom (S ⧸ Ideal.span {(p : S)})).FiniteType) :
    letI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.coordPolynomialToQuotient p C).toAlgebra
    Algebra.Etale (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n) (S ⧸ Ideal.span {(p : S)}) := by
  classical
  let _ : Algebra (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n) (S ⧸ Ideal.span {(p : S)}) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.coordPolynomialToQuotient p C).toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℤ) (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.reduceModP p).toAlgebra
  have hFE : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  have hsc : IsScalarTower (MvPolynomial (Fin n) ℤ) (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n)
      (S ⧸ Ideal.span {(p : S)}) :=
    IsScalarTower.of_algebraMap_eq (fun x => (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.coordPolynomialToQuotient_reduceModP p C x).symm)
  have hU : Algebra.FormallyUnramified (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n)
      (S ⧸ Ideal.span {(p : S)}) :=
    Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial (Fin n) ℤ) _ _
  have hS : Algebra.FormallySmooth (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n)
      (S ⧸ Ideal.span {(p : S)}) := by
    refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI g => ?_
    letI : Algebra (MvPolynomial (Fin n) ℤ) B :=
      ((algebraMap (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n) B).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.reduceModP p)).toAlgebra
    haveI : IsScalarTower (MvPolynomial (Fin n) ℤ) (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n) B :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let g' : S →ₐ[MvPolynomial (Fin n) ℤ] B ⧸ I :=
      (g.restrictScalars (MvPolynomial (Fin n) ℤ)).comp
        (Ideal.Quotient.mkₐ (MvPolynomial (Fin n) ℤ) (Ideal.span {(p : S)}))
    obtain ⟨f', hf'⟩ := Algebra.FormallySmooth.comp_surjective (MvPolynomial (Fin n) ℤ) S I hI g'
    have hp0 : f' (p : S) = 0 := by
      rw [map_natCast, ← map_natCast (algebraMap (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n) B),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.natCast_p_eq_zero_coordPolynomial, map_zero]
    have hker : ∀ a ∈ Ideal.span {(p : S)}, f'.toRingHom a = 0 := by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp [hp0]
    let f0 : (S ⧸ Ideal.span {(p : S)}) →+* B := Ideal.Quotient.lift _ f'.toRingHom hker
    have hf0 : ∀ s, f0 (Ideal.Quotient.mk _ s) = f' s := fun s => Ideal.Quotient.lift_mk _ _ _
    let f : (S ⧸ Ideal.span {(p : S)}) →ₐ[_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n] B :=
      { f0 with
        commutes' := by
          intro r
          obtain ⟨y, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.reduceModP_surjective p r
          show f0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.coordPolynomialToQuotient p C (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.reduceModP p y)) = _
          rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.coordPolynomialToQuotient_reduceModP, hf0]
          exact f'.commutes y }
    refine ⟨f, AlgHom.ext fun x => ?_⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    have := AlgHom.congr_fun hf' s
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this ⊢
    show Ideal.Quotient.mk I (f0 (Ideal.Quotient.mk _ s)) = _
    rw [hf0, this]
    rfl
  have hFT : Algebra.FiniteType (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n)
      (S ⧸ Ideal.span {(p : S)}) := by
    have e : Int.castRingHom (S ⧸ Ideal.span {(p : S)}) =
        (algebraMap (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n) (S ⧸ Ideal.span {(p : S)})).comp
          (Int.castRingHom _) := RingHom.ext_int _ _
    rw [e] at hft
    exact RingHom.FiniteType.of_comp_finiteType hft
  exact { formallyEtale := Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.2 ⟨hU, hS⟩
          finitePresentation := (Algebra.FinitePresentation.of_finiteType).1 hFT }
end

section
variable {n : ℕ} {S : Type u} [CommRing S] (p : ℕ) [hp : Fact p.Prime] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.regular_localization_quotient_p (hft : (Int.castRingHom (S ⧸ Ideal.span {(p : S)})).FiniteType) (z : Ideal S) [z.IsPrime]
    (hpz : (p : S) ∈ z) (hxz : ∀ i ∈ C.xs, C.coord i ∈ z) :
    ∃ (hz : (z.map (Ideal.Quotient.mk (Ideal.span {(p : S)}))).IsPrime),
      letI := hz
      IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S)})))) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C.xs.card => algebraMap _ (Localization.AtPrime
        (z.map (Ideal.Quotient.mk (Ideal.span {(p : S)})))) (Ideal.Quotient.mk (Ideal.span {(p : S)})
          (C.coord (C.xs.orderEmbOfFin rfl i)))) := by
  classical
  have hkz : RingHom.ker (Ideal.Quotient.mk (Ideal.span {(p : S)})) ≤ z := by
    rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]
    exact hpz
  have hz : (z.map (Ideal.Quotient.mk (Ideal.span {(p : S)}))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hkz
  refine ⟨hz, ?_⟩
  set zb := z.map (Ideal.Quotient.mk (Ideal.span {(p : S)})) with hzb
  haveI : Nontrivial (S ⧸ Ideal.span {(p : S)}) :=
    ⟨⟨0, 1, fun h => hz.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ zb.zero_mem))⟩⟩
  letI : Algebra (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n) (S ⧸ Ideal.span {(p : S)}) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.coordPolynomialToQuotient p C).toAlgebra
  haveI : Algebra.Etale (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.CoordPolynomialRing (ULift.{u} (ZMod p)) n) (S ⧸ Ideal.span {(p : S)}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.etale_quotient_p p C hft
  haveI hreg : IsRegularLocalRing (Localization.AtPrime zb) :=
    _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isRegularLocalRing_localization_atPrime_etale (ULift.{u} (ZMod p)) n _ zb
  refine ⟨hreg, ?_⟩
  have hcoord : ∀ j, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.etaleChartCoord (ULift.{u} (ZMod p)) n (S ⧸ Ideal.span {(p : S)}) j =
      Ideal.Quotient.mk _ (C.coord j) := fun j => by
    simp [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.etaleChartCoord, RingHom.algebraMap_toAlgebra, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.coordPolynomialToQuotient]
  have hJ : ∀ j ∈ C.xs, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.etaleChartCoord (ULift.{u} (ZMod p)) n (S ⧸ Ideal.span {(p : S)}) j ∈ zb :=
    fun j hj => by
      rw [hcoord]
      exact Ideal.mem_map_of_mem _ (hxz j hj)
  set y : Fin C.xs.card → Localization.AtPrime zb := fun i => algebraMap _ (Localization.AtPrime zb)
    (Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.coord (C.xs.orderEmbOfFin rfl i))) with hydef
  have hEq : Ideal.span (Set.range y) = Ideal.map (algebraMap _ (Localization.AtPrime zb))
      (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.etaleChartCoordIdeal (ULift.{u} (ZMod p)) n (S ⧸ Ideal.span {(p : S)}) C.xs) := by
    rw [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.etaleChartCoordIdeal_eq_span_image, Ideal.map_span, Set.image_image]
    congr 1
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨C.xs.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem _ _ _, by simp only [hcoord, hydef]⟩
    · rintro ⟨j, hj, rfl⟩
      have : j ∈ Set.range (C.xs.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hj
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, by simp only [hydef, hcoord]⟩
  have hy : ∀ i, y i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime zb) := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ zb _ inferInstance).2
      (by rw [← hcoord]; exact hJ _ (Finset.orderEmbOfFin_mem _ _ _))
  haveI hq : IsRegularLocalRing (Localization.AtPrime zb ⧸ Ideal.span (Set.range y)) := by
    rw [hEq]
    exact _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isRegularLocalRing_quotient_map_etaleChartCoordIdeal (ULift.{u} (ZMod p)) n _ zb _ C.xs hJ
  have hdim : ringKrullDim (Localization.AtPrime zb ⧸ Ideal.span (Set.range y)) + (C.xs.card : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime zb) := by
    rw [hEq]
    exact _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.ringKrullDim_quotient_map_etaleChartCoordIdeal_add_card (ULift.{u} (ZMod p)) n _ zb _ C.xs hJ
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.isPartOfRegularSystemOfParameters_of_regular_quotient y hy hdim
end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.RegularQuotientModP
