import Desingularization.FunctorialResolution.PluckerQuotient.OrbitSeparatingFamily.LocalizedQuotient
import Desingularization.FunctorialResolution.SmoothnessOfRegularAlgebras.OverPerfectFields
import Desingularization.FunctorialResolution.RegularityAndDifferentials.FreeDifferentials
import Desingularization.FunctorialResolution.DifferentialsUnderSmoothMaps
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix Desingularization.FunctorialResolution.PluckerCoordinates Desingularization.FunctorialResolution.OrbitSeparation Desingularization.FunctorialResolution.GroupoidSmoothness
open scoped TensorProduct

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] {r : ℕ}

lemma frameDenominator_ne_zero (f : R) (hf : f ≠ 0) : frameDenominator R r f ≠ 0 := by
  have hdet : (of fun i j => (MvPolynomial.X (some (i, j)) : MvPolynomial (Option (Fin r × Fin r)) R)).det ≠ 0 := by
    have hinj := MvPolynomial.rename_injective (R := R) (some : Fin r × Fin r → Option (Fin r × Fin r)) (Option.some_injective _)
    have key : (of fun i j => (MvPolynomial.X (some (i, j)) : MvPolynomial (Option (Fin r × Fin r)) R)) =
        (MvPolynomial.rename (R := R) (some : Fin r × Fin r → Option (Fin r × Fin r))).toRingHom.mapMatrix
          (Matrix.mvPolynomialX (Fin r) (Fin r) R) := by
      ext i j; simp [Matrix.mvPolynomialX]
    rw [key, ← RingHom.map_det]
    intro h0
    apply Matrix.det_mvPolynomialX_ne_zero (Fin r) R
    apply hinj
    simpa using h0
  simp only [frameDenominator]
  exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) hdet) (by simpa using hf)

instance isDomain_frameCoordinateRing (f : R) [NeZero f] : IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (frameDenominator_ne_zero f (NeZero.ne f)))

namespace OrbitSeparatingFamily

variable {e' : Fin r → ℕ} {I : Ideal (FrameGroupoidRing k R r)} {f₀ : R} (d : OrbitSeparatingFamily k R r e' I f₀)

lemma isScalarTower_imageChart_frameChart (f : R) (h : MvPolynomial (Fin d.pluckerDim) k) :
    letI := (localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h).toAlgebra
    IsScalarTower k (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h) := by
  let _ := (localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h).toAlgebra
  exact IsScalarTower.of_algebraMap_eq (fun c => (d.localizedMap_algebraMap f h c).symm)

instance finiteType_imageChart (f : R) (h : MvPolynomial (Fin d.pluckerDim) k) : Algebra.FiniteType k (d.LocalizedQuotientRing f h) := by
  have h1 : Algebra.FiniteType k (QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent) := inferInstance
  have hfp : Algebra.FinitePresentation (QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent) (d.LocalizedQuotientRing f h) :=
    IsLocalization.Away.finitePresentation (Ideal.Quotient.mk (baseIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) h)
  exact Algebra.FiniteType.trans (S := QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent) h1 inferInstance

instance finiteType_frameChart (f : R) (h : MvPolynomial (Fin d.pluckerDim) k) : Algebra.FiniteType k (d.LocalizedOrbitRing f h) := by
  have hfp : Algebra.FinitePresentation (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (d.LocalizedOrbitRing f h) :=
    IsLocalization.Away.finitePresentation (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent (Ideal.Quotient.mk _ h))
  exact Algebra.FiniteType.trans (S := _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) inferInstance inferInstance

lemma finitePresentation_chartMap (f : R) (h : MvPolynomial (Fin d.pluckerDim) k) :
    letI := (localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h).toAlgebra
    Algebra.FinitePresentation (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h) := by
  let _ := (localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h).toAlgebra
  have _ := d.isScalarTower_imageChart_frameChart f h
  have _ : IsNoetherianRing (d.LocalizedQuotientRing f h) := Algebra.FiniteType.isNoetherianRing k _
  have _ : Algebra.FiniteType (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

theorem smooth_chartMap (hsE : (sourceAway k R r I f₀).Smooth) {f : R} (hff : d.pluckerUnitElement ∣ f)
    (hflat : (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent).Flat) (h : MvPolynomial (Fin d.pluckerDim) k) (hh : h ∈ saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) :
    (localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h).Smooth := by
  let _ := (localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h).toAlgebra
  have _ := d.finitePresentation_chartMap f h
  have _ : Module.FaithfullyFlat (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h) :=
    localizedMap_faithfullyFlat hflat h hh
  have _ : Algebra.FormallySmooth (d.LocalizedOrbitRing f h)
      (d.LocalizedOrbitRing f h ⊗[d.LocalizedQuotientRing f h] d.LocalizedOrbitRing f h) :=
    d.formallySmooth_localized hsE hff h
  have _ : Algebra.Smooth (d.LocalizedOrbitRing f h)
      (d.LocalizedOrbitRing f h ⊗[d.LocalizedQuotientRing f h] d.LocalizedOrbitRing f h) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat (d.LocalizedOrbitRing f h)

instance smooth_frameChart [Algebra.Smooth k R] (f : R) (h : MvPolynomial (Fin d.pluckerDim) k) : Algebra.Smooth k (d.LocalizedOrbitRing f h) := by
  haveI : Algebra.Smooth R (FramePolynomialRing R r) := ⟨inferInstance, inferInstance⟩
  haveI : Algebra.Smooth k (FramePolynomialRing R r) := Algebra.Smooth.comp k R (FramePolynomialRing R r)
  haveI : Algebra.Smooth (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) := Algebra.Smooth.of_isLocalization_Away (frameDenominator R r f)
  haveI : Algebra.Smooth k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) := Algebra.Smooth.comp k (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)
  haveI : Algebra.Smooth (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (d.LocalizedOrbitRing f h) :=
    Algebra.Smooth.of_isLocalization_Away (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent (Ideal.Quotient.mk _ h))
  exact Algebra.Smooth.comp k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (d.LocalizedOrbitRing f h)

theorem smooth_imageChart [PerfectField k] [Algebra.Smooth k R] (hsE : (sourceAway k R r I f₀).Smooth) {f : R} (hf : f ≠ 0)
    (hff : d.pluckerUnitElement ∣ f) (hflat : (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent).Flat) (h : MvPolynomial (Fin d.pluckerDim) k)
    (hh : h ∈ saturatedIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) : Algebra.Smooth k (d.LocalizedQuotientRing f h) := by
  have _ : NeZero f := ⟨hf⟩
  let _ := (localizedMap (k := k) (f := f) (κ := d.pluckerPolynomial) (N := d.pluckerDetExponent) h).toAlgebra
  have _ : Algebra.Smooth (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h) := d.smooth_chartMap hsE hff hflat h hh
  have _ := d.isScalarTower_imageChart_frameChart f h
  have _ : IsReduced (QuotientRing (k := k) f d.pluckerPolynomial d.pluckerDetExponent) :=
    isReduced_of_injective (quotientAlgebraMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent)
      (coordinateMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent).kerLift_injective
  have _ : IsReduced (d.LocalizedQuotientRing f h) := inferInstance
  apply SmoothnessOfRegularAlgebras.smooth_of_regular_over_perfect k
  intro p hp
  obtain ⟨Q, hQ⟩ := localizedMap_surjective h hh ⟨p, hp⟩
  have hQp : Ideal.comap (algebraMap (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h)) Q.asIdeal = p :=
    congrArg PrimeSpectrum.asIdeal hQ
  have hfreeB := (free_differentials_smooth_ascent k k (d.LocalizedOrbitRing f h) Q.asIdeal).mpr
    (Module.Free.of_subsingleton _ _)
  have hfreeA := (free_differentials_smooth_ascent k (d.LocalizedQuotientRing f h) (d.LocalizedOrbitRing f h) Q.asIdeal).mp hfreeB
  subst hQp
  exact RegularityAndDifferentials.isRegularLocalRing_of_free_differentials k _ _ hfreeA

end OrbitSeparatingFamily

variable (f : R) {L : ℕ} (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ)

theorem coordinatePoint_mem_image (hflat : (quotientAlgebraMap (k := k) f κ N).Flat) {D : Type u} [CommRing D] [Algebra k D] (σ : R →ₐ[k] D)
    (g : GL (Fin r) D) (l : Dˣ) (hf : IsUnit (σ f)) :
    _root_.Desingularization.FunctorialResolution.GroupoidQuotient.PointOfIdeals (baseIdeal (k := k) f κ N) (saturatedIdeal (k := k) f κ N) (fun i => (l : D) * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N σ g i) := by
  have hcomp := frameEval_comp_coordinateMap (k := k) κ N σ g l hf
  refine ⟨fun a ha => ?_, ?_⟩
  · rw [← hcomp, AlgHom.comp_apply]
    have ha' : coordinateMap (k := k) f κ N a = 0 := RingHom.mem_ker.mp ha
    rw [ha', map_zero]
  · by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let qM : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) :=
      ⟨Ideal.comap (frameEval f σ g l hf).toRingHom m, Ideal.comap_isPrime _ _⟩
    have hmem : PrimeSpectrum.comap (quotientAlgebraMap (k := k) f κ N) qM ∈ imageLocus (k := k) f κ N := ⟨qM, rfl⟩
    have hsat : saturatedIdeal (k := k) f κ N ≤
        Ideal.comap (MvPolynomial.aeval (fun i => (l : D) * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N σ g i)).toRingHom m :=
      Ideal.map_le_iff_le_comap.mp hle
    have hvan : ((PrimeSpectrum.vanishingIdeal (imageLocus (k := k) f κ N)ᶜ : Ideal (QuotientRing (k := k) f κ N)) : Set (QuotientRing (k := k) f κ N)) ⊆
        (PrimeSpectrum.comap (quotientAlgebraMap (k := k) f κ N) qM).asIdeal := by
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hy : y ∈ saturatedIdeal (k := k) f κ N := hx
      have hy' := hsat hy
      rw [Ideal.mem_comap] at hy'
      show (frameEval f σ g l hf) (coordinateMap (k := k) f κ N y) ∈ m
      rw [← AlgHom.comp_apply, hcomp]
      exact hy'
    have hcl : PrimeSpectrum.comap (quotientAlgebraMap (k := k) f κ N) qM ∈ closure (imageLocus (k := k) f κ N)ᶜ := by
      rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
      exact hvan
    rw [(isOpen_imageLocus (k := k) f κ N hflat).isClosed_compl.closure_eq] at hcl
    exact hcl hmem

end

end Desingularization.FunctorialResolution.PluckerQuotient
