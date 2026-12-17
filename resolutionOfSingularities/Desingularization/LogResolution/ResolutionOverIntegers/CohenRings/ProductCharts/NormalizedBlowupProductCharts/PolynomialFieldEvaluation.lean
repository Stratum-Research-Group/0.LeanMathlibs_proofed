import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.PolynomialLocalizationDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.ResidueEvaluation

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {m : ℕ} {t : Fin m → Λ} {N : ℕ}

noncomputable def evalResidues (Q : UntiltPoint Vp Λ K t) (c : Fin N → UntiltField Vp Q.ξ) : MvPolynomial (Fin N) Q.R →+* UntiltField Vp Q.ξ :=
  eval₂Hom (Q.η : Q.R →+* UntiltField Vp Q.ξ) c

noncomputable def evalAt (ι : K →ₐ[Λ] K') (z : Fin N → K') (Q : UntiltPoint Vp Λ K t) : MvPolynomial (Fin N) Q.R →+* K' :=
  eval₂Hom (ι.toRingHom.comp (algebraMap Q.R K)) z

noncomputable def toFieldRange (ι : K →ₐ[Λ] K') (Q : UntiltPoint Vp Λ K t) : Q.R →+* ι.toRingHom.fieldRange :=
  RingHom.codRestrict (ι.toRingHom.comp (algebraMap Q.R K)) ι.toRingHom.fieldRange
    (fun _ => RingHom.mem_fieldRange_self _ _)

theorem toFieldRange_injective (ι : K →ₐ[Λ] K') (Q : UntiltPoint Vp Λ K t) : Function.Injective (toFieldRange ι Q) := by
  intro a b h
  have h1 : ι (a : K) = ι (b : K) := congrArg Subtype.val h
  exact Subtype.ext (ι.toRingHom.injective h1)

theorem evalAt_eq_aeval_map (ι : K →ₐ[Λ] K') (z : Fin N → K') (Q : UntiltPoint Vp Λ K t) (f : MvPolynomial (Fin N) Q.R) :
    evalAt ι z Q f = aeval z (map (toFieldRange ι Q) f) := by
  rw [aeval_def, eval₂_map]
  rfl

theorem evalAt_injective (ι : K →ₐ[Λ] K') (z : Fin N → K') (Q : UntiltPoint Vp Λ K t)
    (hz : AlgebraicIndependent ι.toRingHom.fieldRange z) : Function.Injective (evalAt ι z Q) := by
  intro a b h
  rw [evalAt_eq_aeval_map, evalAt_eq_aeval_map] at h
  exact map_injective _ (toFieldRange_injective ι Q) (hz h)

theorem evalAt_C (ι : K →ₐ[Λ] K') (z : Fin N → K') (Q : UntiltPoint Vp Λ K t) (f : Q.R) : evalAt ι z Q (C f) = ι (f : K) := by
  simp [evalAt]

theorem evalAt_X (ι : K →ₐ[Λ] K') (z : Fin N → K') (Q : UntiltPoint Vp Λ K t) (i : Fin N) : evalAt ι z Q (X i) = z i := by
  simp [evalAt]

theorem evalResidues_C (Q : UntiltPoint Vp Λ K t) (c : Fin N → UntiltField Vp Q.ξ) (f : Q.R) : evalResidues Q c (C f) = Q.η f := by
  simp [evalResidues]

theorem evalResidues_X (Q : UntiltPoint Vp Λ K t) (c : Fin N → UntiltField Vp Q.ξ) (i : Fin N) : evalResidues Q c (X i) = c i := by
  simp [evalResidues]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {m : ℕ} {t : Fin m → Λ} {N : ℕ} (ι : K →ₐ[Λ] K') (z : Fin N → K') (Q : UntiltPoint Vp Λ K t) [IsDomain (UntiltRing Vp Q.ξ)] (c : Fin N → UntiltField Vp Q.ξ)
  (hz : AlgebraicIndependent ι.toRingHom.fieldRange z)

theorem ker_evalResidues_isPrime : (RingHom.ker (evalResidues Q c)).IsPrime := RingHom.ker_isPrime _

noncomputable def evalNonvanishingSubmonoid : Submonoid (MvPolynomial (Fin N) Q.R) :=
  @Ideal.primeCompl _ _ (RingHom.ker (evalResidues Q c)) (ker_evalResidues_isPrime Q c)

omit [IsDomain (UntiltRing Vp Q.ξ)] in
theorem mem_evalNonvanishingSubmonoid_iff [IsDomain (UntiltRing Vp Q.ξ)] {g : MvPolynomial (Fin N) Q.R} : g ∈ evalNonvanishingSubmonoid Q c ↔ evalResidues Q c g ≠ 0 := by
  simp [evalNonvanishingSubmonoid, Ideal.primeCompl, RingHom.mem_ker]

abbrev EvalLocalization := Localization (evalNonvanishingSubmonoid Q c)

include hz in
theorem evalAt_ne_zero (g : evalNonvanishingSubmonoid Q c) : evalAt ι z Q g ≠ 0 := by
  intro h
  have h0 : (g : MvPolynomial (Fin N) Q.R) = 0 := evalAt_injective ι z Q hz (by rw [h, map_zero])
  exact (mem_evalNonvanishingSubmonoid_iff Q c).mp g.2 (by rw [h0, map_zero])

noncomputable def evalAtLocalization : EvalLocalization Q c →+* K' :=
  IsLocalization.lift (M := evalNonvanishingSubmonoid Q c) (g := evalAt ι z Q) (fun g => isUnit_iff_ne_zero.mpr (evalAt_ne_zero ι z Q c hz g))

noncomputable def evalResiduesLocalization : EvalLocalization Q c →+* UntiltField Vp Q.ξ :=
  IsLocalization.lift (M := evalNonvanishingSubmonoid Q c) (g := evalResidues Q c) (fun g => isUnit_iff_ne_zero.mpr ((mem_evalNonvanishingSubmonoid_iff Q c).mp g.2))

theorem evalAtLocalization_injective : Function.Injective (evalAtLocalization ι z Q c hz) := by
  rw [evalAtLocalization, IsLocalization.lift_injective_iff]
  intro x y
  have hi : Function.Injective (algebraMap (MvPolynomial (Fin N) Q.R) (EvalLocalization Q c)) :=
    IsLocalization.injective (M := evalNonvanishingSubmonoid Q c) (EvalLocalization Q c)
      (by have := ker_evalResidues_isPrime Q c; exact Ideal.primeCompl_le_nonZeroDivisors (RingHom.ker (evalResidues Q c)))
  constructor
  · intro h; rw [hi h]
  · intro h; rw [evalAt_injective ι z Q hz h]

noncomputable def extensionSupport : Subalgebra Λ K' :=
  { (evalAtLocalization ι z Q c hz).rangeS with
    algebraMap_mem' := fun a => ⟨algebraMap (MvPolynomial (Fin N) Q.R) (EvalLocalization Q c) (C (algebraMap Λ Q.R a)), by
      simp only [evalAtLocalization, IsLocalization.lift_eq, evalAt_C]
      simp⟩ }

omit [IsDomain (UntiltRing Vp Q.ξ)] in
theorem mem_extensionSupport_iff [IsDomain (UntiltRing Vp Q.ξ)] {x : K'} : x ∈ extensionSupport ι z Q c hz ↔ ∃ y, evalAtLocalization ι z Q c hz y = x := Iff.rfl

variable {ι z Q c hz} in
noncomputable def localizationPreimage (x : extensionSupport ι z Q c hz) : EvalLocalization Q c := ((mem_extensionSupport_iff ι z Q c hz).mp x.2).choose

variable {ι z Q c hz} in
theorem evalAtLocalization_localizationPreimage (x : extensionSupport ι z Q c hz) : evalAtLocalization ι z Q c hz (localizationPreimage x) = x := ((mem_extensionSupport_iff ι z Q c hz).mp x.2).choose_spec

variable {ι z Q c hz} in
theorem localizationPreimage_eq (x : extensionSupport ι z Q c hz) (y : EvalLocalization Q c) (h : evalAtLocalization ι z Q c hz y = x) : localizationPreimage x = y :=
  evalAtLocalization_injective ι z Q c hz (by rw [evalAtLocalization_localizationPreimage, h])

set_option synthInstance.maxHeartbeats 80000 in
noncomputable def extensionResidueMap : extensionSupport ι z Q c hz →+* UntiltField Vp Q.ξ where
  toFun x := evalResiduesLocalization Q c (localizationPreimage x)
  map_one' := by
    rw [localizationPreimage_eq 1 1 (by simp)]; simp
  map_mul' x y := by
    rw [localizationPreimage_eq (x * y) (localizationPreimage x * localizationPreimage y) (by simp [evalAtLocalization_localizationPreimage])]; simp
  map_zero' := by
    rw [localizationPreimage_eq 0 0 (by simp)]; simp
  map_add' x y := by
    rw [localizationPreimage_eq (x + y) (localizationPreimage x + localizationPreimage y) (by rw [RingHom.map_add, evalAtLocalization_localizationPreimage, evalAtLocalization_localizationPreimage]; rfl)]
    exact RingHom.map_add _ _ _

theorem evalResidues_eq_mul_evalResiduesLocalization_mk (a : MvPolynomial (Fin N) Q.R) (s : evalNonvanishingSubmonoid Q c) :
    evalResidues Q c a = evalResidues Q c s * evalResiduesLocalization Q c (IsLocalization.mk' (EvalLocalization Q c) a s) :=
  (IsLocalization.lift_mk'_spec _ a _ s).mp rfl

theorem evalAt_eq_mul_evalAtLocalization_mk (a : MvPolynomial (Fin N) Q.R) (s : evalNonvanishingSubmonoid Q c) :
    evalAt ι z Q a = evalAt ι z Q s * evalAtLocalization ι z Q c hz (IsLocalization.mk' (EvalLocalization Q c) a s) :=
  (IsLocalization.lift_mk'_spec _ a _ s).mp rfl
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.ResidueEvaluation
