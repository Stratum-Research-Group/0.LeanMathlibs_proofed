import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
open Polynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

noncomputable def evalAtResidue (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) : P.R[X] →+* UntiltField V P.ξ :=
  eval₂RingHom (P.η : P.R →+* UntiltField V P.ξ) t

noncomputable def evalAtTranscendental (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (T : K'') : P.R[X] →+* K'' :=
  eval₂RingHom ((algebraMap K' K'').comp (P.R.val : P.R →+* K')) T

theorem evalAtTranscendental_eq_aeval (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (T : K'') (g : P.R[X]) :
    evalAtTranscendental P T g = aeval T (g.map (P.R.val : P.R →+* K')) := by
  simp [evalAtTranscendental, aeval_def, eval₂_map]

theorem evalAtTranscendental_injective (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) :
    Function.Injective (evalAtTranscendental P T) := by
  intro a b h
  rw [evalAtTranscendental_eq_aeval, evalAtTranscendental_eq_aeval] at h
  exact Polynomial.map_injective _ Subtype.val_injective (transcendental_iff_injective.mp hT h)

theorem ker_evalAtResidue_isPrime (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) :
    (RingHom.ker (evalAtResidue P t)).IsPrime :=
  RingHom.ker_isPrime _

noncomputable def evaluationNonvanishingSubmonoid (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) : Submonoid P.R[X] :=
  @Ideal.primeCompl _ _ (RingHom.ker (evalAtResidue P t)) (ker_evalAtResidue_isPrime P t)

theorem mem_evaluationNonvanishingSubmonoid {P : UntiltPoint V k K'} [IsDomain (UntiltRing V P.ξ)] {t : UntiltField V P.ξ} {g : P.R[X]} :
    g ∈ evaluationNonvanishingSubmonoid P t ↔ evalAtResidue P t g ≠ 0 := by
  simp [evaluationNonvanishingSubmonoid, Ideal.primeCompl, RingHom.mem_ker]

abbrev localizationAtEvaluation (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) := Localization (evaluationNonvanishingSubmonoid P t)

theorem evalAtTranscendental_ne_zero (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ)
    (g : evaluationNonvanishingSubmonoid P t) : evalAtTranscendental P T g ≠ 0 := by
  intro h
  have h0 : (g : P.R[X]) = 0 := evalAtTranscendental_injective P T hT (by rw [h, map_zero])
  exact mem_evaluationNonvanishingSubmonoid.mp g.2 (by rw [h0, map_zero])

noncomputable def localizationEvalAtTranscendental (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    localizationAtEvaluation P t →+* K'' :=
  IsLocalization.lift (M := evaluationNonvanishingSubmonoid P t) (g := evalAtTranscendental P T) (fun g => isUnit_iff_ne_zero.mpr (evalAtTranscendental_ne_zero P T hT t g))

noncomputable def localizationEvalAtResidue (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) : localizationAtEvaluation P t →+* UntiltField V P.ξ :=
  IsLocalization.lift (M := evaluationNonvanishingSubmonoid P t) (g := evalAtResidue P t) (fun g => isUnit_iff_ne_zero.mpr (mem_evaluationNonvanishingSubmonoid.mp g.2))

theorem localizationEvalAtTranscendental_injective (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    Function.Injective (localizationEvalAtTranscendental P T hT t) := by
  rw [localizationEvalAtTranscendental, IsLocalization.lift_injective_iff]
  intro x y
  have hi : Function.Injective (algebraMap P.R[X] (localizationAtEvaluation P t)) :=
    IsLocalization.injective (M := evaluationNonvanishingSubmonoid P t) (localizationAtEvaluation P t)
      (by have := ker_evalAtResidue_isPrime P t; exact Ideal.primeCompl_le_nonZeroDivisors (RingHom.ker (evalAtResidue P t)))
  constructor
  · intro h; rw [hi h]
  · intro h; rw [evalAtTranscendental_injective P T hT h]
end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem evalAtTranscendental_C (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (T : K'') (f : P.R) :
    evalAtTranscendental P T (C f) = algebraMap K' K'' (f : K') := by
  simp [evalAtTranscendental]

theorem evalAtResidue_C (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) (f : P.R) : evalAtResidue P t (C f) = P.η f := by
  simp [evalAtResidue]

noncomputable def extensionSupport (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    Subalgebra k K'' :=
  { (localizationEvalAtTranscendental P T hT t).rangeS with
    algebraMap_mem' := fun c => ⟨algebraMap P.R[X] (localizationAtEvaluation P t) (C (algebraMap k P.R c)), by
      simp only [localizationEvalAtTranscendental, IsLocalization.lift_eq, evalAtTranscendental_C]
      simp [← IsScalarTower.algebraMap_apply]⟩ }

theorem mem_extensionSupport {P : UntiltPoint V k K'} [IsDomain (UntiltRing V P.ξ)] {T : K''} {hT : Transcendental K' T} {t : UntiltField V P.ξ} {x : K''} :
    x ∈ extensionSupport P T hT t ↔ ∃ y, localizationEvalAtTranscendental P T hT t y = x := Iff.rfl

noncomputable def preimageInLocalization {P : UntiltPoint V k K'} [IsDomain (UntiltRing V P.ξ)] {T : K''} {hT : Transcendental K' T} {t : UntiltField V P.ξ}
    (x : extensionSupport P T hT t) : localizationAtEvaluation P t := (mem_extensionSupport.mp x.2).choose

theorem localizationEvalAtTranscendental_preimageInLocalization {P : UntiltPoint V k K'} [IsDomain (UntiltRing V P.ξ)] {T : K''} {hT : Transcendental K' T} {t : UntiltField V P.ξ}
    (x : extensionSupport P T hT t) : localizationEvalAtTranscendental P T hT t (preimageInLocalization x) = x := (mem_extensionSupport.mp x.2).choose_spec

theorem preimageInLocalization_eq {P : UntiltPoint V k K'} [IsDomain (UntiltRing V P.ξ)] {T : K''} {hT : Transcendental K' T} {t : UntiltField V P.ξ}
    (x : extensionSupport P T hT t) (y : localizationAtEvaluation P t) (h : localizationEvalAtTranscendental P T hT t y = x) : preimageInLocalization x = y :=
  localizationEvalAtTranscendental_injective P T hT t (by rw [localizationEvalAtTranscendental_preimageInLocalization, h])

noncomputable def extensionEval (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    extensionSupport P T hT t →ₐ[k] UntiltField V P.ξ where
  toFun x := localizationEvalAtResidue P t (preimageInLocalization x)
  map_one' := by
    rw [preimageInLocalization_eq 1 1 (by simp)]; simp
  map_mul' x y := by
    rw [preimageInLocalization_eq (x * y) (preimageInLocalization x * preimageInLocalization y) (by simp [localizationEvalAtTranscendental_preimageInLocalization])]; simp
  map_zero' := by
    rw [preimageInLocalization_eq 0 0 (by simp)]; simp
  map_add' x y := by
    rw [preimageInLocalization_eq (x + y) (preimageInLocalization x + preimageInLocalization y) (by rw [RingHom.map_add, localizationEvalAtTranscendental_preimageInLocalization, localizationEvalAtTranscendental_preimageInLocalization]; rfl)]
    exact RingHom.map_add _ _ _
  commutes' c := by
    rw [preimageInLocalization_eq (algebraMap k _ c) (algebraMap P.R[X] (localizationAtEvaluation P t) (C (algebraMap k P.R c)))
      (by simp only [localizationEvalAtTranscendental, IsLocalization.lift_eq, evalAtTranscendental_C]; simp [← IsScalarTower.algebraMap_apply])]
    simp only [localizationEvalAtResidue, IsLocalization.lift_eq, evalAtResidue_C]
    simp
end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem evalAtResidue_eq_mul_localizationEval (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) (a : P.R[X]) (s : evaluationNonvanishingSubmonoid P t) :
    evalAtResidue P t a = evalAtResidue P t s * localizationEvalAtResidue P t (IsLocalization.mk' (localizationAtEvaluation P t) a s) :=
  (IsLocalization.lift_mk'_spec _ a _ s).mp rfl

theorem evalAtTranscendental_eq_mul_localizationEval (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ)
    (a : P.R[X]) (s : evaluationNonvanishingSubmonoid P t) :
    evalAtTranscendental P T a = evalAtTranscendental P T s * localizationEvalAtTranscendental P T hT t (IsLocalization.mk' (localizationAtEvaluation P t) a s) :=
  (IsLocalization.lift_mk'_spec _ a _ s).mp rfl

theorem extensionEval_eq_zero_iff (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ)
    (x : extensionSupport P T hT t) : extensionEval P T hT t x = 0 ↔ ¬ IsUnitIn (extensionSupport P T hT t) (x : K'') := by
  obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.mk'_surjective (evaluationNonvanishingSubmonoid P t) (preimageInLocalization x)
  have hx : (x : K'') = localizationEvalAtTranscendental P T hT t (IsLocalization.mk' (localizationAtEvaluation P t) a s) := by
    simp only at hy; rw [hy, localizationEvalAtTranscendental_preimageInLocalization]
  have hη : extensionEval P T hT t x = localizationEvalAtResidue P t (IsLocalization.mk' (localizationAtEvaluation P t) a s) := by
    show localizationEvalAtResidue P t (preimageInLocalization x) = _
    simp only at hy; rw [hy]
  have hφ := evalAtResidue_eq_mul_localizationEval P t a s
  have hι := evalAtTranscendental_eq_mul_localizationEval P T hT t a s
  constructor
  · rintro h ⟨-, hx0, hinv⟩
    obtain ⟨z, hz⟩ := mem_extensionSupport.mp hinv
    have h2 : localizationEvalAtTranscendental P T hT t (IsLocalization.mk' (localizationAtEvaluation P t) a s * z) = localizationEvalAtTranscendental P T hT t 1 := by
      rw [RingHom.map_mul, ← hx, hz, RingHom.map_one, mul_inv_cancel₀ hx0]
    have h1 := congrArg (localizationEvalAtResidue P t) (localizationEvalAtTranscendental_injective P T hT t h2)
    rw [RingHom.map_mul, RingHom.map_one, ← hη, h, zero_mul] at h1
    exact zero_ne_one h1
  · intro h
    by_contra h0
    have ha : evalAtResidue P t a ≠ 0 := by rw [hφ]; exact mul_ne_zero (mem_evaluationNonvanishingSubmonoid.mp s.2) (by rwa [← hη])
    apply h
    have hιa : evalAtTranscendental P T a ≠ 0 := evalAtTranscendental_ne_zero P T hT t ⟨a, mem_evaluationNonvanishingSubmonoid.mpr ha⟩
    have hιs : evalAtTranscendental P T s ≠ 0 := evalAtTranscendental_ne_zero P T hT t s
    have hx0 : (x : K'') ≠ 0 := by
      intro h0'; rw [← hx, h0', mul_zero] at hι; exact hιa hι
    refine ⟨x.2, hx0, mem_extensionSupport.mpr ⟨IsLocalization.mk' (localizationAtEvaluation P t) (s : P.R[X]) (⟨a, mem_evaluationNonvanishingSubmonoid.mpr ha⟩ : evaluationNonvanishingSubmonoid P t), ?_⟩⟩
    have hs := evalAtTranscendental_eq_mul_localizationEval P T hT t (s : P.R[X]) ⟨a, mem_evaluationNonvanishingSubmonoid.mpr ha⟩
    simp only at hs
    rw [hι, ← hx, mul_assoc] at hs
    have h3 : (x : K'') * localizationEvalAtTranscendental P T hT t (IsLocalization.mk' (localizationAtEvaluation P t) (s : P.R[X]) ⟨a, mem_evaluationNonvanishingSubmonoid.mpr ha⟩) = 1 :=
      (mul_left_cancel₀ hιs (hs.symm.trans (mul_one _).symm))
    exact eq_inv_of_mul_eq_one_right h3

noncomputable def extendTranscendental (P : UntiltPoint V k K') [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    UntiltPoint V k K'' where
  ξ := P.ξ
  dist := P.dist
  R := extensionSupport P T hT t
  η := extensionEval P T hT t
  ker := extensionEval_eq_zero_iff P T hT t
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
