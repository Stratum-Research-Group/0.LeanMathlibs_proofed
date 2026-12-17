import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeTorusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Polynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mtΛ : ℕ} {tΛ : Fin mtΛ → k}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalAtPoint (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) : P.R[X] →+* UntiltField V P.ξ :=
  eval₂RingHom (P.η : P.R →+* UntiltField V P.ξ) t

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalAtElement (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') : P.R[X] →+* K'' :=
  eval₂RingHom ((algebraMap K' K'').comp (P.R.val : P.R →+* K')) T

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalAtElement_eq_aeval (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (g : P.R[X]) :
    evalAtElement P T g = aeval T (g.map (P.R.val : P.R →+* K')) := by
  simp [evalAtElement, aeval_def, eval₂_map]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalAtElement_injective (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) : Function.Injective (evalAtElement P T) := by
  intro a b h
  rw [evalAtElement_eq_aeval, evalAtElement_eq_aeval] at h
  exact Polynomial.map_injective _ Subtype.val_injective (transcendental_iff_injective.mp hT h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.ker_evalAtPoint_isPrime (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) : (RingHom.ker (evalAtPoint P t)).IsPrime :=
  RingHom.ker_isPrime _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalNonvanishingSubmonoid (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) : Submonoid P.R[X] :=
  @Ideal.primeCompl _ _ (RingHom.ker (evalAtPoint P t)) (ker_evalAtPoint_isPrime P t)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.mem_evalNonvanishingSubmonoid_iff {P : UntiltPoint V k K' tΛ} [IsDomain (UntiltRing V P.ξ)] {t : UntiltField V P.ξ} {g : P.R[X]} : g ∈ evalNonvanishingSubmonoid P t ↔ evalAtPoint P t g ≠ 0 := by
  simp [evalNonvanishingSubmonoid, Ideal.primeCompl, RingHom.mem_ker]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalLocalization (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) := Localization (evalNonvanishingSubmonoid P t)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalAtElement_ne_zero (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) (g : evalNonvanishingSubmonoid P t) :
    evalAtElement P T g ≠ 0 := by
  intro h
  have h0 : (g : P.R[X]) = 0 := evalAtElement_injective P T hT (by rw [h, map_zero])
  exact mem_evalNonvanishingSubmonoid_iff.mp g.2 (by rw [h0, map_zero])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.liftEvalAtElement (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    evalLocalization P t →+* K'' :=
  IsLocalization.lift (M := evalNonvanishingSubmonoid P t) (g := evalAtElement P T) (fun g => isUnit_iff_ne_zero.mpr (evalAtElement_ne_zero P T hT t g))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.liftEvalAtPoint (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) : evalLocalization P t →+* UntiltField V P.ξ :=
  IsLocalization.lift (M := evalNonvanishingSubmonoid P t) (g := evalAtPoint P t) (fun g => isUnit_iff_ne_zero.mpr (mem_evalNonvanishingSubmonoid_iff.mp g.2))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.liftEvalAtElement_injective (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    Function.Injective (liftEvalAtElement P T hT t) := by
  rw [liftEvalAtElement, IsLocalization.lift_injective_iff]
  intro x y
  have hi : Function.Injective (algebraMap P.R[X] (evalLocalization P t)) :=
    IsLocalization.injective (M := evalNonvanishingSubmonoid P t) (evalLocalization P t)
      (by have := ker_evalAtPoint_isPrime P t; exact Ideal.primeCompl_le_nonZeroDivisors (RingHom.ker (evalAtPoint P t)))
  constructor
  · intro h; rw [hi h]
  · intro h; rw [evalAtElement_injective P T hT h]
end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mtΛ : ℕ} {tΛ : Fin mtΛ → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalAtElement_C (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (f : P.R) : evalAtElement P T (C f) = algebraMap K' K'' (f : K') := by
  simp [evalAtElement]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalAtElement_X (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') : evalAtElement P T X = T := by
  simp [evalAtElement]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalAtPoint_C (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) (f : P.R) : evalAtPoint P t (C f) = P.η f := by
  simp [evalAtPoint]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalAtPoint_X (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) : evalAtPoint P t X = t := by
  simp [evalAtPoint]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.extensionSubalgebra (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) : Subalgebra k K'' :=
  { (liftEvalAtElement P T hT t).rangeS with
    algebraMap_mem' := fun c => ⟨algebraMap P.R[X] (evalLocalization P t) (C (algebraMap k P.R c)), by
      simp only [liftEvalAtElement, IsLocalization.lift_eq, evalAtElement_C]
      simp [← IsScalarTower.algebraMap_apply]⟩ }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.mem_extensionSubalgebra_iff {P : UntiltPoint V k K' tΛ} [IsDomain (UntiltRing V P.ξ)] {T : K''} {hT : Transcendental K' T} {t : UntiltField V P.ξ} {x : K''} :
    x ∈ extensionSubalgebra P T hT t ↔ ∃ y, liftEvalAtElement P T hT t y = x := Iff.rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.preimage {P : UntiltPoint V k K' tΛ} [IsDomain (UntiltRing V P.ξ)] {T : K''} {hT : Transcendental K' T} {t : UntiltField V P.ξ}
    (x : extensionSubalgebra P T hT t) : evalLocalization P t := (mem_extensionSubalgebra_iff.mp x.2).choose

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.liftEvalAtElement_preimage {P : UntiltPoint V k K' tΛ} [IsDomain (UntiltRing V P.ξ)] {T : K''} {hT : Transcendental K' T} {t : UntiltField V P.ξ}
    (x : extensionSubalgebra P T hT t) : liftEvalAtElement P T hT t (preimage x) = x := (mem_extensionSubalgebra_iff.mp x.2).choose_spec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.preimage_eq_of_liftEvalAtElement_eq {P : UntiltPoint V k K' tΛ} [IsDomain (UntiltRing V P.ξ)] {T : K''} {hT : Transcendental K' T} {t : UntiltField V P.ξ}
    (x : extensionSubalgebra P T hT t) (y : evalLocalization P t) (h : liftEvalAtElement P T hT t y = x) : preimage x = y :=
  liftEvalAtElement_injective P T hT t (by rw [liftEvalAtElement_preimage, h])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.extensionHom (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    extensionSubalgebra P T hT t →+* UntiltField V P.ξ where
  toFun x := liftEvalAtPoint P t (preimage x)
  map_one' := by
    rw [preimage_eq_of_liftEvalAtElement_eq 1 1 (by simp)]; simp
  map_mul' x y := by
    rw [preimage_eq_of_liftEvalAtElement_eq (x * y) (preimage x * preimage y) (by simp [liftEvalAtElement_preimage])]; simp
  map_zero' := by
    rw [preimage_eq_of_liftEvalAtElement_eq 0 0 (by simp)]; simp
  map_add' x y := by
    rw [preimage_eq_of_liftEvalAtElement_eq (x + y) (preimage x + preimage y) (by rw [RingHom.map_add, liftEvalAtElement_preimage, liftEvalAtElement_preimage]; rfl)]
    exact RingHom.map_add _ _ _
end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mtΛ : ℕ} {tΛ : Fin mtΛ → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalAtPoint_eq_mul_liftEvalAtPoint_mk (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (t : UntiltField V P.ξ) (a : P.R[X]) (s : evalNonvanishingSubmonoid P t) :
    evalAtPoint P t a = evalAtPoint P t s * liftEvalAtPoint P t (IsLocalization.mk' (evalLocalization P t) a s) :=
  (IsLocalization.lift_mk'_spec _ a _ s).mp rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.evalAtElement_eq_mul_liftEvalAtElement_mk (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) (a : P.R[X])
    (s : evalNonvanishingSubmonoid P t) : evalAtElement P T a = evalAtElement P T s * liftEvalAtElement P T hT t (IsLocalization.mk' (evalLocalization P t) a s) :=
  (IsLocalization.lift_mk'_spec _ a _ s).mp rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.extensionHom_eq_zero_iff_not_isUnitIn (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ)
    (x : extensionSubalgebra P T hT t) : extensionHom P T hT t x = 0 ↔ ¬ IsUnitIn (extensionSubalgebra P T hT t) (x : K'') := by
  obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.mk'_surjective (evalNonvanishingSubmonoid P t) (preimage x)
  have hx : (x : K'') = liftEvalAtElement P T hT t (IsLocalization.mk' (evalLocalization P t) a s) := by
    simp only at hy; rw [hy, liftEvalAtElement_preimage]
  have hη : extensionHom P T hT t x = liftEvalAtPoint P t (IsLocalization.mk' (evalLocalization P t) a s) := by
    show liftEvalAtPoint P t (preimage x) = _
    simp only at hy; rw [hy]
  have hφ := evalAtPoint_eq_mul_liftEvalAtPoint_mk P t a s
  have hι := evalAtElement_eq_mul_liftEvalAtElement_mk P T hT t a s
  constructor
  · rintro h ⟨-, hx0, hinv⟩
    obtain ⟨z, hz⟩ := mem_extensionSubalgebra_iff.mp hinv
    have h2 : liftEvalAtElement P T hT t (IsLocalization.mk' (evalLocalization P t) a s * z) = liftEvalAtElement P T hT t 1 := by
      rw [RingHom.map_mul, ← hx, hz, RingHom.map_one, mul_inv_cancel₀ hx0]
    have h1 := congrArg (liftEvalAtPoint P t) (liftEvalAtElement_injective P T hT t h2)
    rw [RingHom.map_mul, RingHom.map_one, ← hη, h, zero_mul] at h1
    exact zero_ne_one h1
  · intro h
    by_contra h0
    have ha : evalAtPoint P t a ≠ 0 := by rw [hφ]; exact mul_ne_zero (mem_evalNonvanishingSubmonoid_iff.mp s.2) (by rwa [← hη])
    apply h
    have hιa : evalAtElement P T a ≠ 0 := evalAtElement_ne_zero P T hT t ⟨a, mem_evalNonvanishingSubmonoid_iff.mpr ha⟩
    have hιs : evalAtElement P T s ≠ 0 := evalAtElement_ne_zero P T hT t s
    have hx0 : (x : K'') ≠ 0 := by
      intro h0'; rw [← hx, h0', mul_zero] at hι; exact hιa hι
    refine ⟨x.2, hx0, mem_extensionSubalgebra_iff.mpr ⟨IsLocalization.mk' (evalLocalization P t) (s : P.R[X]) (⟨a, mem_evalNonvanishingSubmonoid_iff.mpr ha⟩ : evalNonvanishingSubmonoid P t), ?_⟩⟩
    have hs := evalAtElement_eq_mul_liftEvalAtElement_mk P T hT t (s : P.R[X]) ⟨a, mem_evalNonvanishingSubmonoid_iff.mpr ha⟩
    simp only at hs
    rw [hι, ← hx, mul_assoc] at hs
    have h3 : (x : K'') * liftEvalAtElement P T hT t (IsLocalization.mk' (evalLocalization P t) (s : P.R[X]) ⟨a, mem_evalNonvanishingSubmonoid_iff.mpr ha⟩) = 1 :=
      (mul_left_cancel₀ hιs (hs.symm.trans (mul_one _).symm))
    exact eq_inv_of_mul_eq_one_right h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.extensionHom_algebraMap_base (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) (c : k) :
    extensionHom P T hT t (algebraMap k (extensionSubalgebra P T hT t) c) = P.η (algebraMap k P.R c) := by
  show liftEvalAtPoint P t (preimage _) = _
  rw [preimage_eq_of_liftEvalAtElement_eq (algebraMap k _ c) (algebraMap P.R[X] (evalLocalization P t) (C (algebraMap k P.R c)))
    (by simp only [liftEvalAtElement, IsLocalization.lift_eq, evalAtElement_C]; simp [← IsScalarTower.algebraMap_apply])]
  simp only [liftEvalAtPoint, IsLocalization.lift_eq, evalAtPoint_C]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.extendByTranscendental (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) : UntiltPoint V k K'' tΛ where
  ξ := P.ξ
  dist := P.dist
  R := extensionSubalgebra P T hT t
  η := extensionHom P T hT t
  ker := extensionHom_eq_zero_iff_not_isUnitIn P T hT t
  adm i := by rw [extensionHom_algebraMap_base]; exact P.adm i
  bdd c := by rw [extensionHom_algebraMap_base]; exact P.bdd c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.algebraMap_mem_extensionSubalgebra (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) {f : K'} (hf : f ∈ P.R) :
    algebraMap K' K'' f ∈ extensionSubalgebra P T hT t :=
  mem_extensionSubalgebra_iff.mpr ⟨algebraMap P.R[X] (evalLocalization P t) (C (⟨f, hf⟩ : P.R)), by simp only [liftEvalAtElement, IsLocalization.lift_eq, evalAtElement_C]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.extensionHom_algebraMap_of_mem (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) {f : K'} (hf : f ∈ P.R)
    (h'' : algebraMap K' K'' f ∈ extensionSubalgebra P T hT t) : extensionHom P T hT t ⟨_, h''⟩ = P.η ⟨f, hf⟩ := by
  show liftEvalAtPoint P t (preimage _) = _
  rw [preimage_eq_of_liftEvalAtElement_eq _ (algebraMap P.R[X] (evalLocalization P t) (C (⟨f, hf⟩ : P.R))) (by simp only [liftEvalAtElement, IsLocalization.lift_eq, evalAtElement_C])]
  simp only [liftEvalAtPoint, IsLocalization.lift_eq, evalAtPoint_C]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.element_mem_extensionSubalgebra (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) : T ∈ extensionSubalgebra P T hT t :=
  mem_extensionSubalgebra_iff.mpr ⟨algebraMap P.R[X] (evalLocalization P t) X, by simp only [liftEvalAtElement, IsLocalization.lift_eq, evalAtElement_X]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.extensionHom_element (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    extensionHom P T hT t ⟨T, element_mem_extensionSubalgebra P T hT t⟩ = t := by
  show liftEvalAtPoint P t (preimage _) = _
  rw [preimage_eq_of_liftEvalAtElement_eq _ (algebraMap P.R[X] (evalLocalization P t) X) (by simp only [liftEvalAtElement, IsLocalization.lift_eq, evalAtElement_X])]
  simp only [liftEvalAtPoint, IsLocalization.lift_eq, evalAtPoint_X]
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
