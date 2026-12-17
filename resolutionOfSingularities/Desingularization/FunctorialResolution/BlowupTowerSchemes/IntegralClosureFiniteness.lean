import Desingularization.FunctorialResolution.BlowupTowerSchemes.FractionFieldAffineCover.FractionFieldAffineCover
import Desingularization.FunctorialResolution.NormalizedBlowupAffineCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerSchemes

variable {A : Type u} [CommRing A]

theorem isUnit_of_mem_nonZeroDivisors_fraction {x : FractionRing A} (hx : x ∈ nonZeroDivisors (FractionRing A)) : IsUnit x := by
  have h := IsFractionRing.nonZeroDivisors_eq_isUnit A (FractionRing A)
  rw [h] at hx
  exact hx

theorem mem_nonZeroDivisors_subalgebra (T : Subalgebra A (FractionRing A)) {x : T} (hx : (x : FractionRing A) ∈ nonZeroDivisors (FractionRing A)) :
    x ∈ nonZeroDivisors T := by
  exact comap_nonZeroDivisors_le_of_injective (f := algebraMap T (FractionRing A)) Subtype.val_injective hx

theorem isFractionRing_subalgebra (T : Subalgebra A (FractionRing A)) : IsFractionRing T (FractionRing A) := by
  have hunit : ∀ y : T, y ∈ nonZeroDivisors T → IsUnit (algebraMap T (FractionRing A) y) := by
    intro y hy
    apply isUnit_of_mem_nonZeroDivisors_fraction
    rw [mem_nonZeroDivisors_iff_right]
    intro q hq
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) q
    have hq' : IsLocalization.mk' (FractionRing A) a s * (y : FractionRing A) = 0 := hq
    have h0 : algebraMap A (FractionRing A) a * (y : FractionRing A) = 0 := by
      rw [← IsLocalization.mk'_spec (FractionRing A) a s, mul_right_comm, hq', zero_mul]
    have h1 : (⟨algebraMap A (FractionRing A) a, T.algebraMap_mem a⟩ : T) * y = 0 :=
      Subtype.ext h0
    have h2 := mem_nonZeroDivisors_iff_right.mp hy _ h1
    have h3 : algebraMap A (FractionRing A) a = 0 := congrArg Subtype.val h2
    show IsLocalization.mk' (FractionRing A) a s = 0
    rw [IsLocalization.mk'_eq_mul_mk'_one, h3, zero_mul]
  exact
    { map_units := fun y => hunit y y.2
      surj := fun q => by
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) q
        have hs : algebraMap A (FractionRing A) s ∈ nonZeroDivisors (FractionRing A) :=
          (IsLocalization.map_units (FractionRing A) s).mem_nonZeroDivisors
        refine ⟨(⟨algebraMap A (FractionRing A) a, T.algebraMap_mem a⟩,
          ⟨⟨algebraMap A (FractionRing A) s, T.algebraMap_mem s⟩,
            mem_nonZeroDivisors_subalgebra T hs⟩), ?_⟩
        show IsLocalization.mk' (FractionRing A) a s * algebraMap A (FractionRing A) s =
          algebraMap A (FractionRing A) a
        exact IsLocalization.mk'_spec (FractionRing A) a s
      exists_of_eq := fun {x y} h => ⟨1, by simpa using Subtype.val_injective h⟩ }

variable (k : Type u) [Field k] [PerfectField k] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A]

include k

theorem finite_integralClosure (T : Subalgebra A (FractionRing A)) (hT : T.FG) :
    Module.Finite T (integralClosure T (FractionRing A)) := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : IsReduced (FractionRing A) :=
    (Desingularization.FunctorialResolution.TotalFractions.total_fractions A).2
  haveI : IsReduced T :=
    isReduced_of_injective (algebraMap T (FractionRing A)) Subtype.val_injective
  haveI : Algebra.FiniteType A T := (Subalgebra.fg_iff_finiteType T).mp hT
  haveI : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  haveI := isFractionRing_subalgebra T
  haveI : Module.Finite T (integralClosure T (FractionRing T)) :=
    Desingularization.FunctorialResolution.FiniteNormalization.finite_integralClosure_of_finiteType k T
  exact Module.Finite.equiv
    (Desingularization.FunctorialResolution.AffineCharts.integralClosureAlgEquivFractionRing
      T (FractionRing A)).symm.toLinearEquiv

private theorem isLocalization_integralClosure_aux (T : Subalgebra A (FractionRing A)) :
    IsLocalization (Submonoid.map (algebraMap A (integralClosure T (FractionRing A))) (nonZeroDivisors A))
      (FractionRing A) :=
  { map_units := by
      rintro ⟨_, s, hs, rfl⟩
      show IsUnit (algebraMap (integralClosure T (FractionRing A)) (FractionRing A)
        (algebraMap A (integralClosure T (FractionRing A)) s))
      rw [← IsScalarTower.algebraMap_apply]
      exact IsLocalization.map_units (FractionRing A) ⟨s, hs⟩
    surj := fun q => by
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) q
      refine ⟨(algebraMap A (integralClosure T (FractionRing A)) a,
        ⟨algebraMap A (integralClosure T (FractionRing A)) s, s, s.2, rfl⟩), ?_⟩
      simp only [← IsScalarTower.algebraMap_apply]
      exact IsLocalization.mk'_spec (FractionRing A) a s
    exists_of_eq := fun {x y} h => ⟨1, by simpa using Subtype.val_injective h⟩ }

theorem locallyNormal_integralClosure (T : Subalgebra A (FractionRing A)) (hT : T.FG) :
    Desingularization.FunctorialResolution.AffineCharts.IsLocallyNormal (integralClosure T (FractionRing A)) := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨hart, hred⟩ := Desingularization.FunctorialResolution.TotalFractions.total_fractions A
  haveI := isLocalization_integralClosure_aux k T
  unfold Desingularization.FunctorialResolution.AffineCharts.IsLocallyNormal
  intro p hp
  refine Desingularization.FunctorialResolution.NormalizationIsNormal.localization_atPrime_normal_of_integrallyClosed
    (B := integralClosure T (FractionRing A)) Subtype.val_injective
    (Submonoid.map (algebraMap A (integralClosure T (FractionRing A))) (nonZeroDivisors A)) ?_ p
  intro q hq
  exact ⟨⟨q, isIntegral_trans q hq⟩, rfl⟩

theorem exists_conductor_element (T : Subalgebra A (FractionRing A)) (hT : T.FG) :
    ∃ t : T, t ∈ nonZeroDivisors T ∧ ∀ x : FractionRing A, IsIntegral T x → ∃ a : T, (a : FractionRing A) = t * x := by
  classical
  haveI := finite_integralClosure k T hT
  haveI := isFractionRing_subalgebra T
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule T (integralClosure T (FractionRing A))).FG)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors T)
    (s.image (fun c : integralClosure T (FractionRing A) => (c : FractionRing A)))
  refine ⟨b, b.2, fun x hx => ?_⟩
  have key : ∀ y ∈ Submodule.span T (s : Set (integralClosure T (FractionRing A))),
      IsLocalization.IsInteger T ((b : T) • (y : FractionRing A)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hb _ (Finset.mem_image_of_mem _ hy)
    | zero => simpa using IsLocalization.isInteger_zero
    | add y z _ _ hy hz => simpa [smul_add] using IsLocalization.isInteger_add hy hz
    | smul c y _ hy =>
      rw [SetLike.val_smul, smul_comm]
      exact IsLocalization.isInteger_smul hy
  have hmem : (⟨x, hx⟩ : integralClosure T (FractionRing A)) ∈
      Submodule.span T (s : Set (integralClosure T (FractionRing A))) := by
    rw [hs]; trivial
  obtain ⟨a, ha⟩ := key _ hmem
  refine ⟨a, ?_⟩
  show algebraMap T (FractionRing A) a = _
  rw [ha, Algebra.smul_def]
  rfl

theorem integralClosure_fg (T : Subalgebra A (FractionRing A)) (hT : T.FG) :
    ((integralClosure T (FractionRing A)).restrictScalars A).FG := by
  haveI := finite_integralClosure k T hT
  haveI : Algebra.FiniteType A T := (Subalgebra.fg_iff_finiteType T).mp hT
  have h : Algebra.FiniteType A (integralClosure T (FractionRing A)) :=
    Algebra.FiniteType.trans (S := T) inferInstance inferInstance
  rw [Subalgebra.fg_iff_finiteType]
  exact h

end Desingularization.FunctorialResolution.BlowupTowerSchemes
