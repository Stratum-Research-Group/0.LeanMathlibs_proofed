import Mathlib
import Foliation.Algebra.NoetherInvariantsStatement

universe u v w

namespace Foliation.Algebra

section
variable (R : Type u) (B : Type v) (G : Type w) [CommRing R] [CommRing B] [Algebra R B]
  [Group G] [MulSemiringAction G B] [SMulCommClass G R B]

theorem mem_fixedPoints_subalgebra_iff (b : B) :
    b ∈ FixedPoints.subalgebra R B G ↔ ∀ g : G, g • b = b := Iff.rfl

instance fixedPoints_isInvariant :
    Algebra.IsInvariant (FixedPoints.subalgebra R B G) B G :=
  ⟨fun b hb => ⟨⟨b, (mem_fixedPoints_subalgebra_iff R B G b).2 hb⟩, rfl⟩⟩

theorem isIntegral_over_fixedPoints [Finite G] :
    Algebra.IsIntegral (FixedPoints.subalgebra R B G) B :=
  Algebra.IsInvariant.isIntegral (FixedPoints.subalgebra R B G) B G

theorem finite_over_fixedPoints [Finite G] (hB : Algebra.FiniteType R B) :
    Module.Finite (FixedPoints.subalgebra R B G) B := by
  have := isIntegral_over_fixedPoints R B G
  have : Algebra.FiniteType (FixedPoints.subalgebra R B G) B :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (FixedPoints.subalgebra R B G) B
  exact Algebra.IsIntegral.finite

theorem finiteType_fixedPoints [IsNoetherianRing R] [Finite G] (hB : Algebra.FiniteType R B) :
    Algebra.FiniteType R (FixedPoints.subalgebra R B G) := by
  have := finite_over_fixedPoints R B G hB
  exact ⟨fg_of_fg_of_fg R (FixedPoints.subalgebra R B G) B hB.out Module.Finite.fg_top
    Subtype.val_injective⟩

end

theorem noetherInvariantsFiniteTypeOverNoetherian : NoetherInvariantsFiniteTypeOverNoetherian.{u, v, w} := by
  intro R B G _ _ _ _ _ _ _ _ hB
  exact ⟨finiteType_fixedPoints R B G hB, finite_over_fixedPoints R B G hB⟩

theorem noetherInvariantsFiniteType : NoetherInvariantsFiniteType.{u, v, w} := by
  intro k B G _ _ _ _ _ _ _ hB
  exact noetherInvariantsFiniteTypeOverNoetherian k B G hB

section Normal
variable (R : Type u) (B : Type v) (G : Type w) [CommRing R] [CommRing B] [Algebra R B]
  [Group G] [MulSemiringAction G B] [SMulCommClass G R B]

theorem isIntegrallyClosed_fixedPoints [IsDomain B] [IsIntegrallyClosed B] :
    IsIntegrallyClosed (FixedPoints.subalgebra R B G) := by
  set A := FixedPoints.subalgebra R B G
  let K := FractionRing A
  let L := FractionRing B
  have hinj : Function.Injective ((algebraMap B L).comp (algebraMap A B)) :=
    (IsFractionRing.injective B L).comp Subtype.val_injective
  let φ : K →+* L := IsFractionRing.lift hinj
  have hφ : ∀ a : A, φ (algebraMap A K a) = algebraMap B L (a : B) := fun a =>
    IsFractionRing.lift_algebraMap hinj a
  refine (isIntegrallyClosed_iff K).2 (fun {x} hx => ?_)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  obtain ⟨p, hpm, hp⟩ := hx

  have hint : IsIntegral B (φ (algebraMap A K a / algebraMap A K b)) := by
    refine ⟨p.map (algebraMap A B), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap B L).comp (algebraMap A B) = φ.comp (algebraMap A K) := by
      ext a; exact (hφ a).symm
    rw [this, ← Polynomial.hom_eval₂, hp, map_zero]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hb0 : (b : B) ≠ 0 := fun h => by
    apply nonZeroDivisors.ne_zero hb; exact Subtype.val_injective h
  have hbK : algebraMap A K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

  have hyb : y * (b : B) = (a : B) := by
    apply IsFractionRing.injective B L
    rw [map_mul, hy, ← hφ, ← hφ, ← map_mul, div_mul_cancel₀ _ hbK]
  have hyA : y ∈ A := by
    intro g
    have h1 : (g • y) * (b : B) = (a : B) := by
      have := congrArg (g • ·) hyb
      simp only [smul_mul'] at this
      rwa [show g • (b : B) = b from b.2 g, show g • (a : B) = a from a.2 g] at this
    have h2 : (g • y - y) * (b : B) = 0 := by rw [sub_mul, h1, hyb, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hb0)
  refine ⟨⟨y, hyA⟩, ?_⟩
  have hyb' : (⟨y, hyA⟩ : A) * b = a := Subtype.ext hyb
  rw [eq_div_iff hbK, ← map_mul, hyb']

theorem invariantsIntegrallyClosed : InvariantsIntegrallyClosed.{u, v, w} := by
  intro R B G _ _ _ _ _ _ hD hI
  exact ⟨inferInstance, isIntegrallyClosed_fixedPoints R B G⟩

end Normal

end Foliation.Algebra
