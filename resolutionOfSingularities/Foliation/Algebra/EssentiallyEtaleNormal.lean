import Foliation.Algebra.EssentiallyEtaleStatements
import Foliation.Algebra.EssentiallyEtaleBasic
import Foliation.Compat.Families.IntegralElementsEtale

universe u

namespace Foliation.Algebra

open scoped nonZeroDivisors

theorem essentiallyEtaleOverNormalIsNormal : EssentiallyEtaleOverNormalIsNormal.{u} := by
  intro P B _ _ _ _ _ _ _ hB
  have hflat : Module.Flat P B := flat_of_essentiallyEtale hB
  obtain ⟨E, _, _, hE, q, _, ⟨e⟩⟩ := hB

  let _ : Algebra E B := (e.toRingHom.comp (algebraMap E (Localization.AtPrime q))).toAlgebra
  let e' : Localization.AtPrime q ≃ₐ[E] B := { e.toRingEquiv with commutes' := fun _ => rfl }
  have : IsLocalization q.primeCompl B := IsLocalization.isLocalization_of_algEquiv q.primeCompl e'
  have hPEB : IsScalarTower P E B := IsScalarTower.of_algebraMap_eq fun p => by
    change algebraMap P B p = e (algebraMap E (Localization.AtPrime q) (algebraMap P E p))
    rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  let K := FractionRing B
  have : IsScalarTower E B K := inferInstance
  have : IsScalarTower P E K := IsScalarTower.of_algebraMap_eq fun p => by
    rw [IsScalarTower.algebraMap_apply P B K, IsScalarTower.algebraMap_apply P E B,
      ← IsScalarTower.algebraMap_apply E B K]

  have hPB : Function.Injective (algebraMap P B) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    by_contra hne
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B)
      (mem_nonZeroDivisors_of_ne_zero hne)
    apply one_ne_zero (α := B)
    apply hreg
    simp [Algebra.smul_def, hp]
  have hBK : Function.Injective (algebraMap B K) := IsFractionRing.injective B K
  have hinj : Function.Injective (algebraMap P K) := by
    rw [IsScalarTower.algebraMap_eq P B K]; exact hBK.comp hPB

  have hunit : ∀ s : q.primeCompl, algebraMap E K s ≠ 0 := by
    intro s
    rw [IsScalarTower.algebraMap_apply E B K]
    exact (IsLocalization.map_units B s).map (algebraMap B K) |>.ne_zero

  have hmk : ∀ (a : E) (s : q.primeCompl),
      algebraMap B K (IsLocalization.mk' B a s) * algebraMap E K s = algebraMap E K a := by
    intro a s
    rw [IsScalarTower.algebraMap_apply E B K s, IsScalarTower.algebraMap_apply E B K a,
      ← map_mul, IsLocalization.mk'_spec]
  have hgen : ∀ y : K, ∃ a b : E, algebraMap E K b ≠ 0 ∧
      y = algebraMap E K a / algebraMap E K b := by
    intro y
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := B) y
    obtain ⟨⟨u1, s1⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl u
    obtain ⟨⟨v1, s2⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl v
    have hv0 : algebraMap B K (IsLocalization.mk' B v1 s2) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv
    have h1 := hmk u1 s1
    have h2 := hmk v1 s2
    have hs1 := hunit s1
    have hs2 := hunit s2
    refine ⟨u1 * s2, v1 * s1, ?_, ?_⟩
    · rw [map_mul, ← h2]
      exact mul_ne_zero (mul_ne_zero hv0 hs2) hs1
    · rw [map_mul, map_mul, ← h1, ← h2]
      rw [mul_assoc, mul_assoc, mul_comm (algebraMap E K s2), mul_div_mul_right _ _
        (mul_ne_zero hs1 hs2)]
  rw [isIntegrallyClosed_iff K]
  intro x hx
  obtain ⟨s, hs⟩ := IsIntegral.exists_multiple_integral_of_isLocalization q.primeCompl x hx
  obtain ⟨b, hb⟩ := Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.exists_eq_algebraMap_of_isIntegral_of_etale (P := P) (B := E) (K := K) hinj hgen _ hs
  refine ⟨IsLocalization.mk' B b s, ?_⟩
  have h1 := hmk b s
  rw [← hb, Submonoid.smul_def, Algebra.smul_def] at h1
  exact mul_right_cancel₀ (hunit s) (h1.trans (mul_comm _ _))

end Foliation.Algebra
