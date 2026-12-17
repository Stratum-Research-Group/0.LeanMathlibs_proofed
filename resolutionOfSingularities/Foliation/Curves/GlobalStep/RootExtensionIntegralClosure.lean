import Mathlib
import Foliation.Curves.GlobalStep.LocalAlgebraStatements
import Foliation.Algebra.Seidenberg

namespace Foliation.Curves.GlobalStep
universe u

theorem derivation_apply_eq_of_pow_charZero {k L : Type u} [Field k] [CharZero k] [Field L] [Algebra k L]
    (θ : Derivation k L L) (m : ℕ) (hm : 0 < m) (t : L) :
    θ t = t * θ (t ^ m) * (t ^ m)⁻¹ * algebraMap k L ((m : k)⁻¹) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h1 : θ (t ^ (n + 1)) = ((n + 1 : ℕ) : L) * t ^ n * θ t := by
      rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring
    rw [h1, map_inv₀, map_natCast]
    have : CharZero L := (RingHom.charZero_iff (algebraMap k L).injective).mp inferInstance
    have hmL : ((n + 1 : ℕ) : L) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have htn : t ^ (n + 1) ≠ 0 := pow_ne_zero _ ht
    field_simp
    ring

theorem derivation_preserves_integralClosure_kummer : DerivationPreservesIntegralClosureOfRootExtension.{u} := by
  intro k L _ _ _ _ O hO l m t hm hT hTinv hfrac θ hθ x hx
  let C : Subalgebra O L := Algebra.adjoin O (Set.range t)
  have hOC : ∀ y ∈ O, y ∈ C := fun y hy => by
    have := C.algebraMap_mem (⟨y, hy⟩ : O)
    exact this
  have htC : ∀ i, t i ∈ C := fun i => Algebra.subset_adjoin ⟨i, rfl⟩

  have hθC : ∀ y ∈ C, θ y ∈ C := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [derivation_apply_eq_of_pow_charZero θ m hm (t i)]
      refine mul_mem (mul_mem (mul_mem (htC i) (hOC _ (hθ _ (hT i)))) (hOC _ (hTinv i))) ?_
      exact hOC _ (O.algebraMap_mem _)
    | algebraMap o =>
      exact hOC _ (hθ _ o.2)
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z hy' hz' hy hz =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hy' hz) (mul_mem hz' hy)

  have : Algebra.FiniteType O C := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨(Set.finite_range t).toFinset, by simp [C]⟩
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing O C
  let : Algebra ℚ C := ((algebraMap O C).comp ((algebraMap k O).comp (algebraMap ℚ k))).toAlgebra
  have : FaithfulSMul C L :=
    (faithfulSMul_iff_algebraMap_injective C L).mpr Subtype.val_injective

  have hsub : ∀ a ∈ Algebra.adjoin k ((O : Set L) ∪ Set.range t), a ∈ C := by
    intro a ha
    have hle : Algebra.adjoin k ((O : Set L) ∪ Set.range t) ≤ C.restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro z (hz | ⟨i, rfl⟩)
      · exact hOC z hz
      · exact htC i
    exact hle ha
  have : IsFractionRing C L := IsFractionRing.of_field C L (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z
    exact ⟨⟨a, hsub a ha⟩, ⟨b, hsub b hb⟩, rfl⟩)
  letI aOC : Algebra O C := C.algebra
  letI aCL : Algebra C L := C.toAlgebra
  letI aOL : Algebra O L := O.toAlgebra
  letI : @IsScalarTower O C L aOC.toSMul aCL.toSMul aOL.toSMul :=
    @IsScalarTower.of_algebraMap_eq O C L O.toCommSemiring C.toCommSemiring inferInstance
      aOC aCL aOL (fun _ => rfl)
  have hxC : x ∈ integralClosure C L := IsIntegral.tower_top hx
  have hθx := Algebra.seidenbergDerivationIntegralClosure.{u, u, u}.1 k C L θ (fun a => ⟨⟨θ a, hθC a a.2⟩, rfl⟩) x hxC
  have : Algebra.IsIntegral O C := Algebra.IsIntegral.adjoin (by
    rintro _ ⟨i, rfl⟩
    exact ⟨Polynomial.X ^ m - Polynomial.C ⟨t i ^ m, hT i⟩,
      Polynomial.monic_X_pow_sub_C _ hm.ne', by simp⟩)
  exact isIntegral_trans (R := O) (A := C) (θ x) hθx

end Foliation.Curves.GlobalStep
