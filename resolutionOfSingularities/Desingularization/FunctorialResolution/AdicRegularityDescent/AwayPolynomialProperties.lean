import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.AdicRegularityDescent.Conditions
import Desingularization.FunctorialResolution.AdicRegularityDescent.AdicLifting.AdicLifting
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.FormalTubes.AdicApproximation

theorem sSup_norm_image_map {κ : Type u} [Field κ] {R D : Type*} [CommRing R] [CommRing D] (f : R →+* D) (h : D →+* HahnRing κ)
    (I : Ideal R) :
    sSup ((fun x => hahnNorm (h x)) '' (I.map f : Set D)) = sSup ((fun a => hahnNorm (h (f a))) '' (I : Set R)) := by
  have hB2 : BddAbove ((fun a => hahnNorm (h (f a))) '' (I : Set R)) :=
    ⟨1, by rintro _ ⟨a, -, rfl⟩; exact hahnNorm_le_one _⟩
  have hB1 : BddAbove ((fun x => hahnNorm (h x)) '' (I.map f : Set D)) :=
    ⟨1, by rintro _ ⟨a, -, rfl⟩; exact hahnNorm_le_one _⟩
  have h0 : (0 : ℝ) ≤ sSup ((fun a => hahnNorm (h (f a))) '' (I : Set R)) :=
    le_csSup_of_le hB2 ⟨0, I.zero_mem, rfl⟩ (hahnNorm_nonneg _)
  have key : ∀ x ∈ I.map f, hahnNorm (h x) ≤ sSup ((fun a => hahnNorm (h (f a))) '' (I : Set R)) := by
    intro x hx
    have hx' : x ∈ Submodule.span D (f '' (I : Set R)) := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      exact le_csSup hB2 ⟨a, ha, rfl⟩
    | zero => rw [map_zero, hahnNorm_zero]; exact h0
    | add y z _ _ hy hz =>
      rw [map_add]
      exact (hahnNorm_add_le_max _ _).trans (max_le hy hz)
    | smul a y _ hy =>
      rw [smul_eq_mul, map_mul, hahnNorm_mul]
      calc hahnNorm (h a) * hahnNorm (h y) ≤ 1 * hahnNorm (h y) :=
            mul_le_mul_of_nonneg_right (hahnNorm_le_one _) (hahnNorm_nonneg _)
        _ = hahnNorm (h y) := one_mul _
        _ ≤ _ := hy
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨_, 0, (I.map f).zero_mem, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact key x hx
  · refine csSup_le ?_ ?_
    · exact ⟨_, 0, I.zero_mem, rfl⟩
    rintro _ ⟨a, ha, rfl⟩
    exact le_csSup hB1 ⟨f a, Ideal.mem_map_of_mem f ha, rfl⟩

theorem mem_nonZeroDivisors_of_mul_right {R : Type*} [CommRing R] (r : R) (h : ∀ x, x * r = 0 → x = 0) : r ∈ nonZeroDivisors R := by
  exact mem_nonZeroDivisors_iff.mpr ⟨fun x hx => h x (by rw [mul_comm]; exact hx), h⟩

theorem mvPolynomial_C_mem_nonZeroDivisors {R : Type*} [CommRing R] {σ : Type*} (r : R) (hr : r ∈ nonZeroDivisors R) :
    (MvPolynomial.C r : MvPolynomial σ R) ∈ nonZeroDivisors (MvPolynomial σ R) := by
  apply mem_nonZeroDivisors_of_mul_right
  intro p hp
  ext m
  have hm := congrArg (MvPolynomial.coeff m) hp
  rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply] at hm
  rw [MvPolynomial.coeff_zero_apply]
  exact (mem_nonZeroDivisors_iff.mp hr).1 _ hm

theorem isIntegrallyClosed_mvPolynomial_fin (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (e : ℕ) :
    IsIntegrallyClosed (MvPolynomial (Fin e) R) := by
  induction e with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv
  | succ n ih =>
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv

theorem isIntegrallyClosed_mvPolynomial (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (ι : Type) [Fintype ι] :
    IsIntegrallyClosed (MvPolynomial ι R) := by
  have := isIntegrallyClosed_mvPolynomial_fin R (Fintype.card ι)
  exact IsIntegrallyClosed.of_equiv (MvPolynomial.renameEquiv R (Fintype.equivFin ι)).symm.toRingEquiv

section

variable (k : Type u) [Field k] (A₁ : Type u) [CommRing A₁] [Algebra k A₁] (c : ℕ) (σZ : Type) [Fintype σZ]
  (s : MvPolynomial σZ k)

theorem map_denominator_ne_zero [IsDomain A₁] (hs : ∃ z₀ : σZ → k, MvPolynomial.eval z₀ s ≠ 0) :
    MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s ≠ 0 := by
  obtain ⟨z₀, hz⟩ := hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hz (map_zero _)
  intro hmap
  apply hs0
  exact MvPolynomial.map_injective _ (algebraMap k (MvPolynomial (Fin c) A₁)).injective
    (hmap.trans (map_zero _).symm)

theorem powers_le_nonZeroDivisors [IsDomain A₁] (hs : ∃ z₀ : σZ → k, MvPolynomial.eval z₀ s ≠ 0) :
    Submonoid.powers (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s) ≤
      nonZeroDivisors (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) := by
  exact powers_le_nonZeroDivisors_of_noZeroDivisors (map_denominator_ne_zero k A₁ c σZ s hs)

theorem isDomain_awayMvPolynomial [IsDomain A₁] (hs : ∃ z₀ : σZ → k, MvPolynomial.eval z₀ s ≠ 0) :
    IsDomain (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) := by
  exact IsLocalization.isDomain_localization (powers_le_nonZeroDivisors k A₁ c σZ s hs)

theorem isIntegrallyClosed_awayMvPolynomial [IsDomain A₁] [IsIntegrallyClosed A₁] (hs : ∃ z₀ : σZ → k, MvPolynomial.eval z₀ s ≠ 0) :
    IsIntegrallyClosed (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) := by
  have := isIntegrallyClosed_mvPolynomial_fin A₁ c
  have := isIntegrallyClosed_mvPolynomial (MvPolynomial (Fin c) A₁) σZ
  exact isIntegrallyClosed_of_isLocalization (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)
    (Submonoid.powers _) (powers_le_nonZeroDivisors k A₁ c σZ s hs)

theorem finiteType_awayMvPolynomial [Algebra.FiniteType k A₁] : Algebra.FiniteType k (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) := by
  have : Algebra.FiniteType k (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) := inferInstance
  exact Algebra.FiniteType.trans (S := MvPolynomial σZ (MvPolynomial (Fin c) A₁)) inferInstance
    (instFiniteTypeAway _)

noncomputable def toAdicCompletion (TA : A₁) : MvPolynomial (Fin c) A₁ →ₐ[k]
    AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁) :=
  { algebraMap (MvPolynomial (Fin c) A₁) _ with
    commutes' := fun r => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
        AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] }

end

end Desingularization.FunctorialResolution.AdicRegularityDescent
