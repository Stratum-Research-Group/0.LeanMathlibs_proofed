import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.AlgebraicIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.HenselianLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.LiftWithKernel
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.exists_lift_with_kernel_of_smooth (p : ℕ) [Fact p.Prime] {A B L : Type u} [CommRing A] [CommRing B] [CommRing L] [IsLocalRing L]
    [Algebra A B] [Algebra.Smooth A B] [Algebra.EssFiniteType ℤ A]
    (hroot : ∀ f : Polynomial L, f.Monic → 0 < f.natDegree → ∃ x, f.eval x = 0)
    [IsAlgClosed (IsLocalRing.ResidueField L)] [CharP (IsLocalRing.ResidueField L) p]
    (hind : ∀ N : ℕ, ∃ τ : Fin N → IsLocalRing.ResidueField L,
      @AlgebraicIndependent _ (ZMod p) _ τ _ _ (ZMod.algebra _ p))
    (φ₀ : A →+* L) (q : Ideal B) [q.IsPrime]
    (hq : q.comap (algebraMap A B) = (IsLocalRing.maximalIdeal L).comap φ₀) :
    ∃ φ₁ : B →+* L, φ₁.comp (algebraMap A B) = φ₀ ∧ (IsLocalRing.maximalIdeal L).comap φ₁ = q := by
  set P := (IsLocalRing.maximalIdeal L).comap φ₀ with hP
  let Ω := IsLocalRing.ResidueField L
  let k₀ := P.ResidueField
  let K := q.ResidueField
  have hf₁ : P ≤ RingHom.ker ((IsLocalRing.residue L).comp φ₀) := fun x hx => by
    rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]; exact hx
  have hf₂ : P.primeCompl ≤ (IsUnit.submonoid Ω).comap ((IsLocalRing.residue L).comp φ₀) := fun x hx => by
    change IsUnit (IsLocalRing.residue L (φ₀ x))
    rw [isUnit_iff_ne_zero, Ne, IsLocalRing.residue_eq_zero_iff]; exact hx
  let ι₀ : k₀ →+* Ω := Ideal.ResidueField.lift P ((IsLocalRing.residue L).comp φ₀) hf₁ hf₂
  have hι₀ : ∀ a, ι₀ (algebraMap A k₀ a) = IsLocalRing.residue L (φ₀ a) := fun a =>
    Ideal.ResidueField.lift_algebraMap P _ hf₁ hf₂ a
  let mq : k₀ →+* K := Ideal.ResidueField.map P q (algebraMap A B) hq.symm
  let _ : Algebra k₀ K := mq.toAlgebra
  have hmq : ∀ a, algebraMap k₀ K (algebraMap A k₀ a) = algebraMap B K (algebraMap A B a) := fun a =>
    Ideal.ResidueField.map_algebraMap P q (algebraMap A B) hq.symm a
  have : IsScalarTower A k₀ K := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [hmq, ← IsScalarTower.algebraMap_apply])
  have : Algebra.EssFiniteType A K := Algebra.EssFiniteType.comp A B K
  have : Algebra.EssFiniteType k₀ K := Algebra.EssFiniteType.of_comp A k₀ K
  have hpP : ((p : ℕ) : A) ∈ P := by
    show φ₀ p ∈ IsLocalRing.maximalIdeal L
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, map_natCast, CharP.cast_eq_zero]
  have : CharP k₀ p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (algebraMap A k₀),
      Ideal.algebraMap_residueField_eq_zero]
    exact hpP
  let _ : Algebra (ZMod p) k₀ := ZMod.algebra _ p
  let _ : Algebra (ZMod p) Ω := ZMod.algebra _ p
  have : @IsScalarTower ℤ (ZMod p) k₀ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.EssFiniteType ℤ k₀ := Algebra.EssFiniteType.comp ℤ A k₀
  have : Algebra.EssFiniteType (ZMod p) k₀ := Algebra.EssFiniteType.of_comp ℤ (ZMod p) k₀
  have hinf := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.exists_algebraicIndependent_over_of_finite_trdeg ι₀ (Subsingleton.elim _ _) hind
  obtain ⟨ι, hι⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.exists_embedding_of_algebraicIndependent (K := K) ι₀ hinf
  let χ : B →+* Ω := ι.comp (algebraMap B K)
  have hχ : χ.comp (algebraMap A B) = (IsLocalRing.residue L).comp φ₀ := by
    ext a
    simp only [χ, RingHom.comp_apply]
    rw [← hmq, ← RingHom.comp_apply ι, hι, hι₀]
  obtain ⟨φ₁, h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.exists_lift_of_smooth hroot φ₀ χ hχ
  refine ⟨φ₁, h1, ?_⟩
  ext x
  rw [Ideal.mem_comap, ← IsLocalRing.residue_eq_zero_iff, ← RingHom.comp_apply, h2]
  simp only [χ, RingHom.comp_apply, map_eq_zero_iff ι ι.injective]
  exact Ideal.algebraMap_residueField_eq_zero

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.LiftWithKernel
