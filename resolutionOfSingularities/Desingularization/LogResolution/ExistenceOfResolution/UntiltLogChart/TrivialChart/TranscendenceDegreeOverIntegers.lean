import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.HeightAndTranscendenceDegree
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.TranscendenceDegreeOverIntegers
section

universe u v w

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

omit [FaithfulSMul k K] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.intCast_injective_of_isLocalization (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (M : Submonoid ℤ)
    [IsLocalization M k] : Function.Injective (algebraMap ℤ k) := by
  have h0 : (0 : ℤ) ∉ M := by
    intro h0
    have hu := IsLocalization.map_units k (⟨0, h0⟩ : M)
    rw [map_zero] at hu
    have : Subsingleton k := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    have h1 : algebraMap k K 1 = algebraMap k K 0 := congrArg _ (Subsingleton.elim _ _)
    simp at h1
  exact IsLocalization.injective k (le_nonZeroDivisors_of_noZeroDivisors h0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.intCast_injective_field (M : Submonoid ℤ) [IsLocalization M k] : Function.Injective (algebraMap ℤ K) := by
  rw [IsScalarTower.algebraMap_eq ℤ k K]
  exact (FaithfulSMul.algebraMap_injective k K).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.intCast_injective_of_isLocalization K M)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_eq_trdeg_int_of_isLocalization (M : Submonoid ℤ) [IsLocalization M k] : Algebra.trdeg k K = Algebra.trdeg ℤ K := by
  have : FaithfulSMul ℤ k := (faithfulSMul_iff_algebraMap_injective _ _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.intCast_injective_of_isLocalization K M)
  have : Algebra.IsAlgebraic ℤ k := IsLocalization.isAlgebraic k M
  have e := trdeg_add_eq ℤ k (A := K)
  rw [trdeg_eq_zero (R := ℤ) (A := k), zero_add] at e
  exact e

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_int_eq_trdeg_residueField_ker {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Type u} [CommRing S]
    (A : Subalgebra k K) (σ : S →+* A) (hs : Function.Surjective σ)
    (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) [(RingHom.ker σ).IsPrime] :
    Algebra.trdeg ℤ K = Algebra.trdeg ℤ (RingHom.ker σ).ResidueField := by
  set P := RingHom.ker σ
  let φ : S ⧸ P →+* K := (A.val : A →ₐ[k] K).toRingHom.comp (RingHom.kerLift σ)
  let _ : Algebra (S ⧸ P) K := φ.toAlgebra
  have : FaithfulSMul (S ⧸ P) K := (faithfulSMul_iff_algebraMap_injective _ _).2
    (Subtype.val_injective.comp (RingHom.kerLift_injective σ))
  have : IsFractionRing (S ⧸ P) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z
    obtain ⟨s, hs'⟩ := hs ⟨a, ha⟩
    obtain ⟨t, ht'⟩ := hs ⟨b, hb⟩
    refine ⟨Ideal.Quotient.mk P s, Ideal.Quotient.mk P t, ?_⟩
    simp only [RingHom.algebraMap_toAlgebra, φ, RingHom.comp_apply]
    erw [RingHom.kerLift_mk, RingHom.kerLift_mk, hs', ht']
    rfl
  let e : P.ResidueField ≃ₐ[S ⧸ P] K := IsLocalization.algEquiv (nonZeroDivisors (S ⧸ P)) _ _
  let e' : P.ResidueField ≃ₐ[ℤ] K := AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun x => by simp)
  exact e'.trdeg_eq.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_int_eq_of_isAlgebraic_of_eq {B : Type v} {C : Type w} [CommRing B] [CommRing C] [NoZeroDivisors C] [Algebra B C]
    [FaithfulSMul ℤ B] [FaithfulSMul B C] [Algebra.IsAlgebraic B C] (d : ℕ) (h : Algebra.trdeg ℤ B = d) :
    Algebra.trdeg ℤ C = d := by
  have e := lift_trdeg_add_eq ℤ B C
  rw [trdeg_eq_zero (R := B) (A := C), Cardinal.lift_zero, add_zero, h, Cardinal.lift_natCast] at e
  exact Cardinal.lift_eq_nat_iff.1 e.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_int_algebra_irrelevant (A : Type v) [CommRing A] (i j : Algebra ℤ A) :
    @Algebra.trdeg ℤ A _ _ i = @Algebra.trdeg ℤ A _ _ j := by
  cases Subsingleton.elim i j; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_residueField_of_unramified {T : Type v} {S : Type w} [CommRing T] [CommRing S] [Algebra T S]
    [Algebra.FormallyUnramified T S] [Algebra.EssFiniteType T S] (P : Ideal S) [P.IsPrime]
    (hq : ∀ c : ℤ, (c : (P.comap (algebraMap T S)).ResidueField) = 0 → c = 0) (d : ℕ)
    (hd : Algebra.trdeg ℤ (P.comap (algebraMap T S)).ResidueField = d) :
    Algebra.trdeg ℤ P.ResidueField = d := by
  set q := P.comap (algebraMap T S)
  have : P.LiesOver q := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver q P
  have : Module.Finite q.ResidueField P.ResidueField := inferInstance
  have : Algebra.IsAlgebraic q.ResidueField P.ResidueField := Algebra.IsAlgebraic.of_finite _ _
  have : FaithfulSMul ℤ q.ResidueField := ⟨fun {a b} h => by
    have h1 := h 1
    rw [zsmul_one, zsmul_one] at h1
    exact sub_eq_zero.1 (hq _ (by push_cast; exact sub_eq_zero.2 h1))⟩
  have : FaithfulSMul q.ResidueField P.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap q.ResidueField P.ResidueField).injective
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_int_eq_of_isAlgebraic_of_eq (B := q.ResidueField) (C := P.ResidueField) d ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_int_algebra_irrelevant _ _ _).trans hd)
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.trdeg_int_algebra_irrelevant _ _ _).trans key

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.TranscendenceDegreeOverIntegers
