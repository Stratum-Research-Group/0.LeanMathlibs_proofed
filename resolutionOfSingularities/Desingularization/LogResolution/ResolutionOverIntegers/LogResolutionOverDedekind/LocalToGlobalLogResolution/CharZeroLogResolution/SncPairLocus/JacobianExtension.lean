import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.AdaptedParameters
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.LocalParameters
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
open scoped TensorProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.StrictNormalCrossingPosition

open Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup Desingularization.LogResolution.CharZeroEmbeddedResolution.EtaleCoordinates

theorem residue_det_ne_zero {A : Type*} [CommRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bA : Module.Basis ι A M) (G : ι → M)
    (B' : Module.Basis ι (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A ⊗[A] M))
    (hB' : ∀ i, B' i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] G i) :
    IsLocalRing.residue A (bA.det G) ≠ 0 := by
  classical
  obtain ⟨bk, hbk⟩ : ∃ bk : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M),
      ∀ i, bk i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] bA i :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) bA, fun i => by simp⟩
  have hkey : ∀ (c : A) (m : M), (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
      = IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) := by
    intro c m
    have hA1 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
        = (c • (1 : IsLocalRing.ResidueField A)) ⊗ₜ[A] m := (TensorProduct.smul_tmul c 1 m).symm
    have hA2 : c • (1 : IsLocalRing.ResidueField A) = IsLocalRing.residue A c := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    have hA3 : IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m)
        = (IsLocalRing.residue A c * 1) ⊗ₜ[A] m := rfl
    rw [hA1, hA2, hA3, mul_one]
  have hmat : ∀ i j : ι, bk.repr (B' j) i = IsLocalRing.residue A (bA.toMatrix G i j) := by
    intro i j
    have hGj : B' j = ∑ l : ι, IsLocalRing.residue A (bA.repr (G j) l) • bk l := by
      rw [hB' j]
      conv_lhs => rw [← bA.sum_repr (G j)]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hkey, hbk l]
    rw [hGj, Module.Basis.toMatrix_apply]
    simp only [Module.Basis.repr_sum_self]
  have hdet : bk.det (⇑B') = IsLocalRing.residue A (bA.det G) := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext i j
    simp only [Module.Basis.toMatrix_apply]
    exact hmat i j
  rw [← hdet]
  exact (bk.isUnit_det B').ne_zero

theorem exists_jacobian_extension (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (q : Ideal S) [q.IsPrime] (A : Type*) [CommRing A] [Algebra S A] [Algebra k A]
    [IsScalarTower k S A] [IsLocalization q.primeCompl A] [IsLocalRing A]
    (h : ℕ) (s : Fin h → S)
    (hsind : LinearIndependent (IsLocalRing.ResidueField A) (fun i : Fin h =>
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (algebraMap S A (s i)))) :
    ∃ (w : ι → S) (σ : Fin h → ι), Function.Injective σ ∧ (∀ l, w (σ l) = s l) ∧
      (basisKaehler k ι S).det (fun i : ι => KaehlerDifferential.D k S (w i)) ∉ q := by
  classical
  have instFEloc : Algebra.FormallyEtale S A :=
    Algebra.FormallyEtale.of_isLocalization (M := q.primeCompl)
  let instPA : Algebra (MvPolynomial ι k) A :=
    ((algebraMap S A).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have instT1 : IsScalarTower (MvPolynomial ι k) S A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have instT2 : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S A x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have instFEPA : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S A
  obtain ⟨bk, hbk⟩ : ∃ bk : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A),
      ∀ i, bk i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (basisKaehler k ι A i) :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) (basisKaehler k ι A),
      fun i => by simp⟩
  obtain ⟨Jst, B, hBl, hBr⟩ := exists_basis_sum_of_linearIndependent bk h
    (fun i : Fin h => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i))) hsind
  have hcard1 : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A)
      = Fintype.card (Fin h ⊕ {j : ι // j ∈ Jst}) := Module.finrank_eq_card_basis B
  have hcard2 : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) = Fintype.card ι :=
    Module.finrank_eq_card_basis bk
  have hcard3 : Fintype.card {j : ι // j ∈ Jst} + Fintype.card {j : ι // ¬ (j ∈ Jst)}
      = Fintype.card ι := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun j : ι => j ∈ Jst))
  rw [Fintype.card_sum, Fintype.card_fin] at hcard1
  have hcard4 : Fintype.card {j : ι // ¬ (j ∈ Jst)} = h := by omega
  have e : {j : ι // ¬ (j ∈ Jst)} ≃ Fin h := Fintype.equivFinOfCardEq hcard4
  obtain ⟨τ, hτl, hτr⟩ : ∃ τ : Fin h ⊕ {j : ι // j ∈ Jst} ≃ ι,
      (∀ l : Fin h, τ (Sum.inl l) = ((e.symm l : ι))) ∧
      (∀ j : {j : ι // j ∈ Jst}, τ (Sum.inr j) = (j : ι)) :=
    ⟨(Equiv.sumCongr e.symm (Equiv.refl {j : ι // j ∈ Jst})).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun j : ι => j ∈ Jst))),
      fun l => rfl, fun j => rfl⟩
  obtain ⟨w, hwJ, hwn⟩ : ∃ w : ι → S, (∀ j, j ∈ Jst → w j = coord k ι S j) ∧
      (∀ x : {j : ι // ¬ (j ∈ Jst)}, w (x : ι) = s (e x)) := by
    refine ⟨fun j => if hj : j ∈ Jst then coord k ι S j else s (e ⟨j, hj⟩),
      fun j hj => ?_, fun x => ?_⟩
    · exact dif_pos hj
    · exact dif_neg x.2
  have hBasisApply : ∀ x : Fin h ⊕ {j : ι // j ∈ Jst},
      B x = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (w (τ x))) := by
    rintro (l | j)
    · rw [hBl l, hτl l, hwn (e.symm l), Equiv.apply_symm_apply]
    · rw [hBr j, hτr j, hwJ (j : ι) j.2, hbk (j : ι), basisKaehler_apply,
        algebraMap_coord]
  have hB'G : ∀ i : ι, (B.reindex τ) i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (w i)) := by
    intro i
    rw [Module.Basis.reindex_apply, hBasisApply (τ.symm i), Equiv.apply_symm_apply]
  have hdetne := residue_det_ne_zero (basisKaehler k ι A)
    (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) (B.reindex τ) hB'G
  have hdetA : algebraMap S A ((basisKaehler k ι S).det
      (fun i : ι => KaehlerDifferential.D k S (w i)))
      = (basisKaehler k ι A).det
        (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) :=
    algebraMap_det_basisKaehler k ι S A w
  have hmapq : Ideal.map (algebraMap S A) q = IsLocalRing.maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal q A
  refine ⟨w, fun l => ((e.symm l : ι)), ?_, ?_, ?_⟩
  · intro l l' hll
    exact e.symm.injective (Subtype.ext hll)
  · intro l
    rw [hwn (e.symm l), Equiv.apply_symm_apply]
  · intro hgq
    apply hdetne
    rw [← hdetA, IsLocalRing.residue_eq_zero_iff, ← hmapq]
    exact Ideal.mem_map_of_mem _ hgq

theorem linearIndependent_tmul_of_isRegularParameterSystem (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (n : ℕ)
    (z : Fin n → A) (hz : IsRegularParameterSystem A n z) (y : Fin n → IsLocalRing.maximalIdeal A)
    (hy : ∀ i, (y i : A) = z i) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : Fin n => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (y i)) := by
  classical
  have hfin : Module.Finite A ↥(IsLocalRing.maximalIdeal A) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hyspan : Submodule.span A (Set.range y) = ⊤ := by
    apply Submodule.map_injective_of_injective (IsLocalRing.maximalIdeal A).subtype_injective
    rw [Submodule.map_span, Submodule.map_subtype_top]
    refine Eq.trans ?_ hz.1
    show Submodule.span A _ = Submodule.span A _
    congr 1
    ext t
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hy i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨y i, ⟨i, rfl⟩, hy i⟩
  have htop : ⊤ ≤ Submodule.span (IsLocalRing.ResidueField A)
      (Set.range fun i : Fin n => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (y i)) := by
    have h1 := Submodule.baseChange_span (R := A) (IsLocalRing.ResidueField A) (Set.range y)
    rw [hyspan, Submodule.baseChange_top] at h1
    rw [h1, ← Set.range_comp]
    exact le_of_eq rfl
  have hle : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] ↥(IsLocalRing.maximalIdeal A)) ≤ n := by
    have h2 := finrank_range_le_card (R := IsLocalRing.ResidueField A)
      (fun i : Fin n => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (y i))
    rw [Set.finrank, top_le_iff.mp htop, finrank_top, Fintype.card_fin] at h2
    exact h2
  have hge : n ≤ Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] ↥(IsLocalRing.maximalIdeal A)) := by
    obtain ⟨y', hy'⟩ : ∃ y' : Fin (Module.finrank (IsLocalRing.ResidueField A)
        (IsLocalRing.ResidueField A ⊗[A] ↥(IsLocalRing.maximalIdeal A))) →
        ↥(IsLocalRing.maximalIdeal A),
        ∀ i, (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (y' i)
          = Module.finBasis (IsLocalRing.ResidueField A)
              (IsLocalRing.ResidueField A ⊗[A] ↥(IsLocalRing.maximalIdeal A)) i := by
      have hsurj : Function.Surjective
          (TensorProduct.mk A (IsLocalRing.ResidueField A) ↥(IsLocalRing.maximalIdeal A) 1) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => exact ⟨0, by simp⟩
        | tmul a m =>
          obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
          refine ⟨a • m, ?_⟩
          rw [TensorProduct.mk_apply, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
            IsLocalRing.ResidueField.algebraMap_eq]
        | add a b ha hb =>
          obtain ⟨a', rfl⟩ := ha
          obtain ⟨b', rfl⟩ := hb
          exact ⟨a' + b', map_add _ _ _⟩
      choose y' hy' using fun i => hsurj (Module.finBasis (IsLocalRing.ResidueField A)
          (IsLocalRing.ResidueField A ⊗[A] ↥(IsLocalRing.maximalIdeal A)) i)
      exact ⟨y', hy'⟩
    have hspan : Submodule.span A (Set.range y') = ⊤ :=
      IsLocalRing.span_eq_top_of_tmul_eq_basis y'
        (Module.finBasis (IsLocalRing.ResidueField A)
          (IsLocalRing.ResidueField A ⊗[A] ↥(IsLocalRing.maximalIdeal A)))
        (fun i => hy' i)
    have h3 := congrArg (Submodule.map (IsLocalRing.maximalIdeal A).subtype) hspan
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h3
    have h4 := Submodule.spanFinrank_span_le_ncard_of_finite (R := A)
      (Set.finite_range ((IsLocalRing.maximalIdeal A).subtype ∘ y'))
    rw [h3] at h4
    have h5 : (Set.range ((IsLocalRing.maximalIdeal A).subtype ∘ y')).ncard ≤
        Module.finrank (IsLocalRing.ResidueField A)
          (IsLocalRing.ResidueField A ⊗[A] ↥(IsLocalRing.maximalIdeal A)) := by
      have := Set.ncard_image_le (f := (IsLocalRing.maximalIdeal A).subtype ∘ y') (Set.finite_univ)
      rw [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      exact this
    have h6 := ringKrullDim_le_spanFinrank_maximalIdeal A
    rw [← hz.2] at h6
    have h7 : n ≤ (IsLocalRing.maximalIdeal A).spanFinrank := by exact_mod_cast h6
    omega
  exact linearIndependent_of_top_le_span_of_card_eq_finrank htop
    (by rw [Fintype.card_fin]; omega)

theorem linearIndependent_tmul_of_unit_mul_isRegularParameterSystem (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (n : ℕ)
    (z : Fin n → A) (hz : IsRegularParameterSystem A n z) (h : ℕ) (κ : Fin h → Fin n)
    (hκ : Function.Injective κ) (g : Fin h → IsLocalRing.maximalIdeal A) (u : Fin h → A) (hu : ∀ l, IsUnit (u l))
    (hg : ∀ l, (g l : A) = u l * z (κ l)) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun l : Fin h => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (g l)) := by
  classical
  have hzm : ∀ i, z i ∈ IsLocalRing.maximalIdeal A := fun i => by
    rw [← hz.1]; exact Ideal.subset_span ⟨i, rfl⟩
  have h1 := (linearIndependent_tmul_of_isRegularParameterSystem A n z hz (fun i => ⟨z i, hzm i⟩) (fun _ => rfl)).comp κ hκ
  have hun : ∀ l, IsUnit (IsLocalRing.residue A (u l)) := fun l => (hu l).map _
  have h2 := h1.units_smul (fun l => (hun l).unit)
  convert h2 using 1
  funext l
  have hgl : g l = u l • (⟨z (κ l), hzm (κ l)⟩ : IsLocalRing.maximalIdeal A) :=
    Subtype.ext (by simpa using hg l)
  show _ = (hun l).unit • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
    (⟨z (κ l), hzm (κ l)⟩ : IsLocalRing.maximalIdeal A))
  rw [hgl, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq,
    Units.smul_def, IsUnit.unit_spec, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.StrictNormalCrossingPosition
