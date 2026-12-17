import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FormalFiberRegularityProperties
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.FormallySmoothOfRegular
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.JacobianAtPoint

open Module

theorem exists_det_submatrix_ne_zero_of_linearIndependent {K : Type*} [Field K] {h n : ℕ} (N : Matrix (Fin h) (Fin n) K)
    (hN : LinearIndependent K N.row) :
    ∃ i : Fin h → Fin n, (Matrix.of fun k j => N j (i k)).det ≠ 0 := by
  have hr : N.rank = h := by simpa using hN.rank_matrix
  rw [← Matrix.finrank_span_range_col] at hr
  have htop : Submodule.span K (Set.range N.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa using hr)
  obtain ⟨ι, a, ha, hsp, hli⟩ := exists_linearIndependent' K N.col
  have : Finite ι := Finite.of_injective a ha
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = h := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hsp, htop]
    simp
  let e : Fin h ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hli2 : LinearIndependent K (Matrix.of fun k j => N j ((a ∘ e) k)).row := by
    have heq : (Matrix.of fun k j => N j ((a ∘ e) k)).row = (N.col ∘ a) ∘ e := by
      ext k j; rfl
    rw [heq]; exact hli.comp e e.injective
  have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hli2
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem D_algebraMap_eq_sum_pderiv (O P : Type*) [CommRing O] [CommRing P] [Algebra O P] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) O) P] [IsScalarTower O (MvPolynomial (Fin n) O) P]
    (y : MvPolynomial (Fin n) O) :
    KaehlerDifferential.D O P (algebraMap _ P y) =
      ∑ i, algebraMap _ P (MvPolynomial.pderiv i y) •
        KaehlerDifferential.D O P (algebraMap _ P (MvPolynomial.X i : MvPolynomial (Fin n) O)) := by
  induction y using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap]
    simp
  | add f g hf hg => simp only [map_add, hf, hg, add_smul, Finset.sum_add_distrib]
  | mul_X f k hf =>
    rw [map_mul, Derivation.leibniz, hf]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, add_smul,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, mul_smul, ← Finset.smul_sum]
    congr 1
    simp only [apply_ite (algebraMap (MvPolynomial (Fin n) O) P), map_zero, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem formallySmooth_residueField_of_charZero (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharP (ResidueField O) p] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) O)) [J.IsPrime] (hJ0 : CharZero J.ResidueField) :
    Algebra.FormallySmooth O J.ResidueField := by
  have hinj : Function.Injective (algebraMap O J.ResidueField) := by
    by_contra hne
    have hQ : (RingHom.ker (algebraMap O J.ResidueField)).IsPrime := RingHom.ker_isPrime _
    have hQbot : RingHom.ker (algebraMap O J.ResidueField) ≠ ⊥ :=
      fun h => hne ((RingHom.injective_iff_ker_eq_bot _).mpr h)
    have hmax := IsPrime.to_maximal_ideal (hpi := hQ) hQbot
    have hQm := IsLocalRing.eq_maximalIdeal hmax
    have hp : (p : O) ∈ maximalIdeal O := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]; exact CharP.cast_eq_zero _ p
    rw [← hQm, RingHom.mem_ker, map_natCast] at hp
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp
  have : FaithfulSMul O J.ResidueField := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let _ : Algebra (FractionRing O) J.ResidueField := FractionRing.liftAlgebra O _
  have := FractionRing.isScalarTower_liftAlgebra O J.ResidueField
  have : CharZero (FractionRing O) := ⟨fun a b hab => Nat.cast_injective (R := J.ResidueField)
    (by simpa only [map_natCast] using congrArg (algebraMap (FractionRing O) J.ResidueField) hab)⟩
  have : Algebra.EssFiniteType O (Localization.AtPrime J) := Algebra.EssFiniteType.comp O
    (MvPolynomial (Fin n) O) _
  have : Algebra.EssFiniteType (Localization.AtPrime J) J.ResidueField :=
    Algebra.EssFiniteType.of_surjective (Algebra.ofId _ _) IsLocalRing.residue_surjective
  have : Algebra.EssFiniteType O J.ResidueField :=
    Algebra.EssFiniteType.comp O (Localization.AtPrime J) _
  have : Algebra.EssFiniteType (FractionRing O) J.ResidueField := Algebra.EssFiniteType.of_comp O _ _
  have : Algebra.FormallySmooth (FractionRing O) J.ResidueField :=
    Algebra.FormallySmooth.of_perfectField
  have : Algebra.FormallySmooth O (FractionRing O) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors O)
  exact Algebra.FormallySmooth.comp O (FractionRing O) _

theorem span_toCotangent_eq_top_iff_span_eq_maximalIdeal (P : Type*) [CommRing P] [IsLocalRing P] [IsNoetherianRing P] {ι : Type*}
    (f : ι → P) (hf : ∀ i, f i ∈ maximalIdeal P) :
    Submodule.span (ResidueField P)
        (Set.range fun i => (maximalIdeal P).toCotangent ⟨f i, hf i⟩) = ⊤ ↔
      Ideal.span (Set.range f) = maximalIdeal P := by
  have h1 : (Set.range fun i => (maximalIdeal P).toCotangent ⟨f i, hf i⟩) =
      (maximalIdeal P).toCotangent '' Set.range (fun i => (⟨f i, hf i⟩ : maximalIdeal P)) := by
    rw [← Set.range_comp]; rfl
  rw [h1, CotangentSpace.span_image_eq_top_iff]
  have h2 : (Submodule.span P (Set.range (fun i => (⟨f i, hf i⟩ : maximalIdeal P)))).map
      (maximalIdeal P).subtype = Ideal.span (Set.range f) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  constructor
  · intro h; rw [← h2, h, Submodule.map_subtype_top]
  · intro h
    apply Submodule.map_injective_of_injective (maximalIdeal P).injective_subtype
    rw [h2, h, Submodule.map_subtype_top]

theorem exists_span_eq_and_det_pderiv_not_mem (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharP (ResidueField O) p] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) O)) [J.IsPrime] (hJ0 : CharZero J.ResidueField) :
    ∃ (h : ℕ) (y : Fin h → MvPolynomial (Fin n) O) (i : Fin h → Fin n), (∀ j, y j ∈ J) ∧
      (Ideal.span (Set.range y)).map (algebraMap _ (Localization.AtPrime J)) =
        J.map (algebraMap _ (Localization.AtPrime J)) ∧
      (Matrix.of fun k j => MvPolynomial.pderiv (i k) (y j)).det ∉ J := by
  classical
  have hfs := formallySmooth_residueField_of_charZero p O J hJ0
  have hmem : ∀ x ∈ J, algebraMap (MvPolynomial (Fin n) O) (Localization.AtPrime J) x ∈
      maximalIdeal (Localization.AtPrime J) := fun x hx =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime J) J x).mpr hx
  have hres0 : ∀ x ∈ J, algebraMap (Localization.AtPrime J) J.ResidueField
      (algebraMap (MvPolynomial (Fin n) O) (Localization.AtPrime J) x) = 0 := fun x hx =>
    (IsLocalRing.residue_eq_zero_iff _).mpr (hmem x hx)
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian J : J.FG)
  have hGJ : ∀ g ∈ G, g ∈ J := fun g hg => hG ▸ Ideal.subset_span hg
  let v : G → CotangentSpace (Localization.AtPrime J) := fun g =>
    (maximalIdeal _).toCotangent ⟨algebraMap _ _ (g : MvPolynomial (Fin n) O), hmem _ (hGJ _ g.2)⟩
  have hv : Submodule.span (ResidueField (Localization.AtPrime J)) (Set.range v) = ⊤ := by
    refine (span_toCotangent_eq_top_iff_span_eq_maximalIdeal _ (fun g : G => algebraMap _ (Localization.AtPrime J)
      (g : MvPolynomial (Fin n) O)) (fun g => hmem _ (hGJ _ g.2))).mpr ?_
    have h1 : Ideal.map (algebraMap (MvPolynomial (Fin n) O) (Localization.AtPrime J))
        (Ideal.span (G : Set (MvPolynomial (Fin n) O))) = Ideal.span (Set.range fun g : G =>
          algebraMap _ (Localization.AtPrime J) (g : MvPolynomial (Fin n) O)) := by
      rw [Ideal.map_span]; congr 1; ext z; simp
    rw [← h1, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact congrArg _ hG
  obtain ⟨ι, a, ha, hsp, hli⟩ := exists_linearIndependent' (ResidueField (Localization.AtPrime J)) v
  have : Finite ι := Finite.of_injective a ha
  let e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  let y : Fin (Nat.card ι) → MvPolynomial (Fin n) O := fun j => ((a (e j) : G) : MvPolynomial (Fin n) O)
  have hyJ : ∀ j, y j ∈ J := fun j => hGJ _ (a (e j)).2
  have hyspan : Ideal.span (Set.range fun j => algebraMap _ (Localization.AtPrime J) (y j)) =
      maximalIdeal _ := by
    refine (span_toCotangent_eq_top_iff_span_eq_maximalIdeal _ _ (fun j => hmem _ (hyJ j))).mp ?_
    have hr : (Set.range fun j => (maximalIdeal (Localization.AtPrime J)).toCotangent
        ⟨algebraMap _ _ (y j), hmem _ (hyJ j)⟩) = Set.range (v ∘ a) := by
      ext z; simp only [Set.mem_range, Function.comp]; constructor
      · rintro ⟨j, rfl⟩; exact ⟨e j, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨e.symm t, by simp [y, v]⟩
    rw [hr, hsp, hv]
  let N : Matrix (Fin (Nat.card ι)) (Fin n) J.ResidueField := fun j i =>
    algebraMap _ J.ResidueField (MvPolynomial.pderiv i (y j))
  have hN : LinearIndependent J.ResidueField N.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j0
    choose a' ha' using fun j => (show Function.Surjective
      (algebraMap (Localization.AtPrime J) J.ResidueField) from IsLocalRing.residue_surjective) (g j)
    let x : Localization.AtPrime J := ∑ j, a' j * algebraMap _ _ (y j)
    have hxm : x ∈ maximalIdeal _ :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hmem _ (hyJ j))
    have hxker : x ∈ RingHom.ker (algebraMap (Localization.AtPrime J) J.ResidueField) :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hxm
    have key : ∀ (c : Localization.AtPrime J) (w : Ω[Localization.AtPrime J⁄O]),
        (1 : J.ResidueField) ⊗ₜ[Localization.AtPrime J] (c • w) =
          algebraMap _ J.ResidueField c • ((1 : J.ResidueField) ⊗ₜ[Localization.AtPrime J] w) := by
      intro c w; rw [TensorProduct.tmul_smul, algebraMap_smul]
    have hcol : ∀ i, ∑ j, g j * N j i = 0 := fun i => by
      simpa [Finset.sum_apply] using congrFun hg i
    have hD : (1 : J.ResidueField) ⊗ₜ[Localization.AtPrime J]
        KaehlerDifferential.D O (Localization.AtPrime J) x = 0 := by
      have e1 : (1 : J.ResidueField) ⊗ₜ[Localization.AtPrime J]
          KaehlerDifferential.D O (Localization.AtPrime J) x = ∑ j, g j • ∑ i, N j i •
            ((1 : J.ResidueField) ⊗ₜ[Localization.AtPrime J] KaehlerDifferential.D O
              (Localization.AtPrime J) (algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin n) O))) := by
        simp only [x, map_sum, Derivation.leibniz, TensorProduct.tmul_sum, TensorProduct.tmul_add, key,
          hres0 _ (hyJ _), zero_smul, add_zero, ha']
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [D_algebraMap_eq_sum_pderiv, TensorProduct.tmul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [key, ← IsScalarTower.algebraMap_apply]
      rw [e1]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, hcol, zero_smul, Finset.sum_const_zero]
    have hsq := AdmissibleModification.FormalSmoothnessOfRegular.mem_ker_sq_of_one_tmul_D_eq_zero O (Localization.AtPrime J) J.ResidueField
      IsLocalRing.residue_surjective x hxker hD
    rw [show RingHom.ker (algebraMap (Localization.AtPrime J) J.ResidueField) =
      maximalIdeal _ from IsLocalRing.ker_residue] at hsq
    have hcot : (maximalIdeal (Localization.AtPrime J)).toCotangent ⟨x, hxm⟩ = 0 :=
      (Ideal.toCotangent_eq_zero _ _).mpr hsq
    have hsum : ∑ j, g j • ((v ∘ a) ∘ e) j = 0 := by
      rw [← hcot]
      have hx : (⟨x, hxm⟩ : maximalIdeal (Localization.AtPrime J)) =
          ∑ j, a' j • (⟨algebraMap _ _ (y j), hmem _ (hyJ j)⟩ : maximalIdeal (Localization.AtPrime J)) := by
        apply Subtype.ext; simp [x, smul_eq_mul]
      rw [hx, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← ha' j, algebraMap_smul]; rfl
    exact Fintype.linearIndependent_iff.mp (hli.comp e e.injective) g hsum j0
  obtain ⟨i, hi⟩ := exists_det_submatrix_ne_zero_of_linearIndependent N hN
  refine ⟨Nat.card ι, y, i, hyJ, ?_, ?_⟩
  · rw [Ideal.map_span, ← Set.range_comp]
    exact hyspan.trans Localization.AtPrime.map_eq_maximalIdeal.symm
  · intro hdet
    apply hi
    have h0 : algebraMap (MvPolynomial (Fin n) O) J.ResidueField
        (Matrix.of fun k j => MvPolynomial.pderiv (i k) (y j)).det = 0 := by
      rw [IsScalarTower.algebraMap_apply _ (Localization.AtPrime J) J.ResidueField]
      exact hres0 _ hdet
    rw [RingHom.map_det] at h0
    rw [← h0]; rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.JacobianAtPoint

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

theorem jacobianCriterionAtCharZeroPrime : JacobianCriterionAtCharZeroPrime.{u} := by
  intro p _ O _ _ _ _ _ n J _ hJ0
  exact JacobianAtPoint.exists_span_eq_and_det_pderiv_not_mem p O n J hJ0

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
