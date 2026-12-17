import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.JacobianCotangentIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.JacobianCriterionCharZero
open IsLocalRing MvPolynomial

theorem exists_det_submatrix_ne_zero_of_linearIndependent {K : Type*} [Field K] {c N : ℕ} (M : Matrix (Fin c) (Fin N) K)
    (h : LinearIndependent K M.row) : ∃ s : Fin c ↪ Fin N, (Matrix.of fun j k => M j (s k)).det ≠ 0 := by
  have hr : M.rank = c := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card h, Fintype.card_fin]
  have htop : Submodule.span K (Set.range M.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Matrix.finrank_span_range_col, hr, Module.finrank_fin_fun])
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K M.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = c := by
    have h2 := finrank_span_eq_card hli
    rw [hsp, htop, finrank_top, Module.finrank_fin_fun] at h2
    exact h2.symm
  let e := Fintype.equivFinOfCardEq hcard
  let s : Fin c ↪ Fin N := ⟨a ∘ e.symm, ha.comp e.symm.injective⟩
  refine ⟨s, ?_⟩
  have hli' : LinearIndependent K (Matrix.of fun j k => M j (s k)).col :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hli')).ne_zero

theorem D_algebraMap_eq_sum_pderiv_smul {R σ S : Type*} [CommRing R] [CommRing S] [Fintype σ]
    [Algebra (MvPolynomial σ R) S] [Algebra R S] [IsScalarTower R (MvPolynomial σ R) S]
    (F : MvPolynomial σ R) : KaehlerDifferential.D R S (algebraMap (MvPolynomial σ R) S F) =
    ∑ i, algebraMap _ S (pderiv i F) • KaehlerDifferential.D R S (algebraMap (MvPolynomial σ R) S (X i)) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    have : algebraMap (MvPolynomial σ R) S (C a) = algebraMap R S a := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp [this]
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_smul, Finset.sum_add_distrib,
      pderiv_X, Finset.smul_sum, mul_smul]
    congr 1
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp

theorem one_tmul_D_sum_eq_zero {R σ B ι : Type*} [CommRing R] [CommRing B] [IsLocalRing B] [Fintype σ] [Fintype ι]
    [Algebra (MvPolynomial σ R) B] [Algebra R B] [IsScalarTower R (MvPolynomial σ R) B]
    (F : ι → MvPolynomial σ R) (b : ι → B) (hF : ∀ j, algebraMap _ B (F j) ∈ maximalIdeal B)
    (h : ∀ i, ∑ j, residue B (b j) * residue B (algebraMap _ B (pderiv i (F j))) = 0) :
    (1 : ResidueField B) ⊗ₜ[B] KaehlerDifferential.D R B (∑ j, b j * algebraMap _ B (F j)) = 0 := by
  have e1 : ∀ j, (1 : ResidueField B) ⊗ₜ[B] KaehlerDifferential.D R B (b j * algebraMap _ B (F j)) =
      ∑ i, (residue B (b j) * residue B (algebraMap _ B (pderiv i (F j)))) •
        ((1 : ResidueField B) ⊗ₜ[B] KaehlerDifferential.D R B (algebraMap (MvPolynomial σ R) B (X i))) := by
    intro j
    rw [Derivation.leibniz, D_algebraMap_eq_sum_pderiv_smul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, TensorProduct.tmul_sum, Finset.smul_sum,
      ← algebraMap_smul (ResidueField B) (algebraMap _ B (F j)), ResidueField.algebraMap_eq,
      (residue_eq_zero_iff _).mpr (hF j), zero_smul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul (ResidueField B) (b j),
      ← algebraMap_smul (ResidueField B) (algebraMap _ B (pderiv i (F j))), ResidueField.algebraMap_eq,
      smul_smul]
  rw [map_sum, TensorProduct.tmul_sum, Finset.sum_congr rfl (fun j _ => e1 j), Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h, zero_smul, Finset.sum_const_zero]

variable {N : ℕ} (z : Ideal (IntMvPolynomial N)) [z.IsPrime]

theorem charZero_residueField_of_intCast_notMem (hz : ∀ n : ℤ, n ≠ 0 → (algebraMap ℤ (IntMvPolynomial N) n) ∉ z) :
    CharZero (ResidueField (Localization.AtPrime z)) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra hne
  have h1 : (n : ResidueField (Localization.AtPrime z)) =
      residue (Localization.AtPrime z) (algebraMap (IntMvPolynomial N) (Localization.AtPrime z) (n : IntMvPolynomial N)) := by
    simp
  rw [h1, residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime z) z]
    at hn
  exact hz n (by exact_mod_cast hne) (by simpa using hn)

theorem formallySmooth_residueField_of_intCast_notMem (hz : ∀ n : ℤ, n ≠ 0 → (algebraMap ℤ (IntMvPolynomial N) n) ∉ z) :
    Algebra.FormallySmooth ℤ (ResidueField (Localization.AtPrime z)) := by
  have := charZero_residueField_of_intCast_notMem z hz
  have : Algebra.EssFiniteType ℤ (ResidueField (Localization.AtPrime z)) :=
    inferInstanceAs (Algebra.EssFiniteType ℤ
      (Localization.AtPrime z ⧸ maximalIdeal (Localization.AtPrime z)))
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ℚ)
    (A := ResidueField (Localization.AtPrime z)) (fun x => by simp)
  have : Algebra.EssFiniteType ℚ (ResidueField (Localization.AtPrime z)) :=
    Algebra.EssFiniteType.of_comp ℤ ℚ (ResidueField (Localization.AtPrime z))
  have : Algebra.FormallySmooth ℚ (ResidueField (Localization.AtPrime z)) :=
    Algebra.FormallySmooth.of_perfectField
  have : Algebra.FormallySmooth ℤ ℚ := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors ℤ)
  exact Algebra.FormallySmooth.comp ℤ ℚ (ResidueField (Localization.AtPrime z))

theorem kerCotangentToTensor_injective (hz : ∀ n : ℤ, n ≠ 0 → (algebraMap ℤ (IntMvPolynomial N) n) ∉ z) :
    Function.Injective (KaehlerDifferential.kerCotangentToTensor ℤ (Localization.AtPrime z)
      (ResidueField (Localization.AtPrime z))) := by
  have := formallySmooth_residueField_of_intCast_notMem z hz
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := ℤ)
    (P := Localization.AtPrime z) (A := ResidueField (Localization.AtPrime z))
    residue_surjective).mp this
  exact Function.LeftInverse.injective (g := l) fun x => LinearMap.congr_fun hl x

theorem mem_maximalIdeal_sq_of_tmul_D_eq_zero (hz : ∀ n : ℤ, n ≠ 0 → (algebraMap ℤ (IntMvPolynomial N) n) ∉ z) (x : Localization.AtPrime z)
    (hx : x ∈ maximalIdeal (Localization.AtPrime z))
    (hD : (1 : ResidueField (Localization.AtPrime z)) ⊗ₜ[Localization.AtPrime z]
      KaehlerDifferential.D ℤ (Localization.AtPrime z) x = 0) :
    x ∈ maximalIdeal (Localization.AtPrime z) ^ 2 := by
  have hk : x ∈ RingHom.ker (algebraMap (Localization.AtPrime z)
      (ResidueField (Localization.AtPrime z))) := by
    rw [RingHom.mem_ker]
    exact (residue_eq_zero_iff x).mpr hx
  have h := kerCotangentToTensor_injective z hz (a₁ := (RingHom.ker (algebraMap (Localization.AtPrime z)
      (ResidueField (Localization.AtPrime z)))).toCotangent ⟨x, hk⟩) (a₂ := 0)
    (by rw [map_zero, KaehlerDifferential.kerCotangentToTensor_toCotangent]; exact hD)
  rw [Ideal.toCotangent_eq_zero] at h
  have he : RingHom.ker (algebraMap (Localization.AtPrime z)
      (ResidueField (Localization.AtPrime z))) = maximalIdeal (Localization.AtPrime z) := by
    ext y
    rw [RingHom.mem_ker]
    exact residue_eq_zero_iff y
  have h' : x ∈ RingHom.ker (algebraMap (Localization.AtPrime z)
      (ResidueField (Localization.AtPrime z))) ^ 2 := h
  rwa [he] at h'

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.JacobianCriterionCharZero
