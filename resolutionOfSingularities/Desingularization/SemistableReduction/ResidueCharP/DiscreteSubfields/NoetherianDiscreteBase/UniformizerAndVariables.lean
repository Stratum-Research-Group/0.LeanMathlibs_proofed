import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.HeightUnderIntegralExtension

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.DimensionOverDVR

open MvPolynomial

theorem isAlgebraic_of_isIntegral_pow_mul {B A K : Type*} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A] [Field K]
    [Algebra B A] [Algebra A K] [Algebra B K] [IsScalarTower B A K] [IsFractionRing A K] {r : A} (hr0 : r ≠ 0)
    (hri : IsIntegral B r) (hr : ∀ x, ∃ m, IsIntegral B (r ^ m * x)) : Algebra.IsAlgebraic B K := by
  have hint : ∀ y : A, IsIntegral B y → IsAlgebraic B (algebraMap A K y) := fun y hy =>
    (hy.map (IsScalarTower.toAlgHom B A K)).isAlgebraic
  have hA : ∀ a : A, IsAlgebraic B (algebraMap A K a) := by
    intro a
    obtain ⟨m, hm⟩ := hr a
    have hrm : algebraMap A K (r ^ m) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A K)]
      exact pow_ne_zero _ hr0
    have h1 : algebraMap A K a = algebraMap A K (r ^ m * a) * (algebraMap A K (r ^ m))⁻¹ := by
      rw [map_mul]
      field_simp
    rw [h1]
    exact (hint _ hm).mul (IsAlgebraic.inv_iff.mpr (hint _ (hri.pow m)))
  refine ⟨fun z => ?_⟩
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  rw [div_eq_mul_inv]
  exact (hA x).mul (IsAlgebraic.inv_iff.mpr (hA y))

theorem trdeg_eq_of_isAlgebraic (O B F K : Type u) [CommRing O] [IsDomain O] [CommRing B] [IsDomain B] [Field F]
    [Field K] [Algebra O B] [Algebra O F] [Algebra O K] [Algebra F K] [Algebra B K] [IsScalarTower O F K]
    [IsScalarTower O B K] [IsFractionRing O F] [FaithfulSMul B K] [FaithfulSMul O B] [Algebra.IsAlgebraic B K] :
    Algebra.trdeg F K = Algebra.trdeg O B := by
  have h1 := trdeg_add_eq O F (A := K)
  have h2 := trdeg_add_eq O B (A := K)
  have : Algebra.IsAlgebraic O F := IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic F F)
  rw [trdeg_eq_zero (R := O) (A := F), zero_add] at h1
  rw [trdeg_eq_zero (R := B) (A := K), add_zero] at h2
  rw [h1, h2]

theorem trdeg_eq_of_quasiFiniteAt_of_height_le (O B A F K : Type u) [CommRing O] [IsDomain O] [CommRing B] [IsDomain B] [CommRing A] [IsDomain A]
    [Field F] [Field K] [Algebra O B] [Algebra O F] [Algebra O K] [Algebra F K] [Algebra B K] [Algebra B A]
    [Algebra A K] [IsScalarTower O F K] [IsScalarTower O B K] [IsScalarTower B A K] [IsFractionRing O F]
    [IsFractionRing A K] [FaithfulSMul O B] [Algebra.FiniteType B A] [IsNoetherianRing A]
    (𝔭 : Ideal A) [𝔭.IsPrime] [Algebra.QuasiFiniteAt B 𝔭]
    (hht : (𝔭.comap (algebraMap B A)).height ≤ 𝔭.height) :
    Algebra.trdeg F K = Algebra.trdeg O B := by
  obtain ⟨r, hrP, hri, hr⟩ := Algebra.zariskisMainProperty_iff.mp
    (Algebra.ZariskisMainProperty.of_finiteType (R := B) 𝔭)
  have hinj : Function.Injective (algebraMap B A) := by
    by_contra hcon
    rw [RingHom.injective_iff_ker_eq_bot] at hcon
    have h1 := height_add_one_le_height_comap (algebraMap B A) hcon 𝔭
      (fun P1 P2 h1 _ h12 h2 => comap_lt_comap_of_isIntegral_pow_mul hr hrP P1 P2 h1 h12 h2)
    have h2 := h1.trans hht
    rw [ENat.add_one_le_iff (Ideal.height_ne_top_of_isPrime)] at h2
    exact lt_irrefl _ h2
  have : FaithfulSMul B K := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq B A K]
    exact (IsFractionRing.injective A K).comp hinj
  have hr0 : r ≠ 0 := fun h => hrP (h ▸ 𝔭.zero_mem)
  have : Algebra.IsAlgebraic B K := isAlgebraic_of_isIntegral_pow_mul (A := A) hr0 hri hr
  exact trdeg_eq_of_isAlgebraic O B F K

section
variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] {d h : ℕ}

noncomputable def uniformizerAndVariables (d h : ℕ) (ϖ : O) : Set (MvPolynomial (Fin d ⊕ Fin h) O) :=
  insert (C ϖ) (Set.range fun i : Fin h => X (Sum.inr i))

theorem sub_aeval_inl_zero_mem_span (ϖ : O) (P : MvPolynomial (Fin d ⊕ Fin h) O) :
    P - aeval (Sum.elim (fun i => X (Sum.inl i)) (fun _ => 0) : Fin d ⊕ Fin h → MvPolynomial (Fin d ⊕ Fin h) O) P
      ∈ Ideal.span (uniformizerAndVariables d h ϖ) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, MvPolynomial.algebraMap_eq, sub_self]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    set ψ : MvPolynomial (Fin d ⊕ Fin h) O →ₐ[O] MvPolynomial (Fin d ⊕ Fin h) O :=
      (aeval (Sum.elim (fun i => X (Sum.inl i)) (fun _ => 0) :
      Fin d ⊕ Fin h → MvPolynomial (Fin d ⊕ Fin h) O)) with hψ
    have h1 : p * X i - ψ p * ψ (X i) = (p - ψ p) * X i + ψ p * (X i - ψ (X i)) := by ring
    rw [h1]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    rcases i with i | j
    · simp [hψ]
    · simp only [hψ, aeval_X, Sum.elim_inr, sub_zero]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

theorem aeval_inl_zero_eq_rename (P : MvPolynomial (Fin d ⊕ Fin h) O) :
    aeval (Sum.elim (fun i => X (Sum.inl i)) (fun _ => 0) : Fin d ⊕ Fin h → MvPolynomial (Fin d ⊕ Fin h) O) P =
      rename Sum.inl (aeval (Sum.elim X (fun _ => 0) : Fin d ⊕ Fin h → MvPolynomial (Fin d) O) P) := by
  have : (aeval (Sum.elim (fun i => X (Sum.inl i)) (fun _ => 0) :
      Fin d ⊕ Fin h → MvPolynomial (Fin d ⊕ Fin h) O) :
        MvPolynomial (Fin d ⊕ Fin h) O →ₐ[O] MvPolynomial (Fin d ⊕ Fin h) O) =
      (rename Sum.inl).comp (aeval (Sum.elim X (fun _ => 0) : Fin d ⊕ Fin h → MvPolynomial (Fin d) O)) := by
    apply MvPolynomial.algHom_ext
    rintro (i | j) <;> simp
  rw [this]
  rfl

theorem comap_aeval_eq_span_uniformizerAndVariables (ϖ : O) (W : Fin d → A) (s : Fin h → A) (𝔭 : Ideal A) (hϖ : algebraMap O A ϖ ∈ 𝔭)
    (hs : ∀ i, s i ∈ 𝔭)
    (hW : ∀ P : MvPolynomial (Fin d) O, aeval W P ∈ 𝔭 → ∀ m, P.coeff m ∈ Ideal.span {ϖ}) :
    𝔭.comap (aeval (Sum.elim W s) : MvPolynomial (Fin d ⊕ Fin h) O →ₐ[O] A).toRingHom =
      Ideal.span (uniformizerAndVariables d h ϖ) := by
  have hle : Ideal.span (uniformizerAndVariables d h ϖ) ≤
      𝔭.comap (aeval (Sum.elim W s) : MvPolynomial (Fin d ⊕ Fin h) O →ₐ[O] A).toRingHom := by
    rw [Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · simpa using hϖ
    · simpa using hs i
  refine le_antisymm ?_ hle
  intro P hP
  have h1 := sub_aeval_inl_zero_mem_span (d := d) (h := h) ϖ P
  have h2 := hle h1
  have h3 := Ideal.sub_mem _ hP h2
  rw [sub_sub_cancel, aeval_inl_zero_eq_rename] at h3
  have h4 : aeval W (aeval (Sum.elim X (fun _ => 0) : Fin d ⊕ Fin h → MvPolynomial (Fin d) O) P) ∈ 𝔭 := by
    have : aeval (Sum.elim W s) (rename Sum.inl
      (aeval (Sum.elim X (fun _ => 0) : Fin d ⊕ Fin h → MvPolynomial (Fin d) O) P)) ∈ 𝔭 := h3
    rwa [aeval_rename, Sum.elim_comp_inl] at this
  have h5 := MvPolynomial.mem_map_C_iff.mpr (hW _ h4)
  have h6 := Ideal.mem_map_of_mem (rename (Sum.inl : Fin d → Fin d ⊕ Fin h) :
    MvPolynomial (Fin d) O →ₐ[O] MvPolynomial (Fin d ⊕ Fin h) O).toRingHom h5
  rw [Ideal.map_map, Ideal.map_span, Set.image_singleton] at h6
  have h7 : Ideal.span {((rename (Sum.inl : Fin d → Fin d ⊕ Fin h) :
      MvPolynomial (Fin d) O →ₐ[O] MvPolynomial (Fin d ⊕ Fin h) O).toRingHom.comp C) ϖ} ≤
      Ideal.span (uniformizerAndVariables d h ϖ) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    apply Ideal.subset_span
    left
    simp
  have h8 := Ideal.add_mem _ h1 (h7 h6)
  rw [aeval_inl_zero_eq_rename] at h8
  convert h8 using 1
  exact (sub_add_cancel P _).symm

theorem height_span_uniformizerAndVariables_le [IsNoetherianRing O] (ϖ : O) (q : Ideal (MvPolynomial (Fin d ⊕ Fin h) O)) [hq : q.IsPrime]
    (hqe : q = Ideal.span (uniformizerAndVariables d h ϖ)) : q.height ≤ (h : ℕ∞) + 1 := by
  classical
  have hmin : q ∈ (Ideal.span (((insert (C ϖ) (Finset.univ.image fun i : Fin h => X (Sum.inr i)) :
      Finset (MvPolynomial (Fin d ⊕ Fin h) O))) : Set (MvPolynomial (Fin d ⊕ Fin h) O))).minimalPrimes := by
    have : (((insert (C ϖ) (Finset.univ.image fun i : Fin h => X (Sum.inr i)) :
      Finset (MvPolynomial (Fin d ⊕ Fin h) O))) : Set (MvPolynomial (Fin d ⊕ Fin h) O)) = uniformizerAndVariables d h ϖ := by
      simp [uniformizerAndVariables]
    rw [this, ← hqe]
    exact ⟨⟨hq, le_rfl⟩, fun _ hb _ => hb.2⟩
  refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans ?_
  have h1 := Finset.card_insert_le (C ϖ) (Finset.univ.image fun i : Fin h =>
    (X (Sum.inr i) : MvPolynomial (Fin d ⊕ Fin h) O))
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin h))) (f := fun i : Fin h =>
    (X (Sum.inr i) : MvPolynomial (Fin d ⊕ Fin h) O))
  rw [Finset.card_univ, Fintype.card_fin] at h2
  exact_mod_cast h1.trans (by omega)

end

end Desingularization.SemistableReduction.LevelIdeals.DimensionOverDVR
