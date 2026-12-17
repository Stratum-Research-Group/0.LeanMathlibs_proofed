import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.SymmetricAlgebraIdeal
import Mathlib.RingTheory.RegularLocalRing.Polynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraIsVectorBundle
open MvPolynomial
universe u
variable {Λ : Type u} [CommRing Λ] {r N₀ m' : ℕ}
variable (II : Ideal (PresentationRing Λ r N₀)) (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀))

theorem isWeightedHomogeneous_det_topLeftBlock {M : Type} [AddCommGroup M] (w : Fin r ⊕ Fin N₀ → M) (d : Fin m' → M)
    (hE : ∀ i j, IsWeightedHomogeneous w (E i j) (d j - d i)) (J : Finset (Fin m')) :
    IsWeightedHomogeneous w (topLeftBlock E J).det 0 := by
  rw [Matrix.det_apply, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  rw [mem_weightedHomogeneousSubmodule]
  have := IsWeightedHomogeneous.prod Finset.univ (fun i : J => topLeftBlock E J (σ i) i) (fun i => d i.1 - d (σ i).1)
    (fun i _ => hE _ _)
  convert this using 1
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i : J => d i.1), sub_self]

noncomputable def restrictedToPolynomial (J : Finset (Fin m')) :
    MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {j // j ∈ J})) Λ →+* MvPolynomial J (PresentationRing Λ r N₀ ⧸ II) :=
  eval₂Hom ((C).comp ((Ideal.Quotient.mk II).comp C))
    (Sum.elim (fun a => C (Ideal.Quotient.mk II (X (Sum.inl a))))
      (Sum.elim (fun y => C (Ideal.Quotient.mk II (X (Sum.inr y)))) (fun j => X j)))

theorem bundleToPolynomial_symSubsetEval (J : Finset (Fin m')) (g : MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {j // j ∈ J})) Λ) :
    bundleToPolynomial II E (symSubsetEval J g) = matrixSubstitution (E.map (Ideal.Quotient.mk II)) J (restrictedToPolynomial II J g) := by
  have : (bundleToPolynomial II E).comp (symSubsetEval (m' := m') J).toRingHom =
      (matrixSubstitution (E.map (Ideal.Quotient.mk II)) J).comp (restrictedToPolynomial II J) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [bundleToPolynomial, symSubsetEval, restrictedToPolynomial, matrixSubstitution, MvPolynomial.algebraMap_eq]
    · rintro (a | y | j)
      · simp [bundleToPolynomial, symSubsetEval, restrictedToPolynomial, matrixSubstitution]
      · simp [bundleToPolynomial, symSubsetEval, restrictedToPolynomial, matrixSubstitution]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, symSubsetEval, aeval_X, Sum.elim_inr,
          bundleToPolynomial_symVar, restrictedToPolynomial, eval₂Hom_X', matrixSubstitution, Matrix.map_apply]
  exact RingHom.congr_fun this g

noncomputable def restrictedPolynomialToBase (J : Finset (Fin m')) :
    MvPolynomial J (PresentationRing Λ r N₀ ⧸ II) →+*
      MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {j // j ∈ J})) Λ ⧸ Ideal.map (symBaseInclusion J) II :=
  eval₂Hom (Ideal.Quotient.lift II ((Ideal.Quotient.mk _).comp (symBaseInclusion J).toRingHom)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)))
    (fun j => Ideal.Quotient.mk _ (X (Sum.inr (Sum.inr j))))

theorem restrictedPolynomialToBase_comp_restrictedToPolynomial (J : Finset (Fin m')) : (restrictedPolynomialToBase II J).comp (restrictedToPolynomial II J) = Ideal.Quotient.mk _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply]
    simp only [restrictedToPolynomial, eval₂Hom_C, RingHom.comp_apply]
    rw [restrictedPolynomialToBase, eval₂Hom_C, Ideal.Quotient.lift_mk, RingHom.comp_apply]
    congr 1
    simp [symBaseInclusion]
  · rintro (a | y | j)
    · rw [RingHom.comp_apply]
      simp only [restrictedToPolynomial, eval₂Hom_X', Sum.elim_inl]
      rw [restrictedPolynomialToBase, eval₂Hom_C, Ideal.Quotient.lift_mk, RingHom.comp_apply]
      congr 1
      simp [symBaseInclusion]
    · rw [RingHom.comp_apply]
      simp only [restrictedToPolynomial, eval₂Hom_X', Sum.elim_inl, Sum.elim_inr]
      rw [restrictedPolynomialToBase, eval₂Hom_C, Ideal.Quotient.lift_mk, RingHom.comp_apply]
      congr 1
      simp [symBaseInclusion]
    · rw [RingHom.comp_apply]
      simp only [restrictedToPolynomial, eval₂Hom_X', Sum.elim_inr]
      rw [restrictedPolynomialToBase, eval₂Hom_X']

theorem mem_map_symBaseInclusion_of_injective (hidem : ∀ i j, (E * E - E) i j ∈ II) (J : Finset (Fin m'))
    (hinj : Function.Injective (matrixSubstitution (E.map (Ideal.Quotient.mk II)) J))
    (g : MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {j // j ∈ J})) Λ) (hg : symSubsetEval J g ∈ symmetricAlgebraIdeal II E) :
    g ∈ Ideal.map (symBaseInclusion J) II := by
  rw [← ker_bundleToPolynomial II E hidem, RingHom.mem_ker, bundleToPolynomial_symSubsetEval] at hg
  have h0 : restrictedToPolynomial II J g = 0 := hinj (by rw [hg, map_zero])
  have h := RingHom.congr_fun (restrictedPolynomialToBase_comp_restrictedToPolynomial II J) g
  rw [RingHom.comp_apply, h0, map_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 h.symm

section

noncomputable def restrictedPolynomialToBundle (J : Finset (Fin m')) :
    MvPolynomial J (PresentationRing Λ r N₀ ⧸ II) →+* PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal II E :=
  eval₂Hom (Ideal.Quotient.lift II ((Ideal.Quotient.mk (symmetricAlgebraIdeal II E)).comp (symInclusion (m' := m')).toRingHom)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))))
    (fun j => Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symVar j.1))

theorem restrictedPolynomialToBundle_C (J : Finset (Fin m')) (a : PresentationRing Λ r N₀) :
    restrictedPolynomialToBundle II E J (C (Ideal.Quotient.mk II a)) = Ideal.Quotient.mk _ (symInclusion (m' := m') a) := by
  rw [restrictedPolynomialToBundle, eval₂Hom_C, Ideal.Quotient.lift_mk]; rfl

theorem restrictedPolynomialToBundle_X (J : Finset (Fin m')) (j : J) : restrictedPolynomialToBundle II E J (X j) = Ideal.Quotient.mk _ (symVar j.1) := by
  rw [restrictedPolynomialToBundle, eval₂Hom_X']

theorem restrictedPolynomialToBundle_injective (hidem : ∀ i j, (E * E - E) i j ∈ II) (J : Finset (Fin m'))
    (hinj : Function.Injective (matrixSubstitution (E.map (Ideal.Quotient.mk II)) J)) :
    Function.Injective (restrictedPolynomialToBundle II E J) := by
  let pb : PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal II E →+* MvPolynomial (Fin m') (PresentationRing Λ r N₀ ⧸ II) :=
    Ideal.Quotient.lift _ (bundleToPolynomial II E) (fun a ha => RingHom.mem_ker.1 (symmetricAlgebraIdeal_le_ker II E hidem ha))
  have : pb.comp (restrictedPolynomialToBundle II E J) = matrixSubstitution (E.map (Ideal.Quotient.mk II)) J := by
    apply MvPolynomial.ringHom_ext
    · intro d
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
      rw [RingHom.comp_apply, restrictedPolynomialToBundle_C]
      simp only [pb, Ideal.Quotient.lift_mk, bundleToPolynomial_symInclusion, matrixSubstitution, eval₂Hom_C]
    · intro j
      rw [RingHom.comp_apply, restrictedPolynomialToBundle_X]
      simp only [pb, Ideal.Quotient.lift_mk, bundleToPolynomial_symVar, matrixSubstitution, eval₂Hom_X', Matrix.map_apply]
  intro x y hxy
  apply hinj
  rw [← this, RingHom.comp_apply, RingHom.comp_apply, hxy]

theorem exists_pow_mul_mem_range (J : Finset (Fin m')) (h : PresentationRing Λ r N₀)
    (hc : ∀ i, i ∉ J → ∃ c : Fin m' → PresentationRing Λ r N₀,
      symInclusion (m' := m') h * symVar i - ∑ j ∈ J, symInclusion (m' := m') (c j) * symVar j ∈ symmetricAlgebraIdeal II E)
    (x : PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal II E) :
    ∃ k : ℕ, (Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symInclusion (m' := m') h)) ^ k * x ∈ (restrictedPolynomialToBundle II E J).range := by
  set H := Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symInclusion (m' := m') h)
  have hsub : ∀ a : PresentationRing Λ r N₀, Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symInclusion (m' := m') a) ∈ (restrictedPolynomialToBundle II E J).range :=
    fun a => RingHom.mem_range.2 ⟨C (Ideal.Quotient.mk II a), restrictedPolynomialToBundle_C II E J a⟩
  have hH : H ∈ (restrictedPolynomialToBundle II E J).range := hsub h
  have hvar : ∀ n, ∃ k : ℕ, H ^ k * Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (X n) ∈ (restrictedPolynomialToBundle II E J).range := by
    rintro (a | y)
    · refine ⟨0, ?_⟩
      rw [pow_zero, one_mul, show (X (Sum.inl a) : PresentationRing Λ r (N₀ + m')) = symInclusion (m' := m') (X (Sum.inl a)) by
        simp [symInclusion]]
      exact hsub _
    · refine Fin.addCases (fun y => ?_) (fun i => ?_) y
      · refine ⟨0, ?_⟩
        rw [pow_zero, one_mul, show (X (Sum.inr (Fin.castAdd m' y)) : PresentationRing Λ r (N₀ + m')) =
          symInclusion (m' := m') (X (Sum.inr y)) by simp [symInclusion]]
        exact hsub _
      · by_cases hi : i ∈ J
        · refine ⟨0, ?_⟩
          rw [pow_zero, one_mul]
          exact RingHom.mem_range.2 ⟨X ⟨i, hi⟩, restrictedPolynomialToBundle_X II E J ⟨i, hi⟩⟩
        · obtain ⟨c, hc'⟩ := hc i hi
          refine ⟨1, ?_⟩
          rw [pow_one, show (X (Sum.inr (Fin.natAdd N₀ i)) : PresentationRing Λ r (N₀ + m')) = symVar i from rfl, ← map_mul,
            Ideal.Quotient.eq.2 hc', map_sum]
          refine Subring.sum_mem _ fun j hj => ?_
          rw [map_mul]
          exact Subring.mul_mem _ (hsub _) (RingHom.mem_range.2 ⟨X ⟨j, hj⟩, restrictedPolynomialToBundle_X II E J ⟨j, hj⟩⟩)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, show (C a : PresentationRing Λ r (N₀ + m')) = symInclusion (m' := m') (C a) by simp [symInclusion]]
    exact hsub _
  | add p q hp hq =>
    obtain ⟨k1, h1⟩ := hp
    obtain ⟨k2, h2⟩ := hq
    refine ⟨k1 + k2, ?_⟩
    rw [map_add, mul_add, pow_add]
    refine Subring.add_mem _ ?_ ?_
    · rw [mul_comm (H ^ k1), mul_assoc]; exact Subring.mul_mem _ (Subring.pow_mem _ hH _) h1
    · rw [mul_assoc]; exact Subring.mul_mem _ (Subring.pow_mem _ hH _) h2
  | mul_X p n hp =>
    obtain ⟨k1, h1⟩ := hp
    obtain ⟨k2, h2⟩ := hvar n
    refine ⟨k1 + k2, ?_⟩
    rw [map_mul, pow_add, show H ^ k1 * H ^ k2 * (Ideal.Quotient.mk (symmetricAlgebraIdeal II E) p *
        Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (X n)) = (H ^ k1 * Ideal.Quotient.mk (symmetricAlgebraIdeal II E) p) *
        (H ^ k2 * Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (X n)) by ring]
    exact Subring.mul_mem _ h1 h2

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraIsVectorBundle
