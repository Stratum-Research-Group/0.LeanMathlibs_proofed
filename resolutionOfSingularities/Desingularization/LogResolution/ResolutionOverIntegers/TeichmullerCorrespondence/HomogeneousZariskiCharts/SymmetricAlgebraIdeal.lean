import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SymmetricAlgebraCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ScaledSchurComplement
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraIsVectorBundle
open MvPolynomial
universe u
variable {Λ : Type u} [CommRing Λ] {r N₀ m' : ℕ}

noncomputable def bundleToPolynomial (II : Ideal (PresentationRing Λ r N₀)) (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) :
    PresentationRing Λ r (N₀ + m') →+* MvPolynomial (Fin m') (PresentationRing Λ r N₀ ⧸ II) :=
  eval₂Hom ((C).comp ((Ideal.Quotient.mk II).comp C))
    (Sum.elim (fun a => C (Ideal.Quotient.mk II (X (Sum.inl a))))
      (Fin.addCases (motive := fun _ => MvPolynomial (Fin m') (PresentationRing Λ r N₀ ⧸ II))
        (fun y => C (Ideal.Quotient.mk II (X (Sum.inr y))))
        (fun i => ∑ k, C (Ideal.Quotient.mk II (E k i)) * X k)))

variable (II : Ideal (PresentationRing Λ r N₀)) (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀))

theorem bundleToPolynomial_symInclusion (a : PresentationRing Λ r N₀) :
    bundleToPolynomial II E (symInclusion (m' := m') a) = C (Ideal.Quotient.mk II a) := by
  have : (bundleToPolynomial II E).comp (symInclusion (m' := m')).toRingHom = (C).comp (Ideal.Quotient.mk II) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [bundleToPolynomial, symInclusion]
    · rintro (_ | y) <;> simp [bundleToPolynomial, symInclusion]
  exact RingHom.congr_fun this a

theorem bundleToPolynomial_symVar (j : Fin m') :
    bundleToPolynomial II E (symVar j) = ∑ k, C (Ideal.Quotient.mk II (E k j)) * X k := by
  simp [bundleToPolynomial, symVar]

theorem symmetricAlgebraIdeal_le_ker (hidem : ∀ i j, (E * E - E) i j ∈ II) : symmetricAlgebraIdeal II E ≤ RingHom.ker (bundleToPolynomial II E) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    rw [bundleToPolynomial_symInclusion, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [map_sub, map_sum, map_mul, bundleToPolynomial_symInclusion, bundleToPolynomial_symVar, Finset.mul_sum]
    rw [sub_eq_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : Ideal.Quotient.mk II ((E * E) k i) = Ideal.Quotient.mk II (E k i) :=
      Ideal.Quotient.eq.2 (by simpa [Matrix.sub_apply] using hidem k i)
    rw [← hk, Matrix.mul_apply, RingHom.map_finsetSum, RingHom.map_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul]
    ring

noncomputable def polynomialToBundle : MvPolynomial (Fin m') (PresentationRing Λ r N₀ ⧸ II) →+* PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal II E :=
  eval₂Hom (Ideal.Quotient.lift II ((Ideal.Quotient.mk (symmetricAlgebraIdeal II E)).comp (symInclusion (m' := m')).toRingHom)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))))
    (fun j => Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symVar j))

theorem polynomialToBundle_comp_bundleToPolynomial : (polynomialToBundle II E).comp (bundleToPolynomial II E) = Ideal.Quotient.mk (symmetricAlgebraIdeal II E) := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [polynomialToBundle, bundleToPolynomial, symInclusion]
  · rintro (a | y)
    · simp [polynomialToBundle, bundleToPolynomial, symInclusion]
    · refine Fin.addCases (fun y => ?_) (fun i => ?_) y
      · simp [polynomialToBundle, bundleToPolynomial, symInclusion]
      · simp only [RingHom.comp_apply, bundleToPolynomial, eval₂Hom_X', Sum.elim_inr, Fin.addCases_right, RingHom.map_finsetSum, map_mul,
          polynomialToBundle, eval₂Hom_C, eval₂Hom_X', Ideal.Quotient.lift_mk, RingHom.comp_apply]
        have hz : Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symVar i) =
            Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (∑ k, symInclusion (m' := m') (E k i) * symVar k) :=
          Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
        rw [show (X (Sum.inr (Fin.natAdd N₀ i)) : PresentationRing Λ r (N₀ + m')) = symVar i from rfl, hz]
        simp only [map_sum, map_mul]
        rfl

theorem ker_bundleToPolynomial (hidem : ∀ i j, (E * E - E) i j ∈ II) : RingHom.ker (bundleToPolynomial II E) = symmetricAlgebraIdeal II E := by
  refine le_antisymm (fun x hx => ?_) (symmetricAlgebraIdeal_le_ker II E hidem)
  have h := RingHom.congr_fun (polynomialToBundle_comp_bundleToPolynomial II E) x
  rw [RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 h.symm

theorem comap_symmetricAlgebraIdeal (hidem : ∀ i j, (E * E - E) i j ∈ II) :
    (symmetricAlgebraIdeal II E).comap (symInclusion (m' := m')).toRingHom = II := by
  ext a
  rw [← ker_bundleToPolynomial II E hidem, Ideal.mem_comap, RingHom.mem_ker]
  change bundleToPolynomial II E (symInclusion (m' := m') a) = 0 ↔ _
  rw [bundleToPolynomial_symInclusion, C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

theorem isPrime_symmetricAlgebraIdeal [II.IsPrime] (hidem : ∀ i j, (E * E - E) i j ∈ II) : (symmetricAlgebraIdeal II E).IsPrime := by
  rw [← ker_bundleToPolynomial II E hidem]
  exact RingHom.ker_isPrime _

noncomputable def evalFiberZero : PresentationRing Λ r (N₀ + m') →ₐ[Λ] PresentationRing Λ r N₀ :=
  aeval (Sum.elim (fun a => X (Sum.inl a))
    (Fin.addCases (motive := fun _ => PresentationRing Λ r N₀) (fun y => X (Sum.inr y)) (fun _ => 0)))

theorem evalFiberZero_symInclusion (a : PresentationRing Λ r N₀) : evalFiberZero (m' := m') (symInclusion (m' := m') a) = a := by
  have : (evalFiberZero (Λ := Λ) (r := r) (N₀ := N₀) (m' := m')).comp (symInclusion (m' := m')) = AlgHom.id Λ _ := by
    apply MvPolynomial.algHom_ext
    rintro (_ | y) <;> simp [evalFiberZero, symInclusion]
  exact AlgHom.congr_fun this a

theorem exists_prime_comap_symInclusion_eq (Q : Ideal (PresentationRing Λ r N₀)) (hQ : Q.IsPrime) (hle : II ≤ Q) :
    ∃ Q' : Ideal (PresentationRing Λ r (N₀ + m')), Q'.IsPrime ∧ symmetricAlgebraIdeal II E ≤ Q' ∧
      Q'.comap (symInclusion (m' := m')).toRingHom = Q := by
  refine ⟨Q.comap (evalFiberZero (m' := m')).toRingHom, Ideal.comap_isPrime _ _, ?_, ?_⟩
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_comap]
      change evalFiberZero (m' := m') (symInclusion (m' := m') a) ∈ Q
      rw [evalFiberZero_symInclusion]; exact hle ha
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      simp [evalFiberZero, symVar]
  · ext a
    rw [Ideal.mem_comap, Ideal.mem_comap]
    change evalFiberZero (m' := m') (symInclusion (m' := m') a) ∈ Q ↔ _
    rw [evalFiberZero_symInclusion]

section
variable {D : Type*} [CommRing D] {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixSubstitution (A : Matrix ι ι D) (J : Finset ι) : MvPolynomial J D →+* MvPolynomial ι D :=
  eval₂Hom C (fun j => ∑ l, C (A l j.1) * X l)

theorem matrixSubstitution_injective [IsDomain D] (A : Matrix ι ι D) (J : Finset ι) (hJ : (topLeftBlock A J).det ≠ 0) :
    Function.Injective (matrixSubstitution A J) := by
  let K := FractionRing D
  let φ : D →+* K := algebraMap D K
  have hφ : Function.Injective φ := IsFractionRing.injective D K
  let Ak := A.map φ
  have hdetK : (topLeftBlock Ak J).det ≠ 0 := by
    rw [show topLeftBlock Ak J = (topLeftBlock A J).map φ from rfl, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ hφ).2 hJ
  have hunit : IsUnit (topLeftBlock Ak J).det := isUnit_iff_ne_zero.mpr hdetK
  let Pinv := (topLeftBlock Ak J)⁻¹
  let sK : MvPolynomial J K →+* MvPolynomial ι K := matrixSubstitution Ak J
  let tK : MvPolynomial ι K →+* MvPolynomial J K := eval₂Hom C (fun l => if hl : l ∈ J then X ⟨l, hl⟩ else 0)
  let nK : MvPolynomial J K →+* MvPolynomial J K := eval₂Hom C (fun l => ∑ l', C (Pinv l' l) * X l')
  have hts : ∀ j : J, tK (sK (X j)) = ∑ l' : J, C (topLeftBlock Ak J l' j) * X l' := by
    intro j
    simp only [sK, tK, matrixSubstitution, eval₂Hom_X', map_sum, map_mul, eval₂Hom_C]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ J)]
    have h2 : ∑ l : {l // l ∉ J}, C (Ak l j.1) * (if hl : (l : ι) ∈ J then (X ⟨l, hl⟩ : MvPolynomial J K) else 0)
        = 0 := Finset.sum_eq_zero fun l _ => by rw [dif_neg l.2, mul_zero]
    rw [h2, add_zero]
    simp only [Finset.coe_mem, dif_pos, Subtype.coe_eta]
    convert rfl using 3
    rfl
  have hleft : ∀ x, nK (tK (sK x)) = x := by
    have : (nK.comp tK).comp sK = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [nK, tK, sK, matrixSubstitution]
      · intro j
        rw [RingHom.comp_apply, RingHom.comp_apply, hts, RingHom.id_apply]
        simp only [nK, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', Finset.mul_sum]
        rw [Finset.sum_comm]
        have h3 : ∀ l'' : J, ∑ l' : J, C (topLeftBlock Ak J l' j) * (C (Pinv l'' l') * X l'') =
            C ((Pinv * topLeftBlock Ak J) l'' j) * (X l'' : MvPolynomial J K) := by
          intro l''
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l' _ => ?_
          rw [map_mul]; ring
        simp_rw [h3]
        rw [Matrix.nonsing_inv_mul _ hunit]
        simp [Matrix.one_apply, apply_ite C, ite_mul]
    exact fun x => RingHom.congr_fun this x
  have hcomm : ∀ x, sK (MvPolynomial.map φ x) = MvPolynomial.map φ (matrixSubstitution A J x) := by
    have : sK.comp (MvPolynomial.map φ) = (MvPolynomial.map φ).comp (matrixSubstitution A J) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [sK, matrixSubstitution]
      · intro j; simp [sK, matrixSubstitution, Ak]
    exact fun x => RingHom.congr_fun this x
  intro x y hxy
  apply MvPolynomial.map_injective φ hφ
  rw [← hleft (MvPolynomial.map φ x), ← hleft (MvPolynomial.map φ y), hcomm, hcomm, hxy]

end

theorem exists_localFrame_of_le [II.IsPrime] (hidem : ∀ i j, (E * E - E) i j ∈ II) (Q : Ideal (PresentationRing Λ r N₀)) [Q.IsPrime]
    (hQ : II ≤ Q) :
    ∃ J : Finset (Fin m'), (topLeftBlock E J).det ∉ Q ∧
      (∀ i, i ∉ J → ∃ c : Fin m' → PresentationRing Λ r N₀,
        symInclusion (m' := m') (topLeftBlock E J).det * symVar i - ∑ j ∈ J, symInclusion (m' := m') (c j) * symVar j ∈ symmetricAlgebraIdeal II E) ∧
      Function.Injective (matrixSubstitution (E.map (Ideal.Quotient.mk II)) J) := by
  set Eb := E.map (Ideal.Quotient.mk II) with hEbdef
  have hEb : Eb * Eb = Eb := by
    rw [hEbdef, ← Matrix.map_mul]
    ext i j
    simp only [Matrix.map_apply]
    exact Ideal.Quotient.eq.2 (by simpa [Matrix.sub_apply] using hidem i j)
  have : (Q.map (Ideal.Quotient.mk II)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hQ)
  obtain ⟨J, hJ, hcol⟩ := exists_det_not_mem_and_det_mul_col_eq_sum Eb hEb (Q.map (Ideal.Quotient.mk II))
  have hdetmap : (topLeftBlock Eb J).det = Ideal.Quotient.mk II (topLeftBlock E J).det := by
    rw [RingHom.map_det]; rfl
  refine ⟨J, fun hm => hJ (hdetmap ▸ Ideal.mem_map_of_mem _ hm), ?_, ?_⟩
  · intro i hi
    obtain ⟨c, hc⟩ := hcol i hi
    choose lift hlift using fun j : J => Ideal.Quotient.mk_surjective (c j)
    refine ⟨fun j => if hj : j ∈ J then lift ⟨j, hj⟩ else 0, ?_⟩
    rw [← ker_bundleToPolynomial II E hidem, RingHom.mem_ker]
    simp only [map_sub, map_mul, map_sum, bundleToPolynomial_symInclusion, bundleToPolynomial_symVar, Finset.mul_sum]
    rw [sub_eq_zero, ← Finset.sum_coe_sort J, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, ← map_mul]
    rw [show ∑ j : J, C (Ideal.Quotient.mk II (if hj : (j : Fin m') ∈ J then lift ⟨j, hj⟩ else 0)) *
        (C (Ideal.Quotient.mk II (E l j)) * (X l : MvPolynomial (Fin m') (PresentationRing Λ r N₀ ⧸ II))) =
        ∑ j : J, C (c j * Eb l j) * X l from Finset.sum_congr rfl fun j _ => by
          rw [dif_pos j.2, hlift, ← mul_assoc, ← map_mul]; rfl]
    rw [← Finset.sum_mul, ← (MvPolynomial.C).map_finsetSum, ← hc l, hdetmap]
    rfl
  · exact matrixSubstitution_injective Eb J (fun h0 => hJ (h0 ▸ Ideal.zero_mem _))

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraIsVectorBundle
