import Foliation.Curves.GlobalStep.OpenConditionsOnChart

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Matrix

universe u

theorem exists_det_ne_zero_of_rows_independent {D : Type*} [CommRing D] [IsDomain D] {ι N : Type*} [Fintype ι] [DecidableEq ι] [Fintype N]
    [DecidableEq N] (M : Matrix ι N D) (h : ∀ w : ι → D, w ᵥ* M = 0 → w = 0) :
    ∃ H : Matrix N ι D, (M * H).det ≠ 0 := by
  classical
  let F := FractionRing D
  let φ : D →+* F := algebraMap D F
  have hφ : Function.Injective φ := IsFractionRing.injective D F
  let M' : Matrix ι N F := M.map φ
  have hinj : ∀ w : ι → F, w ᵥ* M' = 0 → w = 0 := by
    intro w hw
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors D) Finset.univ w
    choose w0 hw0 using fun i => hd i (Finset.mem_univ i)
    have hw0' : ∀ i, φ (w0 i) = φ d * w i := fun i => by rw [hw0 i, Algebra.smul_def]
    have h0 : w0 ᵥ* M = 0 := by
      funext j
      apply hφ
      have e : φ ((w0 ᵥ* M) j) = φ d * (w ᵥ* M') j := by
        simp only [Matrix.vecMul, dotProduct, map_sum, _root_.map_mul, hw0', Finset.mul_sum, M', Matrix.map_apply]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [e, hw, Pi.zero_apply, MulZeroClass.mul_zero, Pi.zero_apply, _root_.map_zero]
    have h1 := h w0 h0
    funext i
    have hd0 : φ (d : D) ≠ 0 := IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors F le_rfl d.2
    have := hw0' i
    rw [h1, Pi.zero_apply, _root_.map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hd0
  let ℓ : (ι → F) →ₗ[F] (N → F) := Matrix.vecMulLinear M'
  have hker : LinearMap.ker ℓ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw; exact hinj w hw
  obtain ⟨g, hg⟩ := ℓ.exists_leftInverse_of_injective hker
  let G : Matrix ι N F := LinearMap.toMatrix' g
  have hG : G * M'ᵀ = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro w
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    have e2 := LinearMap.congr_fun hg w
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at e2
    exact (LinearMap.toMatrix'_mulVec g _).trans e2
  have hG' : M' * Gᵀ = 1 := by
    have := congrArg Matrix.transpose hG
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors D) (Finset.univ : Finset (N × ι))
    (fun p => Gᵀ p.1 p.2)
  choose H hH using fun p => hd p (Finset.mem_univ p)
  refine ⟨Matrix.of fun a b => H (a, b), ?_⟩
  have hmap : (Matrix.of fun a b => H (a, b)).map φ = φ d • Gᵀ := by
    ext a b
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hH (a, b), Algebra.smul_def]
  intro h0
  have h1 : φ (M * Matrix.of fun a b => H (a, b)).det = 0 := by rw [h0, _root_.map_zero]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hmap, Matrix.mul_smul, hG', Matrix.det_smul,
    Matrix.det_one, _root_.mul_one] at h1
  have hd0 : φ (d : D) ≠ 0 := IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors F le_rfl d.2
  exact pow_ne_zero _ hd0 h1

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

def NonunitsIndependentModSq {r : ℕ} (R : Subalgebra k L) (n : Fin r → L) : Prop :=
  ∀ c : Fin r → L, (∀ i, c i ∈ R) → (∀ i, ¬ IsNonunitIn (R : Set L) (n i) → c i = 0) →
    (∑ i, c i * n i) ∈ maximalIdealSqSet R → ∀ i, IsNonunitIn (R : Set L) (n i) → IsNonunitIn (R : Set L) (c i)

theorem isNonunitIn_iff_mem_maximalIdeal' (O : Subalgebra k L) [IsLocalRing O] (t : O) :
    IsNonunitIn (O : Set L) (t : L) ↔ t ∈ IsLocalRing.maximalIdeal O := isNonunitIn_iff_mem_maximalIdeal O t

theorem maximalIdealOf_eq_maximalIdeal' (O : Subalgebra k L) [IsLocalRing O] : maximalIdealOf k O = IsLocalRing.maximalIdeal O :=
  maximalIdealOf_eq_maximalIdeal O

theorem dj_sum_mul {C : Subalgebra k L} {N : ℕ} (bx : Module.Basis (Fin N) C Ω[C⁄k]) (j : Fin N) {r : ℕ}
    (c n : Fin r → C) :
    partialDerivation bx j (∑ i, c i * n i) = (∑ i, c i * partialDerivation bx j (n i)) + ∑ i, n i * partialDerivation bx j (c i) := by
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]

theorem sum_mul_dj_mem_of_vanish_off {C : Subalgebra k L} {N : ℕ} (bx : Module.Basis (Fin N) C Ω[C⁄k]) (j : Fin N) {r : ℕ}
    (c n : Fin r → C) (P : Ideal C) (hc0 : ∀ i, n i ∉ P → c i = 0) : ∑ i, n i * partialDerivation bx j (c i) ∈ P := by
  refine P.sum_mem fun i _ => ?_
  by_cases h : n i ∈ P
  · exact P.mul_mem_right _ h
  · rw [hc0 i h, _root_.map_zero, MulZeroClass.mul_zero]; exact P.zero_mem

variable [CharZero k]

theorem independent_of_nonunitsIndependentModSq {C : Subalgebra k L} (hC : C.FG) {P : Ideal C} (hP : P.IsPrime) {N : ℕ}
    (x : Fin N → C) (bx : Module.Basis (Fin N) C Ω[C⁄k]) (hbx : ∀ i, bx i = KaehlerDifferential.D k C (x i))
    {r : ℕ} (n : Fin r → C) (hv : NonunitsIndependentModSq (localizationAt C P) (fun i => (n i : L))) (c : Fin r → C)
    (hc0 : ∀ i, n i ∉ P → c i = 0) (hcd : ∀ j, ∑ i, c i * partialDerivation bx j (n i) ∈ P) :
    ∀ i, n i ∈ P → c i ∈ P := by
  set R := localizationAt C P
  have hCR : C ≤ R := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt C P
  letI : Algebra C R := (Subalgebra.inclusion hCR).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime R P := Localizations.isLocalizationAtPrime_localizationAt hP hCR
  haveI : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  haveI : IsScalarTower k C R := IsScalarTower.of_algebraMap_eq (fun c => Subtype.ext rfl)
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).mp hC
  haveI : Algebra.EssFiniteType C R := Algebra.EssFiniteType.of_isLocalization (S := R) P.primeCompl
  haveI : Algebra.EssFiniteType k R := Algebra.EssFiniteType.comp k C R
  haveI : (IsLocalRing.maximalIdeal R).IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  letI : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  haveI : Algebra.FormallySmooth k (R ⧸ IsLocalRing.maximalIdeal R) :=
    Algebra.FormallySmooth.of_perfectField (K := k) (L := R ⧸ IsLocalRing.maximalIdeal R)
  set f : C := ∑ i, c i * n i with hf
  have hfP : f ∈ P := P.sum_mem fun i _ => by
    by_cases h : n i ∈ P
    · exact P.mul_mem_left _ h
    · rw [hc0 i h, MulZeroClass.zero_mul]; exact P.zero_mem
  have hdf : ∀ j, partialDerivation bx j f ∈ P := fun j => by
    rw [hf, dj_sum_mul]; exact P.add_mem (hcd j) (sum_mul_dj_mem_of_vanish_off bx j c n P hc0)
  have hm2 := mem_maximalIdeal_sq_of_partialDerivation_mem x bx hbx f ((algebraMap_mem_maximalIdeal_atPrime_iff P R f).2 hfP)
    (fun j => (algebraMap_mem_maximalIdeal_atPrime_iff P R _).2 (by rw [← partialDerivation_apply]; exact hdf j))
  have hnP : ∀ i, IsNonunitIn (R : Set L) ((n i : C) : L) ↔ n i ∈ P := fun i => by
    rw [show ((n i : C) : L) = ((algebraMap C R (n i) : R) : L) from rfl, isNonunitIn_iff_mem_maximalIdeal', algebraMap_mem_maximalIdeal_atPrime_iff P R]
  intro i hi
  have key := hv (fun i => (c i : L)) (fun i => hCR (c i).2) (fun i hni => by
      by_cases h : n i ∈ P
      · exact absurd ((hnP i).2 h) hni
      · simp [hc0 i h]) ⟨algebraMap C R f, by rw [SetLike.mem_coe, maximalIdealOf_eq_maximalIdeal']; exact hm2, by
        show ((f : C) : L) = _
        simp [hf]⟩ i ((hnP i).2 hi)
  rw [show ((c i : C) : L) = ((algebraMap C R (c i) : R) : L) from rfl, isNonunitIn_iff_mem_maximalIdeal', algebraMap_mem_maximalIdeal_atPrime_iff P R] at key
  exact key

theorem nonunitsIndependentModSq_of_independent {C : Subalgebra k L} (hC : C.FG) {P : Ideal C} (hP : P.IsPrime) {N : ℕ}
    (x : Fin N → C) (bx : Module.Basis (Fin N) C Ω[C⁄k]) (hbx : ∀ i, bx i = KaehlerDifferential.D k C (x i))
    {r : ℕ} (n : Fin r → C) (I0 : Finset (Fin r)) (hI0 : ∀ i ∉ I0, n i ∉ P)
    (hind : ∀ c : Fin r → C, (∀ i ∉ I0, c i = 0) → (∀ j, ∑ i, c i * partialDerivation bx j (n i) ∈ P) →
      ∀ i ∈ I0, c i ∈ P) :
    NonunitsIndependentModSq (localizationAt C P) (fun i => (n i : L)) := by
  set R := localizationAt C P
  have hCR : C ≤ R := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt C P
  letI : Algebra C R := (Subalgebra.inclusion hCR).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime R P := Localizations.isLocalizationAtPrime_localizationAt hP hCR
  haveI : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  have hnP : ∀ i, IsNonunitIn (R : Set L) ((n i : C) : L) ↔ n i ∈ P := fun i => by
    rw [show ((n i : C) : L) = ((algebraMap C R (n i) : R) : L) from rfl, isNonunitIn_iff_mem_maximalIdeal', algebraMap_mem_maximalIdeal_atPrime_iff P R]
  intro c hc hc0 hsq i hi
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples P.primeCompl (Finset.univ : Finset (Fin r))
    (fun i => (⟨c i, hc i⟩ : R))
  choose a ha using fun i => hb i (Finset.mem_univ i)
  have haR : ∀ i, algebraMap C R (a i) = algebraMap C R b * ⟨c i, hc i⟩ := fun i => by
    rw [ha i, Algebra.smul_def]
  have haL : ∀ i, ((a i : C) : L) = ((b : C) : L) * c i := fun i => congrArg Subtype.val (haR i)
  have hb0 : ((b : C) : L) ≠ 0 := coe_ne_zero_of_not_mem b.2
  have ha0 : ∀ i, n i ∉ P → a i = 0 := fun i h => by
    have hci : c i = 0 := hc0 i (fun h' => h ((hnP i).1 h'))
    apply Subtype.ext
    rw [haL, hci, MulZeroClass.mul_zero]; rfl
  obtain ⟨z, hz, hzL⟩ := hsq
  set f : C := ∑ i, a i * n i with hf
  have hfz : algebraMap C R f = algebraMap C R b * z := by
    apply Subtype.ext
    show ((f : C) : L) = ((b : C) : L) * (z : L)
    rw [hzL, hf, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [haL]; ring
  have hm2 : algebraMap C R f ∈ IsLocalRing.maximalIdeal R ^ 2 := by
    rw [hfz]; rw [SetLike.mem_coe, maximalIdealOf_eq_maximalIdeal'] at hz; exact Ideal.mul_mem_left _ _ hz
  have hsum : ∀ j, ∑ i, a i * partialDerivation bx j (n i) ∈ P := fun j => by
    have h1 := partialDerivation_mem_of_mem_maximalIdeal_sq P bx R f hm2 j
    rw [hf, dj_sum_mul] at h1
    exact (Ideal.add_mem_iff_left _ (sum_mul_dj_mem_of_vanish_off bx j a n P ha0)).1 h1
  have hnPi : n i ∈ P := (hnP i).1 hi
  have hiI : i ∈ I0 := by by_contra h; exact hI0 i h hnPi
  have haP : a i ∈ P := hind a (fun i hi => ha0 i (hI0 i hi)) hsum i hiI
  rw [show c i = ((⟨c i, hc i⟩ : R) : L) from rfl, isNonunitIn_iff_mem_maximalIdeal']
  have h1 : algebraMap C R b * ⟨c i, hc i⟩ ∈ IsLocalRing.maximalIdeal R := by
    rw [← haR]; exact (algebraMap_mem_maximalIdeal_atPrime_iff P R _).2 haP
  exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units R b)).1 h1

theorem sum_eq_sum_subtype_of_vanish_off {M : Type*} [AddCommMonoid M] {r : ℕ} (I0 : Finset (Fin r)) (g : Fin r → M)
    (hg : ∀ i ∉ I0, g i = 0) : ∑ i, g i = ∑ i : I0, g i := by
  rw [Finset.sum_coe_sort I0 g]
  exact (Finset.sum_subset (Finset.subset_univ I0) (fun i _ hi => hg i hi)).symm

theorem holdsNear_nonunitsIndependentModSq [Desingularization.PerfectBaseField k] {C R0 : Subalgebra k L} (hC : IsAffineChart C) (hR0 : R0 ∈ spec C) {N : ℕ}
    (x : Fin N → C) (bx : Module.Basis (Fin N) C Ω[C⁄k]) (hbx : ∀ i, bx i = KaehlerDifferential.D k C (x i))
    {r : ℕ} (n : Fin r → C) (hv : NonunitsIndependentModSq R0 (fun i => (n i : L))) :
    HoldsNear C R0 (fun R => NonunitsIndependentModSq R (fun i => (n i : L))) := by
  classical
  obtain ⟨P0, hP0, rfl⟩ := hR0
  set I0 : Finset (Fin r) := Finset.univ.filter (fun i => n i ∈ P0) with hI0
  have memI0 : ∀ i, i ∈ I0 ↔ n i ∈ P0 := fun i => by simp [hI0]
  let M : Matrix I0 (Fin N) C := fun i j => partialDerivation bx j (n i)
  haveI := hP0
  have hindD : ∀ w : I0 → C ⧸ P0, w ᵥ* (M.map (Ideal.Quotient.mk P0)) = 0 → w = 0 := by
    intro w hw
    choose c hc using fun i => Ideal.Quotient.mk_surjective (w i)
    let c' : Fin r → C := fun i => if h : i ∈ I0 then c ⟨i, h⟩ else 0
    have hc'0 : ∀ i, i ∉ I0 → c' i = 0 := fun i h => by simp [c', h]
    have hcd : ∀ j, ∑ i, c' i * partialDerivation bx j (n i) ∈ P0 := by
      intro j
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum,
        sum_eq_sum_subtype_of_vanish_off I0 _ (fun i hi => by rw [hc'0 i hi, MulZeroClass.zero_mul, _root_.map_zero])]
      have := congrFun hw j
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c', dif_pos i.2, _root_.map_mul, hc i, M]
    have hind := independent_of_nonunitsIndependentModSq hC.1 hP0 x bx hbx n hv c'
      (fun i h => hc'0 i (fun h' => h ((memI0 i).1 h'))) hcd
    funext i
    rw [← hc i, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    have := hind i.1 ((memI0 i.1).1 i.2)
    simpa [c', i.2] using this
  obtain ⟨H0, hH0⟩ := exists_det_ne_zero_of_rows_independent (M.map (Ideal.Quotient.mk P0)) hindD
  choose H hH using fun (p : Fin N) (q : I0) => Ideal.Quotient.mk_surjective (H0 p q)
  set S : Matrix I0 I0 C := M * Matrix.of H with hS
  have hSmap : S.map (Ideal.Quotient.mk P0) = M.map (Ideal.Quotient.mk P0) * H0 := by
    rw [hS, Matrix.map_mul]; congr 1; ext p q; simp [hH]
  have hdet : S.det ∉ P0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det, RingHom.mapMatrix_apply, hSmap]; exact hH0
  set T := Finset.univ.filter (fun i => n i ∉ P0) with hT
  set e : C := S.det * ∏ i ∈ T, n i with he
  have heP : e ∈ P0.primeCompl := P0.primeCompl.mul_mem hdet
    (P0.primeCompl.prod_mem fun i hi => by simp [hT] at hi; exact hi)
  refine ⟨e, e.2, isUnitIn_localizationAt heP, fun R' hR' => ?_⟩
  rw [((ChartProperties.subalgebraSpectrumProperties k).away_chart hC e.2 (coe_ne_zero_of_not_mem heP)).2] at hR'
  obtain ⟨⟨P', hP', rfl⟩, hu⟩ := hR'
  haveI := hP'
  have heP' : e ∉ P' := fun h => (Localizations.mem_iff_not_isUnitIn_localizationAt hP' e).1 h hu
  have hdet' : S.det ∉ P' := fun h => heP' (by rw [he]; exact P'.mul_mem_right _ h)
  have hnP' : ∀ i ∉ I0, n i ∉ P' := fun i hi h => heP' (by
    have hiT : i ∈ T := by simp [hT]; exact fun h' => hi ((memI0 i).2 h')
    rw [he, ← Finset.mul_prod_erase T _ hiT]
    exact P'.mul_mem_left _ (P'.mul_mem_right _ h))
  refine nonunitsIndependentModSq_of_independent hC.1 hP' x bx hbx n I0 hnP' (fun c hc0 hcd i hi => ?_)
  let w : I0 → C ⧸ P' := fun i => Ideal.Quotient.mk P' (c i)
  have hw : w ᵥ* (M.map (Ideal.Quotient.mk P')) = 0 := by
    funext j
    have h1 := (Ideal.Quotient.eq_zero_iff_mem.2 (hcd j) : Ideal.Quotient.mk P' _ = 0)
    rw [map_sum, sum_eq_sum_subtype_of_vanish_off I0 _ (fun i hi => by rw [hc0 i hi, MulZeroClass.zero_mul, _root_.map_zero])] at h1
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, M, _root_.map_mul]
  have hw2 : w ᵥ* (S.map (Ideal.Quotient.mk P')) = 0 := by
    rw [hS, Matrix.map_mul, ← Matrix.vecMul_vecMul, hw, Matrix.zero_vecMul]
  have hdetP : (S.map (Ideal.Quotient.mk P')).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    intro h; exact hdet' (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have h0 := congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdetP hw2) ⟨i, hi⟩
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end

end Foliation.Curves.GlobalStep
