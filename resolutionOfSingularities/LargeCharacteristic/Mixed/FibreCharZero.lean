import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.PowerSeriesRing
import LargeCharacteristic.Foundations.DerivationCompletion
import LargeCharacteristic.Foundations.RegularQuotient
import LargeCharacteristic.Excellent.DimensionInequality
import LargeCharacteristic.Excellent.JacobianSeries
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.Excellent.RegularityField
import LargeCharacteristic.CharZero.CompletionFacts
import LargeCharacteristic.Mixed.SeriesNormalisation

noncomputable section

universe u

open IsLocalRing

open scoped TensorProduct

namespace LargeCharacteristic.Mixed

section JacobianParts

open MvPolynomial

section Deriv

variable {κ : Type u} [Field κ] {n m : ℕ}

def fibreCharZero_seriesDeriv (i : Fin n) :
    MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) →+
      MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) :=
  (AddMonoidAlgebra.coeffAddEquiv (R := MvPowerSeries (Fin n) κ) (M := Fin m →₀ ℕ)).symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom (MvPowerSeries.pderiv (R := κ) i).toLinearMap.toAddMonoidHom).comp
      (AddMonoidAlgebra.coeffAddEquiv (R := MvPowerSeries (Fin n) κ) (M := Fin m →₀ ℕ)).toAddMonoidHom)

theorem fibreCharZero_coeff_seriesDeriv (i : Fin n)
    (f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) (μ : Fin m →₀ ℕ) :
    coeff μ (fibreCharZero_seriesDeriv i f) = MvPowerSeries.pderiv (R := κ) i (coeff μ f) := rfl

theorem fibreCharZero_seriesDeriv_mul (i : Fin n)
    (a b : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) :
    fibreCharZero_seriesDeriv i (a * b) =
      a * fibreCharZero_seriesDeriv i b + b * fibreCharZero_seriesDeriv i a := by
  ext μ
  rw [mul_comm b]
  simp only [MvPolynomial.coeff_add_apply, fibreCharZero_coeff_seriesDeriv, coeff_mul, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring_nf

theorem fibreCharZero_seriesDeriv_C (i : Fin n) (c : MvPowerSeries (Fin n) κ) :
    fibreCharZero_seriesDeriv (m := m) i (C c) = C (MvPowerSeries.pderiv (R := κ) i c) := by
  ext μ
  rw [fibreCharZero_coeff_seriesDeriv, coeff_C, coeff_C]
  split_ifs <;> simp

theorem fibreCharZero_seriesDeriv_X (i : Fin n) (j : Fin m) :
    fibreCharZero_seriesDeriv (κ := κ) i (X j) = 0 := by
  ext μ
  rw [fibreCharZero_coeff_seriesDeriv, coeff_X, MvPolynomial.coeff_zero_apply]
  split_ifs <;> simp

theorem fibreCharZero_pderiv_rename {n' : ℕ} (hn : n' ≤ n) (i : Fin n) (hi : n' ≤ (i : ℕ))
    (f : MvPowerSeries (Fin n') κ) :
    MvPowerSeries.pderiv (R := κ) i (MvPowerSeries.rename (Fin.castLEEmb hn) f) = 0 := by
  ext μ
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_rename_eq_zero, zero_mul, map_zero]
  rintro ⟨y, hy⟩
  have h := congrArg (fun z : Fin n →₀ ℕ => z i) hy
  have hr : i ∉ Set.range (Fin.castLEEmb hn) := by
    rintro ⟨j, rfl⟩
    exact absurd hi (not_le.mpr (by simp))
  simp only [Finsupp.mapDomain_of_notMem_range _ _ hr, Finsupp.add_apply,
    Finsupp.single_eq_same] at h
  omega

end Deriv

section Chain

variable {S B : Type*} [CommRing S] [CommRing B]

theorem fibreCharZero_deriv_one (d : S →+ S) (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
    d 1 = 0 := by
  have h := hd 1 1
  rw [one_mul, one_mul] at h
  linear_combination -h

theorem fibreCharZero_deriv_pow (d : S →+ S) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (y : S) (k : ℕ) : d (y ^ (k + 1)) = ((k : S) + 1) * y ^ k * d y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, hd, ih]
    push_cast
    ring

theorem fibreCharZero_deriv_eval₂ (d : S →+ S) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (φ : B →+* S) (hφ : ∀ b, d (φ b) = 0) (y : S) (P : Polynomial B) :
    d (P.eval₂ φ y) = (Polynomial.derivative P).eval₂ φ y * d y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add,
      add_mul]
  | monomial k b =>
    rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial, hd,
      hφ, mul_zero, add_zero]
    rcases k with _ | k
    · rw [pow_zero, fibreCharZero_deriv_one d hd]
      simp
    · rw [fibreCharZero_deriv_pow d hd, map_mul, map_natCast]
      push_cast
      ring

theorem fibreCharZero_exists_poly_derivative {R D : Type*} [CommRing R] [CommRing D] [IsDomain D]
    [Algebra R D] [CharZero D] (hinj : Function.Injective (algebraMap R D)) {x : D}
    (hx : IsAlgebraic R x) :
    ∃ p : Polynomial R, Polynomial.aeval x p = 0 ∧
      Polynomial.aeval x (Polynomial.derivative p) ≠ 0 := by
  classical
  have : CharZero R := RingHom.charZero (algebraMap R D)
  have : IsDomain R := hinj.isDomain (algebraMap R D)
  have hex : ∃ k, ∃ p : Polynomial R, p ≠ 0 ∧ Polynomial.aeval x p = 0 ∧ p.natDegree = k := by
    obtain ⟨p, hp0, hpx⟩ := hx
    exact ⟨_, p, hp0, hpx, rfl⟩
  obtain ⟨p, hp0, hpx, hk⟩ := Nat.find_spec hex
  refine ⟨p, hpx, fun hdx => ?_⟩
  have hdeg : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at hpx
    apply hp0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hinj (hpx.trans (map_zero _).symm),
      Polynomial.C_0]
  have hder0 : Polynomial.derivative p ≠ 0 := by
    intro h
    exact hdeg (Polynomial.derivative_eq_zero.mp h)
  have hlt := Polynomial.natDegree_derivative_lt hdeg
  rw [hk] at hlt
  exact Nat.find_min hex hlt ⟨_, hder0, hdx, rfl⟩

end Chain

variable {κ : Type u} [Field κ]

theorem fibreCharZero_jacobian_normalised [CharZero κ] {n m n' : ℕ} (hn : n' ≤ n)
    (r : Ideal (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) [r.IsPrime]
    (r0 : Ideal (MvPowerSeries (Fin n) κ))
    (hr0 : r.comap (algebraMap (MvPowerSeries (Fin n) κ)
      (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) = r0)
    (hinj : Function.Injective ((Ideal.Quotient.mk r0).comp
        (MvPowerSeries.rename (R := κ) (Fin.castLEEmb hn)).toRingHom))
    (hint : ((Ideal.Quotient.mk r0).comp
        (MvPowerSeries.rename (R := κ) (Fin.castLEEmb hn)).toRingHom).IsIntegral) :
    ∃ (N : ℕ) (g : Fin N → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
      (d : Fin N → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) →+
        MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)),
      (∀ i a b, d i (a * b) = a * d i b + b * d i a) ∧ (∀ j, g j ∈ r) ∧
      (Matrix.of fun i j => d i (g j)).det ∉ r ∧ r.height ≤ N := by
  classical
  subst hr0
  set A := MvPowerSeries (Fin n) κ with hAdef
  set A' := MvPowerSeries (Fin n') κ with hA'def
  set S := MvPolynomial (Fin m) A with hSdef
  set r0 := r.comap (algebraMap A S) with hr0def
  set ι : A' →+* A := (MvPowerSeries.rename (R := κ) (Fin.castLEEmb hn)).toRingHom with hιdef
  set φ0 : A' →+* A ⧸ r0 := (Ideal.Quotient.mk r0).comp ι with hφ0def
  let _ : Algebra A' (A ⧸ r0) := φ0.toAlgebra
  have : r.LiesOver r0 := ⟨rfl⟩
  let _ : Algebra A' (S ⧸ r) := ((algebraMap (A ⧸ r0) (S ⧸ r)).comp φ0).toAlgebra
  have : IsScalarTower A' (A ⧸ r0) (S ⧸ r) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hRD : Function.Injective (algebraMap (A ⧸ r0) (S ⧸ r)) := Ideal.algebraMap_quotient_injective
  have hAD : Function.Injective (algebraMap A' (S ⧸ r)) := hRD.comp hinj
  have : Algebra.IsIntegral A' (A ⧸ r0) := ⟨hint⟩
  have : CharZero (S ⧸ r) := charZero_of_injective_algebraMap (algebraMap κ (S ⧸ r)).injective

  set xb : Fin m → S ⧸ r := fun j => Ideal.Quotient.mk r (X j) with hxbdef
  set F := (Finset.univ : Finset (Finset (Fin m))).filter (fun s : Finset (Fin m) => AlgebraicIndepOn A' xb (s : Set (Fin m)))
    with hFdef
  have hF0 : (∅ : Finset (Fin m)) ∈ F := by
    rw [hFdef, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.coe_empty]
    exact algebraicIndependent_empty_type_iff.mpr hAD
  obtain ⟨s, hsF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, hF0⟩
  have hsind : AlgebraicIndepOn A' xb ↑s := (Finset.mem_filter.mp hsF).2
  have : FaithfulSMul A' (S ⧸ r) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hAD
  set E' := Algebra.adjoin A' (xb '' ↑s) with hE'def
  have halgX : ∀ j, j ∉ s → IsAlgebraic E' (xb j) := by
    intro j hj
    by_contra htr
    have hins : AlgebraicIndepOn A' xb (insert j ↑s) := by
      exact (AlgebraicIndepOn.insert_iff (by simpa using hj)).mpr ⟨hsind, htr⟩
    have hmem : insert j s ∈ F := by
      rw [hFdef, Finset.mem_filter, Finset.coe_insert]
      exact ⟨Finset.mem_univ _, hins⟩
    have := hmax _ hmem
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  have hAE : Function.Injective (algebraMap A' E') := by
    intro a b hab
    apply hAD
    have := congrArg (fun x : E' => (x : S ⧸ r)) hab
    simpa using this
  have halgT : ∀ i : Fin n, IsAlgebraic E' (Ideal.Quotient.mk r (C (MvPowerSeries.X i) : S)) := by
    intro i
    have h1 : IsIntegral A' (Ideal.Quotient.mk r0 (MvPowerSeries.X i : A)) :=
      Algebra.IsIntegral.isIntegral _
    have h2 : IsIntegral A' (Ideal.Quotient.mk r (C (MvPowerSeries.X i) : S)) :=
      h1.map (IsScalarTower.toAlgHom A' (A ⧸ r0) (S ⧸ r))
    exact h2.isAlgebraic.extendScalars hAE

  let tIdx : Fin (n - n') → Fin n := fun i => ⟨n' + i, by omega⟩
  have htIdx : Function.Injective tIdx := by
    intro a b h
    have := congrArg Fin.val h
    simp only [tIdx] at this
    exact Fin.ext (by omega)
  let Z := Fin (n - n') ⊕ {j : Fin m // j ∉ s}
  let zS : Z → S := Sum.elim (fun i => C (MvPowerSeries.X (tIdx i))) (fun j => X j.1)
  have hzalg : ∀ z, IsAlgebraic E' (Ideal.Quotient.mk r (zS z)) := by
    rintro (i | ⟨j, hj⟩)
    · exact halgT _
    · exact halgX j hj
  have hpoly := fun z => fibreCharZero_exists_poly_derivative (R := E') (D := S ⧸ r)
    Subtype.val_injective (hzalg z)
  choose p hp0 hp1 using hpoly

  let e := hsind.aevalEquiv
  let φ : MvPolynomial (↑s : Set (Fin m)) A' →+* S :=
    MvPolynomial.eval₂Hom ((algebraMap A S).comp ι) (fun j => X j.1)
  have hφ : (Ideal.Quotient.mk r).comp φ =
      (algebraMap E' (S ⧸ r)).comp (e : MvPolynomial (↑s : Set (Fin m)) A' →+* E') := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      show Ideal.Quotient.mk r (algebraMap A S (ι a)) = ((e (C a) : E') : S ⧸ r)
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      rfl
    · simp only [RingHom.comp_apply, φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      show Ideal.Quotient.mk r (X j.1) = ((e (X j) : E') : S ⧸ r)
      have := hsind.algebraMap_aevalEquiv (X j)
      simp only [aeval_X] at this
      exact this.symm
  let P : Z → Polynomial (MvPolynomial (↑s : Set (Fin m)) A') :=
    fun z => (p z).map (e.symm : E' →+* MvPolynomial (↑s : Set (Fin m)) A')
  let g : Z → S := fun z => (P z).eval₂ φ (zS z)
  have hmk : ∀ z (Q : Polynomial E'), Ideal.Quotient.mk r
      ((Q.map (e.symm : E' →+* MvPolynomial (↑s : Set (Fin m)) A')).eval₂ φ (zS z)) =
        Polynomial.aeval (Ideal.Quotient.mk r (zS z)) Q := by
    intro z Q
    rw [Polynomial.hom_eval₂, hφ, Polynomial.eval₂_map, Polynomial.aeval_def]
    congr 1
    ext x
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, AlgEquiv.apply_symm_apply]
    rfl
  have hg : ∀ z, g z ∈ r := fun z => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (hmk z (p z)).trans (hp0 z)

  let dZ : Z → S →+ S := Sum.elim (fun i => fibreCharZero_seriesDeriv (tIdx i))
    (fun j => (MvPolynomial.pderiv j.1 : Derivation A S S).toLinearMap.toAddMonoidHom)
  have hdl : ∀ z a b, dZ z (a * b) = a * dZ z b + b * dZ z a := by
    rintro (i | j) a b
    · exact fibreCharZero_seriesDeriv_mul _ a b
    · simp [dZ, Derivation.leibniz, smul_eq_mul]
  have hdX : ∀ z (j : (↑s : Set (Fin m))), dZ z (X j.1) = 0 := by
    rintro (i | ⟨j', hj'⟩) j
    · exact fibreCharZero_seriesDeriv_X _ _
    · have hne : j.1 ≠ j' := fun h => hj' (h ▸ j.2)
      exact MvPolynomial.pderiv_X_of_ne hne
  have hkill : ∀ z b, dZ z (φ b) = 0 := by
    intro z b
    induction b using MvPolynomial.induction_on with
    | C a =>
      rcases z with i | j
      · simp only [φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]
        show fibreCharZero_seriesDeriv (tIdx i) (C (ι a)) = 0
        rw [fibreCharZero_seriesDeriv_C]
        simp only [hιdef, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          fibreCharZero_pderiv_rename hn (tIdx i) (Nat.le_add_right _ _), map_zero]
      · simp only [φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]
        show (MvPolynomial.pderiv j.1 : Derivation A S S) (C (ι a)) = 0
        exact MvPolynomial.pderiv_C
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p j hp =>
      rw [map_mul, hdl, hp, mul_zero, add_zero]
      simp only [φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      rw [hdX, mul_zero]
  have hdval : ∀ z' z, dZ z' (zS z) = if z = z' then 1 else 0 := by
    rintro (i' | ⟨j', hj'⟩) (i | ⟨j, hj⟩)
    · show fibreCharZero_seriesDeriv (tIdx i') (C (MvPowerSeries.X (tIdx i))) = _
      rw [fibreCharZero_seriesDeriv_C]
      by_cases h : i = i'
      · subst h
        simp [MvPowerSeries.pderiv_X_self]
      · rw [MvPowerSeries.pderiv_X_of_ne (fun h' => h (htIdx h')), map_zero,
          if_neg (fun h' => h (Sum.inl_injective h'))]
    · show fibreCharZero_seriesDeriv (tIdx i') (X j) = _
      rw [fibreCharZero_seriesDeriv_X, if_neg Sum.inr_ne_inl]
    · show (MvPolynomial.pderiv j' : Derivation A S S) (C _) = _
      rw [MvPolynomial.pderiv_C, if_neg Sum.inl_ne_inr]
    · show (MvPolynomial.pderiv j' : Derivation A S S) (X j) = _
      rw [MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases h : j = j'
      · subst h
        simp
      · rw [if_neg h, if_neg (fun h' => h (Subtype.ext_iff.mp (Sum.inr_injective h')))]
  have hJ : ∀ z' z, dZ z' (g z) = (Polynomial.derivative (P z)).eval₂ φ (zS z) * dZ z' (zS z) :=
    fun z' z => fibreCharZero_deriv_eval₂ (dZ z') (hdl z') φ (hkill z') (zS z) (P z)
  have hM : (Matrix.of fun z' z => dZ z' (g z)) =
      Matrix.diagonal fun z => (Polynomial.derivative (P z)).eval₂ φ (zS z) := by
    ext z' z
    rw [Matrix.of_apply, hJ, hdval, Matrix.diagonal_apply]
    by_cases h : z = z'
    · subst h
      simp
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  have hdet : (Matrix.of fun z' z => dZ z' (g z)).det ∉ r := by
    rw [hM, Matrix.det_diagonal, ← Ideal.Quotient.eq_zero_iff_mem, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun z _ => ?_
    have h1 : Polynomial.derivative (P z) = (Polynomial.derivative (p z)).map
        (e.symm : E' →+* MvPolynomial (↑s : Set (Fin m)) A') := Polynomial.derivative_map _ _
    rw [h1, hmk]
    exact hp1 z
  have hcount : r.height ≤ Fintype.card Z := by
    have hcardZ : Fintype.card Z = (n - n') + (m - s.card) := by
      simp only [Z, Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_coe]
    have : IsRegularRing A := mvPowerSeries_isRegularRing (k := κ) (Fin n)
    have : IsNoetherianRing A := inferInstance
    have : IsDomain A := NoZeroDivisors.to_isDomain _
    have : FaithfulSMul A S :=
      (faithfulSMul_iff_algebraMap_injective A S).mpr (MvPolynomial.C_injective _ _)
    have hdi := Excellent.dimensionInequality (A := A) (B := S) r0 r

    have htrS : (Algebra.trdeg A S).toENat = m := by
      show (Algebra.trdeg A (MvPolynomial (Fin m) A)).toENat = m
      rw [MvPolynomial.trdeg_of_isDomain]
      simp

    have : FaithfulSMul A' (A ⧸ r0) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    have : FaithfulSMul (A ⧸ r0) (S ⧸ r) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hRD
    have hadd := trdeg_add_eq (A := S ⧸ r) A' (A ⧸ r0)
    rw [trdeg_eq_zero, zero_add] at hadd
    have hcardle : (s.card : Cardinal) ≤ Algebra.trdeg A' (S ⧸ r) := by
      have := hsind.lift_cardinalMk_le_trdeg
      simpa using this
    have htrD : (s.card : ℕ∞) ≤ (Algebra.trdeg (A ⧸ r0) (S ⧸ r)).toENat := by
      rw [hadd]
      have := OrderHomClass.mono Cardinal.toENat hcardle
      simpa using this

    have h1 := mvPowerSeries_height_add_ringKrullDim_quotient (k := κ) (Fin n) r0
    have h2 : ringKrullDim (A ⧸ r0) = n' := by
      rw [← ringKrullDim_eq_of_isIntegral (A := A') (B := A ⧸ r0) hinj,
        ringKrullDim_mvPowerSeries, Fintype.card_fin]
    rw [h2, Fintype.card_fin] at h1
    have h0 : r0.height + n' = n := by
      exact_mod_cast h1
    rw [htrS] at hdi
    have hle : r.height + s.card ≤ r0.height + m := le_trans (add_le_add le_rfl htrD) hdi
    have hsm : s.card ≤ m := by
      simpa using Finset.card_le_univ s
    rw [hcardZ]
    induction hh : r0.height using ENat.recTopCoe with
    | top => rw [hh] at h0; simp at h0
    | coe k =>
      rw [hh] at h0 hle
      have hk : k + n' = n := by exact_mod_cast h0
      induction hr : r.height using ENat.recTopCoe with
      | top => rw [hr] at hle; simp at hle
      | coe j =>
        rw [hr] at hle
        have hj : j + s.card ≤ k + m := by exact_mod_cast hle
        exact_mod_cast (show j ≤ (n - n') + (m - s.card) by omega)
  refine ⟨Fintype.card Z, g ∘ (Fintype.equivFin Z).symm, dZ ∘ (Fintype.equivFin Z).symm,
    fun i a b => hdl _ a b, fun j => hg _, ?_, hcount⟩
  have hre : (Matrix.of fun i j => (dZ ∘ (Fintype.equivFin Z).symm) i
      ((g ∘ (Fintype.equivFin Z).symm) j)) =
      Matrix.reindex (Fintype.equivFin Z) (Fintype.equivFin Z) (Matrix.of fun z' z => dZ z' (g z)) := by
    ext i j
    simp
  rw [hre, Matrix.det_reindex_self]
  exact hdet

end JacobianParts

theorem fibreCharZero_jacobian {κ : Type u} [Field κ] [CharZero κ] (n m : ℕ)
    (r : Ideal (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) [r.IsPrime] :
    ∃ (N : ℕ) (g : Fin N → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
      (d : Fin N → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) →+
        MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)),
      (∀ i a b, d i (a * b) = a * d i b + b * d i a) ∧ (∀ j, g j ∈ r) ∧
      (Matrix.of fun i j => d i (g j)).det ∉ r ∧ r.height ≤ N := by
  classical
  obtain ⟨n', hn, τ, hinj, hint⟩ := seriesNormalisation_exists n
    (r.comap (algebraMap (MvPowerSeries (Fin n) κ) (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))))
  set τS : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ≃+*
      MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) := MvPolynomial.mapEquiv (Fin m) τ with hτS
  have hr' : (r.comap (τS : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) →+*
      MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))).comap (algebraMap (MvPowerSeries (Fin n) κ)
        (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) =
      (r.comap (algebraMap (MvPowerSeries (Fin n) κ)
        (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)))).comap τ := by
    ext a
    simp [Ideal.mem_comap, hτS, MvPolynomial.algebraMap_eq]
  obtain ⟨N, g', d', hl, hg, hdet, hht⟩ := fibreCharZero_jacobian_normalised hn
    (r.comap (τS : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) →+*
      MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) _ hr' hinj hint
  refine ⟨N, fun j => τS (g' j), fun i => ((τS : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) →+*
      MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)).toAddMonoidHom.comp (d' i)).comp
        (τS.symm : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) →+*
          MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)).toAddMonoidHom, ?_, ?_, ?_, ?_⟩
  · intro i a b
    show τS (d' i (τS.symm (a * b))) = a * τS (d' i (τS.symm b)) + b * τS (d' i (τS.symm a))
    rw [map_mul, hl, map_add, map_mul, map_mul, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply]
  · intro j
    exact Ideal.mem_comap.mp (hg j)
  · have hM : (Matrix.of fun i j => τS (d' i (τS.symm (τS (g' j))))) =
        (τS : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) →+*
          MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)).mapMatrix
            (Matrix.of fun i j => d' i (g' j)) := by
      ext i j
      simp
    intro h
    apply hdet
    rw [Ideal.mem_comap]
    have h' : (Matrix.of fun i j => τS (d' i (τS.symm (τS (g' j))))).det ∈ r := h
    rwa [hM, ← RingHom.map_det] at h'
  · rw [Ideal.comap_coe, ← Ideal.map_symm, RingEquiv.height_map] at hht
    exact hht

theorem fibreCharZero_span_of_det {S : Type*} [CommRing S] (r : Ideal S) [r.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime r)] {N : ℕ} (g : Fin N → S) (hg : ∀ j, g j ∈ r)
    (d : Fin N → S →+ S) (hl : ∀ i a b, d i (a * b) = a * d i b + b * d i a)
    (hdet : (Matrix.of fun i j => d i (g j)).det ∉ r) (hht : r.height ≤ N) :
    r.map (algebraMap S (Localization.AtPrime r)) =
      Ideal.span (Set.range fun j => algebraMap S (Localization.AtPrime r) (g j)) := by
  classical
  set R := Localization.AtPrime r
  set x : Fin N → R := fun j => algebraMap S R (g j) with hxdef
  have hx : ∀ j, x j ∈ maximalIdeal R := fun j =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R r (g j)).2 (hg j)
  have hind : ∀ a : Fin N → R, ∑ j, a j * x j ∈ maximalIdeal R ^ 2 → ∀ j, a j ∈ maximalIdeal R :=
    fun a ha => regularQuotient_independent_of_derivation r g hg d hl hdet a ha
  obtain ⟨hreg, hdim⟩ := regularQuotient_of_independent x hx hind
  set I := Ideal.span (Set.range x) with hIdef
  have hIm : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.range_subset_iff.mpr hx)
  rw [Localization.AtPrime.map_eq_maximalIdeal]
  refine le_antisymm ?_ hIm

  have hdimR : ringKrullDim R = r.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height r R
  have hdim0 : ringKrullDim (R ⧸ I) ≤ 0 := by
    rw [hdimR, Fintype.card_fin] at hdim
    have hle : ringKrullDim (R ⧸ I) + (N : WithBot ℕ∞) ≤ (N : WithBot ℕ∞) := by
      rw [hdim]
      exact_mod_cast hht
    have hnn : (0 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := ringKrullDim_nonneg_of_nontrivial
    induction h : ringKrullDim (R ⧸ I) using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe a =>
      rw [h] at hle
      have : a + N ≤ N := by exact_mod_cast hle
      have ha : a = 0 := by
        induction a using ENat.recTopCoe with
        | top => simp at this
        | coe a =>
          have : a + N ≤ N := by exact_mod_cast this
          have : a = 0 := by omega
          simp [this]
      simp [ha]
  have hbot : maximalIdeal (R ⧸ I) = ⊥ := by
    have h1 := hreg.spanFinrank_maximalIdeal
    have h2 : ((maximalIdeal (R ⧸ I)).spanFinrank : WithBot ℕ∞) ≤ 0 := h1 ▸ hdim0
    have h3 : (maximalIdeal (R ⧸ I)).spanFinrank ≤ 0 := by exact_mod_cast h2
    exact (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp
      (Nat.le_zero.mp h3)
  intro y hy
  have hy' : Ideal.Quotient.mk I y ∈ maximalIdeal (R ⧸ I) := by
    rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ hy
  rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hy'
  exact hy'

theorem fibreCharZero_completedFibre {κ : Type u} [Field κ] [CharZero κ] (n m : ℕ)
    (q r : Ideal (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) [q.IsPrime] [r.IsPrime]
    (Y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))
    [Y.IsPrime]
    (hY : Y.comap (algebraMap (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) = r) :
    IsRegularLocalRing (Localization.AtPrime Y ⧸
      r.map (algebraMap (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
        (Localization.AtPrime Y))) := by
  classical
  obtain ⟨N, g, d, hl, hg, hdet, hht⟩ := fibreCharZero_jacobian n m r
  have : IsRegularRing (MvPowerSeries (Fin n) κ) := mvPowerSeries_isRegularRing (Fin n)
  have : IsRegularLocalRing (Localization.AtPrime r) := inferInstance
  have : IsRegularLocalRing (Localization.AtPrime q) := inferInstance
  have hspan := fibreCharZero_span_of_det r g hg d hl hdet hht
  have := CharZero.completion_isNoetherianRing (Localization.AtPrime q)
  have : IsRegularLocalRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) :=
    (CharZero.completion_isRegularLocalRing_iff _).mpr inferInstance
  have : CharZero (ResidueField
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) :=
    charZero_of_injective_ringHom ((residue _).comp ((algebraMap (Localization.AtPrime q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))).comp
        (algebraMap κ (Localization.AtPrime q)))).injective
  obtain ⟨N', -, ⟨e⟩⟩ := CharZero.exists_ringEquiv_mvPowerSeries_of_isRegularLocalRing
    (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))
  have := mvPowerSeries_isRegularRing (k := ResidueField
    (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) (Fin N')
  have : IsRegularRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) :=
    IsRegularRing.of_ringEquiv e
  choose D₁ hD₁l hD₁ using fun i => derivationCompletion_exists_localization_addMonoidHom
    q.primeCompl (Localization.AtPrime q) (d i) (hl i)
  choose D hDl hD using fun i => derivationCompletion_exists_adicCompletion_addMonoidHom
    (maximalIdeal (Localization.AtPrime q)) (D₁ i) (hD₁l i)
  refine Excellent.jacobianSeries_fibre r g hg hspan d D hDl (fun i z => ?_) hdet Y hY
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
    (Localization.AtPrime q), hD, hD₁ i z, ← IsScalarTower.algebraMap_apply]

private theorem fibreCharZero_isRegularRing_of_isLocalization {R A : Type*} [CommRing R]
    [IsRegularRing R] [CommRing A] [Algebra R A] (M : Submonoid R) [IsLocalization M A] :
    IsRegularRing A := by
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing M A inferInstance
  refine ⟨fun P' hP' => ?_⟩
  let P : Ideal R := P'.comap (algebraMap R A)
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have : IsLocalization.AtPrime (Localization.AtPrime P') P :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ P'
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
      (Localization.AtPrime P')).toRingEquiv

private theorem fibreCharZero_isRegularRing_fractionRing {k S : Type u} [Field k] [CommRing S]
    [Algebra k S] [IsRegularRing S] (ι : Type u) [Finite ι] :
    IsRegularRing (FractionRing (MvPolynomial ι k) ⊗[k] S) := by
  have h1 : IsRegularRing (MvPolynomial ι k ⊗[k] S) :=
    IsRegularRing.of_ringEquiv ((Algebra.TensorProduct.comm k (MvPolynomial ι k) S).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv k S).toRingEquiv).symm
  have h2 : IsRegularRing ((MvPolynomial ι k ⊗[k] S) ⊗[MvPolynomial ι k]
      FractionRing (MvPolynomial ι k)) :=
    fibreCharZero_isRegularRing_of_isLocalization
      (Algebra.algebraMapSubmonoid (MvPolynomial ι k ⊗[k] S) (nonZeroDivisors (MvPolynomial ι k)))
  exact IsRegularRing.of_ringEquiv ((Algebra.TensorProduct.comm (MvPolynomial ι k)
    (MvPolynomial ι k ⊗[k] S) (FractionRing (MvPolynomial ι k))).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange k (MvPolynomial ι k) (MvPolynomial ι k)
        (FractionRing (MvPolynomial ι k)) S).toRingEquiv)

theorem fibreCharZero_finitelyGenerated {k S K : Type u} [Field k] [CharZero k] [CommRing S]
    [Algebra k S] [IsNoetherianRing S] [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
    (hS : ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k'],
      IsRegularRing (TensorProduct k S k')) :
    IsRegularRing (TensorProduct k S K) := by
  classical
  have : IsRegularRing S :=
    have := hS k
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.rid k k S).toRingEquiv
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k K
  let L := IntermediateField.adjoin k (Set.range ((↑) : s → K))
  let e : FractionRing (MvPolynomial s k) ≃ₐ[k] L := hs.1.aevalEquivField
  have : Algebra.IsAlgebraic L K := hs.isAlgebraic_field
  have : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp k L K
  have : FiniteDimensional L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hreg1 : IsRegularRing (L ⊗[k] S) :=
    have := fibreCharZero_isRegularRing_fractionRing (k := k) (S := S) s
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.congr e AlgEquiv.refl).toRingEquiv
  have hreg2 : IsRegularRing ((L ⊗[k] S) ⊗[L] K) :=
    Excellent.regularityField_separable
  exact IsRegularRing.of_ringEquiv ((Algebra.TensorProduct.comm L (L ⊗[k] S) K).toRingEquiv.trans
    ((Algebra.TensorProduct.cancelBaseChange k L L K S).toRingEquiv.trans
      (Algebra.TensorProduct.comm k K S).toRingEquiv))

end LargeCharacteristic.Mixed

end
