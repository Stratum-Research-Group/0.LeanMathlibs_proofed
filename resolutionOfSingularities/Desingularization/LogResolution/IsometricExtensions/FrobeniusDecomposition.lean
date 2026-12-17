import Desingularization.LogResolution.IsometricExtensions.EvalWithCoeffMap
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type*} [CommRing P]

noncomputable def exponentBox (j q : ℕ) : Finset (Fin j →₀ ℕ) :=
  Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => q - 1)

omit hp in
lemma mem_exponentBox {q : ℕ} (hq : 0 < q) {I : Fin j →₀ ℕ} : I ∈ exponentBox j q ↔ ∀ i, I i < q := by
  simp only [exponentBox, Finset.mem_Iic, Finsupp.le_def, Finsupp.equivFunOnFinite_symm_apply_apply]
  exact forall_congr' fun i => by omega

noncomputable def exponentClassPart (q : ℕ) (I : Fin j →₀ ℕ) (f : MvPowerSeries (Fin j) P) : MvPowerSeries (Fin j) P :=
  fun K => coeff (q • K + I) f

omit hp in
lemma coeff_exponentClassPart (q : ℕ) (I K : Fin j →₀ ℕ) (f : MvPowerSeries (Fin j) P) :
    coeff K (exponentClassPart q I f) = coeff (q • K + I) f := rfl

omit hp in
lemma eq_sum_monomial_mul_expand_exponentClassPart {q : ℕ} (hq : q ≠ 0) (f : MvPowerSeries (Fin j) P) :
    f = ∑ I ∈ exponentBox j q, monomial I 1 * expand q hq (exponentClassPart q I f) := by
  classical
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq
  ext M
  rw [map_sum]
  simp_rw [coeff_monomial_mul, one_mul]
  set I0 : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => M i % q with hI0def
  set Mq : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => M i / q with hMqdef
  have hM : M = q • Mq + I0 := by
    ext i; simp [I0, Mq, Nat.div_add_mod]
  have hI0 : I0 ∈ exponentBox j q := (mem_exponentBox hq0).2 fun i => by simp [I0]; exact Nat.mod_lt _ hq0
  have hle : I0 ≤ M := by rw [hM]; exact le_add_self
  rw [Finset.sum_eq_single I0]
  · rw [if_pos hle, show M - I0 = q • Mq by rw [hM, add_tsub_cancel_right], coeff_expand_smul,
      coeff_exponentClassPart, ← hM]
  · intro I hI hne
    split_ifs with hIM
    · obtain ⟨i, hi⟩ : ∃ i, I i ≠ I0 i := by
        by_contra h; push Not at h; exact hne (Finsupp.ext h)
      apply coeff_expand_of_not_dvd q hq _ (i := i)
      intro hd
      apply hi
      have hIi := ((mem_exponentBox hq0).1 hI) i
      have hMi : I i ≤ M i := hIM i
      rw [Finsupp.tsub_apply] at hd
      obtain ⟨c, hc⟩ := hd
      have : M i = I i + q * c := by omega
      simp only [I0, Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hIi]
    · rfl
  · intro h; exact absurd hI0 h

variable [CharP P p] [PerfectRing P p]

noncomputable def frobeniusRootPart (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] (N : ℕ)
    (I : Fin j →₀ ℕ) (f : MvPowerSeries (Fin j) P) : MvPowerSeries (Fin j) P :=
  map ((iterateFrobeniusEquiv P p N).symm : P →+* P) (exponentClassPart (p ^ N) I f)

lemma frobeniusRootPart_pow_eq_expand (N : ℕ) (I : Fin j →₀ ℕ) (f : MvPowerSeries (Fin j) P) :
    frobeniusRootPart p N I f ^ p ^ N = expand (p ^ N) (pow_ne_zero N hp.out.ne_zero) (exponentClassPart (p ^ N) I f) := by
  have : ExpChar P p := ExpChar.prime hp.out
  rw [← map_iterateFrobenius_expand p hp.out.ne_zero (frobeniusRootPart p N I f) N, frobeniusRootPart, map_expand, map_map]
  have hid : (iterateFrobenius P p N).comp ((iterateFrobeniusEquiv P p N).symm : P →+* P) =
      RingHom.id P := by
    ext a
    simp only [RingHom.comp_apply, RingHom.id_apply, ← coe_iterateFrobeniusEquiv]
    exact (iterateFrobeniusEquiv P p N).apply_symm_apply a
  rw [hid, map_id]; rfl

noncomputable def frobeniusDecomposition (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] (N : ℕ)
    (f : MvPowerSeries (Fin j) P) : MvPolynomial (Fin j) (MvPowerSeries (Fin j) P) :=
  ∑ I ∈ exponentBox j (p ^ N), MvPolynomial.monomial I (frobeniusRootPart p N I f ^ p ^ N)

lemma coeff_frobeniusDecomposition (N : ℕ) (f : MvPowerSeries (Fin j) P) (K : Fin j →₀ ℕ) :
    (frobeniusDecomposition p N f).coeff K = if K ∈ exponentBox j (p ^ N) then frobeniusRootPart p N K f ^ p ^ N else 0 := by
  classical
  rw [frobeniusDecomposition, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

lemma isEvalWithPowCoeffs_frobeniusDecomposition (N : ℕ) (f : MvPowerSeries (Fin j) P) :
    IsEvalWithPowCoeffs p (fun i => (X i : MvPowerSeries (Fin j) P)) N f (frobeniusDecomposition p N f) := by
  classical
  constructor
  · intro K
    rw [coeff_frobeniusDecomposition]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, by rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)]⟩
  · rw [frobeniusDecomposition, map_sum]
    conv_rhs => rw [eq_sum_monomial_mul_expand_exponentClassPart (pow_ne_zero N hp.out.ne_zero) f]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MvPolynomial.aeval_monomial, frobeniusRootPart_pow_eq_expand, ← MvPowerSeries.monomial_one_eq,
      Algebra.algebraMap_self, RingHom.id_apply, mul_comm]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type*} [CommRing S] {O : Type*} [CommRing O]
  [Algebra S O]

noncomputable def mapCoeffsAdd (δ : O →+ O) (G : MvPolynomial σ O) : MvPolynomial σ O :=
  ∑ K ∈ G.support, MvPolynomial.monomial K (δ (G.coeff K))

omit [Fintype σ] [DecidableEq σ] in
lemma coeff_mapCoeffsAdd (δ : O →+ O) (G : MvPolynomial σ O) (K : σ →₀ ℕ) :
    (mapCoeffsAdd δ G).coeff K = δ (G.coeff K) := by
  classical
  rw [mapCoeffsAdd, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]

omit [Fintype σ] in
lemma mapCoeffsAdd_C (δ : O →+ O) (a : O) : mapCoeffsAdd δ (MvPolynomial.C a : MvPolynomial σ O) =
    MvPolynomial.C (δ a) := by
  ext K; rw [coeff_mapCoeffsAdd, MvPolynomial.coeff_C, MvPolynomial.coeff_C]; split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
lemma mapCoeffsAdd_add (δ : O →+ O) (G H : MvPolynomial σ O) : mapCoeffsAdd δ (G + H) = mapCoeffsAdd δ G + mapCoeffsAdd δ H := by
  ext K; simp [coeff_mapCoeffsAdd]

omit [Fintype σ] in
lemma mapCoeffsAdd_mul_X (δ : O →+ O) (G : MvPolynomial σ O) (n : σ) :
    mapCoeffsAdd δ (G * MvPolynomial.X n) = mapCoeffsAdd δ G * MvPolynomial.X n := by
  ext K; rw [coeff_mapCoeffsAdd, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs <;> simp [coeff_mapCoeffsAdd]

lemma derivation_aeval_eq_sum_pderiv_add (δ : Derivation S O O) (x : σ → O) (G : MvPolynomial σ O) :
    δ (MvPolynomial.aeval x G) = ∑ l, MvPolynomial.aeval x (MvPolynomial.pderiv l G) * δ (x l) +
      MvPolynomial.aeval x (mapCoeffsAdd δ.toLinearMap.toAddMonoidHom G) := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [mapCoeffsAdd_C]
    simp [MvPolynomial.aeval_C]
  | add F G hF hG =>
    rw [map_add, map_add, hF, hG, mapCoeffsAdd_add, map_add]
    simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
  | mul_X F n hF =>
    rw [mapCoeffsAdd_mul_X, show MvPolynomial.aeval x (F * MvPolynomial.X n) = MvPolynomial.aeval x F * x n by
      simp, Derivation.leibniz, hF, smul_eq_mul, smul_eq_mul, map_mul (MvPolynomial.aeval x),
      MvPolynomial.aeval_X]
    have hs : ∑ l, MvPolynomial.aeval x (MvPolynomial.pderiv l (F * MvPolynomial.X n)) * δ (x l) =
        x n * ∑ l, MvPolynomial.aeval x (MvPolynomial.pderiv l F) * δ (x l) +
          MvPolynomial.aeval x F * δ (x n) := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
        MvPolynomial.aeval_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
    rw [hs]; ring

end

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition
