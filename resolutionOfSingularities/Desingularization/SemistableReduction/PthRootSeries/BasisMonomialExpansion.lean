import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialFamilyDefs
import Desingularization.CompleteValuedFields.FormalPartialDeriv
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseExpansion
open MvPowerSeries

section
variable {n : ℕ} {P : Type u} [NormedField P]

abbrev SeriesRing (n : ℕ) (P : Type u) [NormedField P] := MvPowerSeries (Fin n) P

lemma eval_map_C_eq_aeval (β : Fin n → SeriesRing n P) (q : MvPolynomial (Fin n) P) :
    MvPolynomial.eval β (MvPolynomial.map (C : P →+* SeriesRing n P) q) = MvPolynomial.aeval β q := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]; rfl

lemma pderiv_eval_eq_sum_of_pderiv_coeff_eq_zero (β : Fin n → SeriesRing n P) (G : MvPolynomial (Fin n) (SeriesRing n P))
    (hG : ∀ I l, MvPowerSeries.pderiv (R := P) l (G.coeff I) = 0) (l : Fin n) :
    MvPowerSeries.pderiv (R := P) l (MvPolynomial.eval β G) =
      ∑ a, MvPolynomial.eval β (MvPolynomial.pderiv a G) * MvPowerSeries.pderiv (R := P) l (β a) := by
  classical
  have mono : ∀ (I : Fin n →₀ ℕ) (c : SeriesRing n P), MvPowerSeries.pderiv (R := P) l c = 0 →
      MvPowerSeries.pderiv (R := P) l (MvPolynomial.eval β (MvPolynomial.monomial I c)) =
        ∑ a, MvPolynomial.eval β (MvPolynomial.pderiv a (MvPolynomial.monomial I c)) *
          MvPowerSeries.pderiv (R := P) l (β a) := by
    intro I c hc
    have e : MvPolynomial.monomial I c =
        MvPolynomial.C c * MvPolynomial.map (C : P →+* SeriesRing n P) (MvPolynomial.monomial I 1) := by
      rw [MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one]
    have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.pderiv_aeval β (MvPolynomial.monomial I 1) l
    rw [e, map_mul, MvPolynomial.eval_C, eval_map_C_eq_aeval, Derivation.leibniz, hc, smul_zero, add_zero,
      smul_eq_mul, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_map, map_mul, MvPolynomial.eval_C,
      eval_map_C_eq_aeval, mul_assoc]
  conv_lhs => rw [MvPolynomial.as_sum G]
  conv_rhs => enter [2, a]; rw [MvPolynomial.as_sum G]
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun I _ => mono I _ (hG I l)

end
section
variable {n : ℕ} {P : Type u} [NormedField P]

lemma eq_zero_of_sum_mul_eq_zero_of_isUnit_det (M : Matrix (Fin n) (Fin n) (SeriesRing n P)) (hM : IsUnit M.det) (v : Fin n → SeriesRing n P)
    (h : ∀ l, ∑ a, v a * M a l = 0) : v = 0 := by
  have h0 : Matrix.vecMul v M = 0 := funext fun l => h l
  have : v = Matrix.vecMul (Matrix.vecMul v M) M⁻¹ := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hM, Matrix.vecMul_one]
  rw [this, h0, Matrix.zero_vecMul]

lemma eq_zero_of_mul_natCast_eq_zero (p : ℕ) [CharP P p] {m : ℕ} (h0 : 0 < m) (hm : m < p) (c : SeriesRing n P)
    (h : c * (m : SeriesRing n P) = 0) : c = 0 := by
  have hm' : (m : P) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff P p]; exact fun hd => absurd (Nat.le_of_dvd h0 hd) (by omega)
  have e : (m : SeriesRing n P) = C (m : P) := by simp
  have := congrArg (· * C ((m : P)⁻¹)) h
  simp only [e, mul_assoc, ← map_mul, mul_inv_cancel₀ hm', map_one, mul_one, zero_mul] at this
  exact this

theorem mvPolynomial_eq_zero_of_eval_eq_zero (p : ℕ) [CharP P p] (β : Fin n → SeriesRing n P)
    (hdet : IsUnit (Matrix.of fun a l => MvPowerSeries.pderiv (R := P) l (β a)).det) :
    ∀ (N : ℕ) (G : MvPolynomial (Fin n) (SeriesRing n P)), (∀ I l, MvPowerSeries.pderiv (R := P) l (G.coeff I) = 0) →
      (∀ I ∈ G.support, ∀ a, I a < p) → (∀ I ∈ G.support, I.degree < N) →
      MvPolynomial.eval β G = 0 → G = 0 := by
  classical
  intro N
  induction N with
  | zero =>
    intro G _ _ hN _
    refine MvPolynomial.ext _ _ fun I => ?_
    rw [MvPolynomial.coeff_zero_apply]; by_contra h
    exact absurd (hN I (MvPolynomial.mem_support_iff.2 h)) (Nat.not_lt_zero _)
  | succ N ih =>
    intro G hG hp hN h0
    have hv : ∀ a, MvPolynomial.eval β (MvPolynomial.pderiv a G) = 0 := by
      have := eq_zero_of_sum_mul_eq_zero_of_isUnit_det _ hdet (fun a => MvPolynomial.eval β (MvPolynomial.pderiv a G)) fun l => by
        simp only [Matrix.of_apply]; rw [← pderiv_eval_eq_sum_of_pderiv_coeff_eq_zero β G hG l, h0, map_zero]
      exact fun a => congrFun this a
    have hd : ∀ a, MvPolynomial.pderiv a G = 0 := by
      intro a
      refine ih _ (fun I l => ?_) (fun I hI b => ?_) (fun I hI => ?_) (hv a)
      · rw [MvPolynomial.coeff_pderiv, Derivation.leibniz, hG, smul_zero, add_zero]
        have : (I a + 1 : SeriesRing n P) = ((I a + 1 : ℕ) : SeriesRing n P) := by push_cast; rfl
        rw [this, Derivation.map_natCast, smul_zero]
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hI
        have hs := left_ne_zero_of_mul hI
        have := hp _ (MvPolynomial.mem_support_iff.2 hs) b
        simp only [Finsupp.coe_add, Pi.add_apply] at this
        omega
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hI
        have hs := left_ne_zero_of_mul hI
        have := hN _ (MvPolynomial.mem_support_iff.2 hs)
        rw [map_add, Finsupp.degree_single] at this
        omega
    have hsupp : ∀ I ∈ G.support, I = 0 := by
      intro I hI
      by_contra hne
      obtain ⟨a, ha⟩ : ∃ a, I a ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
      have hle : Finsupp.single a 1 ≤ I := by
        intro b; by_cases hb : b = a
        · subst hb; simp; omega
        · simp [Ne.symm hb]
      have hc := MvPolynomial.coeff_pderiv (i := a) G (I - Finsupp.single a 1)
      rw [hd a, MvPolynomial.coeff_zero_apply, tsub_add_cancel_of_le hle] at hc
      have hIa : (I - Finsupp.single a 1 : Fin n →₀ ℕ) a + 1 = I a := by
        simp; omega
      have hc' : G.coeff I * ((I a : ℕ) : SeriesRing n P) = 0 := by
        rw [← hIa]; push_cast; exact hc.symm
      exact MvPolynomial.mem_support_iff.1 hI
        (eq_zero_of_mul_natCast_eq_zero p (Nat.pos_of_ne_zero ha) (hp I hI a) _ hc')
    have hC : G = MvPolynomial.C (G.coeff 0) := by
      refine MvPolynomial.ext _ _ fun I => ?_
      rw [MvPolynomial.coeff_C]
      by_cases hI : I = 0
      · subst hI; simp
      · rw [if_neg (Ne.symm hI)]
        by_contra h; exact hI (hsupp I (MvPolynomial.mem_support_iff.2 h))
    rw [hC, MvPolynomial.eval_C] at h0
    rw [hC, h0, map_zero]

end
section
variable {n : ℕ} {P : Type u} [NormedField P] {F : Type u} [Field F]

theorem eq_zero_of_sum_basisMonomial_mul_pow_eq_zero (p : ℕ) [Fact p.Prime] [CharP P p] (T : F →+* SeriesRing n P) (ι : F →+* P)
    (hT : ∀ x, constantCoeff (T x) = ι x) (tt : Fin n → F)
    (hdet : IsUnit (Matrix.of fun a l => MvPowerSeries.pderiv (R := P) l (T (tt a))).det)
    (a : (Fin n → Fin p) → F) (h : ∑ I, Desingularization.SemistableReduction.AlgClosedValuedFields.basisMonomial tt I * a I ^ p = 0) : a = 0 := by
  classical
  let e : (Fin n → Fin p) → (Fin n →₀ ℕ) := fun I => Finsupp.equivFunOnFinite.symm fun i => (I i : ℕ)
  have he_app : ∀ I i, e I i = (I i : ℕ) := fun I i => by simp [e]
  have he : Function.Injective e := by
    intro I J hImageEq; funext i; apply Fin.ext
    have := congrArg (fun f => f i) hImageEq; simpa [he_app] using this
  let G : MvPolynomial (Fin n) (SeriesRing n P) := ∑ I, MvPolynomial.monomial (e I) (T (a I) ^ p)
  have hcoeff : ∀ J, G.coeff J = ∑ I, if e I = J then T (a I) ^ p else 0 := by
    intro J; simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hcI : ∀ I, G.coeff (e I) = T (a I) ^ p := by
    intro I
    rw [hcoeff, Finset.sum_eq_single I (fun J _ hJ => if_neg (fun h' => hJ (he h')))
      (by simp), if_pos rfl]
  have hsupp : ∀ J ∈ G.support, ∃ I, e I = J := by
    intro J hJ
    by_contra hne; push Not at hne
    apply MvPolynomial.mem_support_iff.1 hJ
    rw [hcoeff]; exact Finset.sum_eq_zero fun I _ => if_neg (hne I)
  have hev : MvPolynomial.eval (fun i => T (tt i)) G = 0 := by
    have h' := congrArg T h
    rw [map_zero, map_sum] at h'
    rw [← h']
    simp only [G, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul, Desingularization.SemistableReduction.AlgClosedValuedFields.basisMonomial, map_prod, mul_comm]
    simp only [he_app, map_pow]
  have hG0 : G = 0 := by
    refine mvPolynomial_eq_zero_of_eval_eq_zero p (fun i => T (tt i)) hdet
      ((Finset.univ.sup fun I => (e I).degree) + 1) G ?_ ?_ ?_ hev
    · intro J l; rw [hcoeff, map_sum]; refine Finset.sum_eq_zero fun I _ => ?_
      split_ifs
      · rw [Derivation.leibniz_pow, nsmul_eq_mul, ← map_natCast (C : P →+* SeriesRing n P), CharP.cast_eq_zero,
          map_zero, zero_mul]
      · exact map_zero _
    · intro J hJ b
      obtain ⟨I, rfl⟩ := hsupp J hJ
      rw [he_app]; exact (I b).2
    · intro J hJ
      obtain ⟨I, rfl⟩ := hsupp J hJ
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun I => (e I).degree) (Finset.mem_univ I))
  funext I
  have h1 := hcI I
  rw [hG0, MvPolynomial.coeff_zero_apply] at h1
  have h2 := congrArg constantCoeff h1
  rw [map_zero, map_pow, hT] at h2
  exact (map_eq_zero ι).1 (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 h2.symm)

end
section
variable {n : ℕ} {F : Type u} [Field F]

theorem exists_eq_sum_basisMonomial_mul_pow_of_independent (p : ℕ) [Fact p.Prime] [CharP F p] (u tt : Fin n → F)
    (hu : ∀ x : F, ∃ a : (Fin n → Fin p) → F, x = ∑ I, Desingularization.SemistableReduction.AlgClosedValuedFields.basisMonomial u I * a I ^ p)
    (hind : ∀ a : (Fin n → Fin p) → F, ∑ I, Desingularization.SemistableReduction.AlgClosedValuedFields.basisMonomial tt I * a I ^ p = 0 → a = 0) :
    ∀ x : F, ∃ c : (Fin n → Fin p) → F, x = ∑ I, Desingularization.SemistableReduction.AlgClosedValuedFields.basisMonomial tt I * c I ^ p := by
  classical
  let K0 : Subfield F := (frobenius F p).fieldRange
  have hK0 : ∀ c : K0, ∃ y : F, (c : F) = y ^ p := fun c => by
    obtain ⟨y, hy⟩ := c.2; exact ⟨y, hy.symm⟩
  have hpow : ∀ y : F, y ^ p ∈ K0 := fun y => ⟨y, rfl⟩
  let bt : (Fin n → Fin p) → F := fun I => Desingularization.SemistableReduction.AlgClosedValuedFields.basisMonomial tt I
  let bu : (Fin n → Fin p) → F := fun I => Desingularization.SemistableReduction.AlgClosedValuedFields.basisMonomial u I
  have hli : LinearIndependent K0 bt := by
    rw [Fintype.linearIndependent_iff]
    intro g hg I
    choose y hy using fun I => hK0 (g I)
    have : y = 0 := hind y (by
      rw [← hg]; refine Finset.sum_congr rfl fun J _ => ?_
      rw [Subfield.smul_def, hy, smul_eq_mul, mul_comm])
    apply Subtype.ext
    rw [hy, this, Pi.zero_apply, zero_pow (Fact.out : p.Prime).ne_zero]; rfl
  have hspan : Submodule.span K0 (Set.range bu) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨a, ha⟩ := hu x
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun I => ⟨a I ^ p, hpow _⟩, ?_⟩
    rw [ha]; refine Finset.sum_congr rfl fun J _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, mul_comm]
  have : Module.Finite K0 F := ⟨⟨Finset.univ.image bu, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hspan⟩⟩
  have hcard : Fintype.card (Fin n → Fin p) = Module.finrank K0 F := by
    refine le_antisymm hli.fintype_card_le_finrank ?_
    have := finrank_range_le_card (R := K0) bu
    unfold Set.finrank at this; rwa [hspan, finrank_top] at this
  have htop := hli.span_eq_top_of_card_eq_finrank' hcard
  intro x
  have hx : x ∈ Submodule.span K0 (Set.range bt) := by rw [htop]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K0).1 hx
  choose y hy using fun I => hK0 (c I)
  refine ⟨y, ?_⟩
  rw [← hc]; refine Finset.sum_congr rfl fun J _ => ?_
  rw [Subfield.smul_def, hy, smul_eq_mul, mul_comm]

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseExpansion
