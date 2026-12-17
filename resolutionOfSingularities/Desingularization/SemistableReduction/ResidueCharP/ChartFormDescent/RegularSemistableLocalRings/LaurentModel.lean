import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistable
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LaurentModelEmbedding

open MvPolynomial

variable {O k : Type u} [CommRing O] [Field k] [Algebra O k]

def monomialExponent {r : ℕ} (b : Fin (r + 1) →₀ ℕ) : Fin r → ℤ := fun i => (b i.succ : ℤ) - (b 0 : ℤ)

noncomputable def mvPolynomialToLaurent (k : Type u) [Field k] [Algebra O k] (r : ℕ) (ϖ : O) :
    MvPolynomial (Fin (r + 1)) O →ₐ[O] AddMonoidAlgebra k (Fin r → ℤ) :=
  aeval (Fin.cons (AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) (algebraMap O k ϖ))
    (fun i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k)))

theorem mvPolynomialToLaurent_X_zero (r : ℕ) (ϖ : O) :
    mvPolynomialToLaurent k r ϖ (X 0) = AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) (algebraMap O k ϖ) := by
  simp [mvPolynomialToLaurent]

theorem mvPolynomialToLaurent_X_succ (r : ℕ) (ϖ : O) (i : Fin r) :
    mvPolynomialToLaurent k r ϖ (X i.succ) = AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k) := by
  simp [mvPolynomialToLaurent]

theorem mvPolynomialToLaurent_C (r : ℕ) (ϖ : O) (c : O) :
    mvPolynomialToLaurent k r ϖ (C c) = AddMonoidAlgebra.single 0 (algebraMap O k c) := by
  rw [mvPolynomialToLaurent, aeval_C]; rfl

theorem mvPolynomialToLaurent_monomial (r : ℕ) (ϖ : O) (b : Fin (r + 1) →₀ ℕ) : ∀ c : O,
    mvPolynomialToLaurent k r ϖ (monomial b c) =
      AddMonoidAlgebra.single (monomialExponent b) (algebraMap O k c * algebraMap O k ϖ ^ b 0) := by
  induction b using Finsupp.induction_linear with
  | zero =>
    intro c
    rw [show (monomial (0 : Fin (r + 1) →₀ ℕ) c) = C c from rfl, mvPolynomialToLaurent_C]
    congr 1
    simp
  | add f g hf hg =>
    intro c
    rw [show monomial (f + g) c = monomial f c * monomial g 1 by rw [monomial_mul, mul_one], map_mul,
      hf, hg, AddMonoidAlgebra.single_mul_single]
    congr 1
    · funext i; simp only [monomialExponent, Finsupp.add_apply, Pi.add_apply]; push_cast; ring
    · rw [Finsupp.add_apply, pow_add, map_one]; ring
  | single j n =>
    intro c
    rw [show monomial (Finsupp.single j n) c = C c * X j ^ n by
      rw [X_pow_eq_monomial, C_mul_monomial, mul_one], map_mul, map_pow, mvPolynomialToLaurent_C]
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [mvPolynomialToLaurent_X_zero, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
      congr 1
      · funext i; simp [monomialExponent, Fin.succ_ne_zero]
      · simp
    · rw [mvPolynomialToLaurent_X_succ, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
      congr 1
      · funext l
        by_cases hl : l = i
        · subst hl; simp [monomialExponent, Fin.succ_ne_zero]
        · simp [monomialExponent, Fin.succ_ne_zero, hl]
      · simp [Fin.succ_ne_zero]

noncomputable def allOnesExponent (r : ℕ) : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

theorem allOnesExponent_apply (r : ℕ) (j : Fin (r + 1)) : allOnesExponent r j = 1 := rfl

theorem prod_X_eq_monomial_allOnesExponent (r : ℕ) : (∏ i : Fin (r + 1), (X i : MvPolynomial (Fin (r + 1)) O)) = monomial (allOnesExponent r) 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [allOnesExponent_apply]

noncomputable abbrev modelIdeal (r : ℕ) (ϖ : O) : Ideal (MvPolynomial (Fin (r + 1)) O) :=
  Ideal.span {(∏ i : Fin (r + 1), (X i : MvPolynomial (Fin (r + 1)) O)) - C ϖ}

theorem mvPolynomialToLaurent_eq_zero_of_mem_modelIdeal (r : ℕ) (ϖ : O) : ∀ F ∈ modelIdeal r ϖ, mvPolynomialToLaurent k r ϖ F = 0 := by
  intro F hF
  obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton'.1 hF
  rw [map_mul, map_sub, prod_X_eq_monomial_allOnesExponent, mvPolynomialToLaurent_monomial, mvPolynomialToLaurent_C]
  have : monomialExponent (allOnesExponent r) = 0 := by funext i; simp [monomialExponent, allOnesExponent_apply]
  rw [this, allOnesExponent_apply]
  simp

theorem exists_monomial_sub_mem_modelIdeal_support_exists_eq_zero (r : ℕ) (ϖ : O) (n : ℕ) : ∀ (b : Fin (r + 1) →₀ ℕ) (c : O), b 0 = n →
    ∃ G : MvPolynomial (Fin (r + 1)) O, monomial b c - G ∈ modelIdeal r ϖ ∧ ∀ b' ∈ G.support, ∃ j, b' j = 0 := by
  induction n with
  | zero =>
    intro b c hb
    refine ⟨monomial b c, by rw [sub_self]; exact Ideal.zero_mem _, fun b' hb' => ⟨0, ?_⟩⟩
    rw [Finset.mem_singleton.1 (support_monomial_subset hb')]; exact hb
  | succ n ih =>
    intro b c hb
    by_cases hz : ∃ j, b j = 0
    · refine ⟨monomial b c, by rw [sub_self]; exact Ideal.zero_mem _, fun b' hb' => ?_⟩
      rw [Finset.mem_singleton.1 (support_monomial_subset hb')]; exact hz
    · push Not at hz
      have hle : allOnesExponent r ≤ b := fun j => by
        rw [allOnesExponent_apply]; exact Nat.one_le_iff_ne_zero.2 (hz j)
      have hb1 : b - allOnesExponent r + allOnesExponent r = b := tsub_add_cancel_of_le hle
      obtain ⟨G, hG, hs⟩ := ih (b - allOnesExponent r) (c * ϖ) (by
        rw [Finsupp.tsub_apply, allOnesExponent_apply, hb]; rfl)
      refine ⟨G, ?_, hs⟩
      have e1 : monomial b c - G = monomial (b - allOnesExponent r) c *
          ((∏ i : Fin (r + 1), (X i : MvPolynomial (Fin (r + 1)) O)) - C ϖ)
          + (monomial (b - allOnesExponent r) (c * ϖ) - G) := by
        rw [mul_sub, prod_X_eq_monomial_allOnesExponent, monomial_mul, hb1, mul_one, mul_comm _ (C ϖ), C_mul_monomial, mul_comm ϖ c]
        ring
      rw [e1]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) hG

theorem exists_sub_mem_modelIdeal_support_exists_eq_zero (r : ℕ) (ϖ : O) (F : MvPolynomial (Fin (r + 1)) O) :
    ∃ G : MvPolynomial (Fin (r + 1)) O, F - G ∈ modelIdeal r ϖ ∧ ∀ b' ∈ G.support, ∃ j, b' j = 0 := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial b c => exact exists_monomial_sub_mem_modelIdeal_support_exists_eq_zero r ϖ _ b c rfl
  | add p q hp hq =>
    obtain ⟨G₁, h1, s1⟩ := hp
    obtain ⟨G₂, h2, s2⟩ := hq
    refine ⟨G₁ + G₂, ?_, fun b' hb' => ?_⟩
    · rw [show p + q - (G₁ + G₂) = (p - G₁) + (q - G₂) by ring]; exact Ideal.add_mem _ h1 h2
    · rcases Finset.mem_union.1 (support_add hb') with h | h
      · exact s1 _ h
      · exact s2 _ h

theorem monomialExponent_inj_of_exists_eq_zero {r : ℕ} {b b' : Fin (r + 1) →₀ ℕ} (h : ∃ j, b j = 0) (h' : ∃ j, b' j = 0)
    (he : monomialExponent b = monomialExponent b') : b = b' := by
  obtain ⟨j₁, h1⟩ := h
  obtain ⟨j₂, h2⟩ := h'
  have key : ∀ j : Fin (r + 1), (b j : ℤ) - b 0 = (b' j : ℤ) - b' 0 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · exact congrFun he i
  have k1 := key j₁
  have k2 := key j₂
  ext j
  have k3 := key j
  omega

theorem eq_zero_of_mvPolynomialToLaurent_eq_zero (hO : Function.Injective (algebraMap O k)) (r : ℕ) (ϖ : O) (hϖ : ϖ ≠ 0)
    (G : MvPolynomial (Fin (r + 1)) O) (hs : ∀ b' ∈ G.support, ∃ j, b' j = 0) (h0 : mvPolynomialToLaurent k r ϖ G = 0) : G = 0 := by
  classical
  by_contra hne
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hne (support_eq_empty.1 h))
  have e1 : mvPolynomialToLaurent k r ϖ G = ∑ b' ∈ G.support,
      AddMonoidAlgebra.single (monomialExponent b') (algebraMap O k (coeff b' G) * algebraMap O k ϖ ^ b' 0) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun b' _ => mvPolynomialToLaurent_monomial r ϖ b' _
  have e2 := congrArg (fun z => z.coeff (monomialExponent b)) (e1.symm.trans h0)
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at e2
  rw [Finset.sum_eq_single b (fun b' hb' hne' => by
      rw [Finsupp.single_apply, if_neg fun he => hne' (monomialExponent_inj_of_exists_eq_zero (hs _ hb') (hs _ hb) he)])
    (fun h => absurd hb h), Finsupp.single_eq_same] at e2
  rcases mul_eq_zero.1 e2 with h | h
  · exact (mem_support_iff.1 hb) (hO (by rw [h, map_zero]))
  · exact hϖ (hO (by rw [eq_zero_of_pow_eq_zero h, map_zero]))

noncomputable def modelToLaurent (k : Type u) [Field k] [Algebra O k] (r : ℕ) (ϖ : O) :
    Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r ϖ →ₐ[O] AddMonoidAlgebra k (Fin r → ℤ) :=
  Ideal.Quotient.liftₐ _ (mvPolynomialToLaurent k r ϖ) (mvPolynomialToLaurent_eq_zero_of_mem_modelIdeal r ϖ)

theorem modelToLaurent_mk (r : ℕ) (ϖ : O) (F : MvPolynomial (Fin (r + 1)) O) :
    modelToLaurent k r ϖ (Ideal.Quotient.mk _ F) = mvPolynomialToLaurent k r ϖ F := rfl

theorem modelToLaurent_injective (hO : Function.Injective (algebraMap O k)) (r : ℕ) (ϖ : O) (hϖ : ϖ ≠ 0) :
    Function.Injective (modelToLaurent k r ϖ) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [modelToLaurent_mk] at ht
  obtain ⟨G, hG, hs⟩ := exists_sub_mem_modelIdeal_support_exists_eq_zero r ϖ F
  have h1 : mvPolynomialToLaurent k r ϖ G = 0 := by
    have h3 := mvPolynomialToLaurent_eq_zero_of_mem_modelIdeal (k := k) r ϖ _ hG
    rw [map_sub, ht, zero_sub, neg_eq_zero] at h3; exact h3
  have h2 := eq_zero_of_mvPolynomialToLaurent_eq_zero hO r ϖ hϖ G hs h1
  rw [h2, sub_zero] at hG
  exact Ideal.Quotient.eq_zero_iff_mem.2 hG

variable {K : Type u} [Field K] [Algebra k K]

noncomputable def monomialHom {r : ℕ} (e : Fin r → Kˣ) : Multiplicative (Fin r → ℤ) →* K where
  toFun a := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a.toAdd
  map_one' := by simp [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial]
  map_mul' a b := by simp [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial, zpow_add, Finset.prod_mul_distrib]

noncomputable def laurentEval (k : Type u) [Field k] [Algebra k K] {r : ℕ} (e : Fin r → Kˣ) :
    AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] K := AddMonoidAlgebra.lift k K (Fin r → ℤ) (monomialHom e)

theorem laurentEval_single {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (c : k) :
    laurentEval k e (AddMonoidAlgebra.single a c) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (c, a) := by
  rw [laurentEval, AddMonoidAlgebra.lift_single, Algebra.smul_def]; rfl

noncomputable def laurentPolynomialEval (k : Type u) [Field k] [Algebra k K] {r : ℕ} {τ : Type} (e : Fin r → Kˣ) (x : τ → K) :
    MvPolynomial τ (AddMonoidAlgebra k (Fin r → ℤ)) →+* K := eval₂Hom (laurentEval k e).toRingHom x

theorem laurentPolynomialEval_injective {r : ℕ} {τ : Type} (e : Fin r → Kˣ) (x : τ → K)
    (h : LinearIndependent k (fun t : (Fin r → ℤ) × (τ →₀ ℕ) =>
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e t.1 * t.2.prod fun i n => x i ^ n)) :
    Function.Injective (laurentPolynomialEval k e x) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hne (support_eq_empty.1 h))
  have hcm : coeff m p ≠ 0 := mem_support_iff.1 hm
  obtain ⟨a, ha⟩ : ∃ a, (coeff m p).coeff a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hcm (AddMonoidAlgebra.ext (Finsupp.ext hall))
  have e1 : ∑ t ∈ (p.support.biUnion fun m' => (coeff m' p).coeff.support) ×ˢ p.support,
      (coeff t.2 p).coeff t.1 • (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e t.1 * t.2.prod fun i n => x i ^ n) = 0 := by
    rw [Finset.sum_product_right, ← hp, laurentPolynomialEval, coe_eval₂Hom, eval₂_eq]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    have e2 : (laurentEval k e).toRingHom (coeff m' p) =
        ∑ a' ∈ (p.support.biUnion fun m' => (coeff m' p).coeff.support),
          (coeff m' p).coeff a' • Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a' := by
      show laurentEval k e (coeff m' p) = _
      rw [laurentEval, AddMonoidAlgebra.lift_apply, Finsupp.sum]
      exact Finset.sum_subset
        (Finset.subset_biUnion_of_mem (fun m' => (coeff m' p).coeff.support) hm')
        (fun a' _ ha' => by rw [Finsupp.notMem_support_iff.1 ha', zero_smul])
    rw [e2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [smul_mul_assoc]; rfl
  exact ha (linearIndependent_iff'.1 h _ (fun t => (coeff t.2 p).coeff t.1) e1 (a, m)
    (Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨m, hm, Finsupp.mem_support_iff.2 ha⟩, hm⟩))

variable [Algebra O K] [IsScalarTower O k K]

noncomputable def extendedModelToField (k : Type u) [Field k] [Algebra O k] [Algebra k K] [IsScalarTower O k K] (ϖ : O) {r c d : ℕ}
    (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c d ϖ →ₐ[O] K :=
  { (laurentPolynomialEval k e (Sum.elim y W)).comp (MvPolynomial.map (modelToLaurent k r ϖ).toRingHom) with
    commutes' := fun a => by
      show laurentPolynomialEval k e (Sum.elim y W) (MvPolynomial.map (modelToLaurent k r ϖ).toRingHom
        (algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c d ϖ) a)) = _
      rw [MvPolynomial.algebraMap_apply, map_C, laurentPolynomialEval, eval₂Hom_C]
      show laurentEval k e (modelToLaurent k r ϖ (algebraMap O _ a)) = _
      rw [AlgHom.commutes]
      show laurentEval k e (AddMonoidAlgebra.single 0 (algebraMap O k a)) = _
      rw [laurentEval_single, IsScalarTower.algebraMap_apply O k K]
      simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm] }

theorem extendedModelToField_C_mk (ϖ : O) {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)
    (F : MvPolynomial (Fin (r + 1)) O) :
    extendedModelToField k ϖ e y W (C (Ideal.Quotient.mk _ F)) = laurentEval k e (mvPolynomialToLaurent k r ϖ F) := by
  show laurentPolynomialEval k e (Sum.elim y W) (MvPolynomial.map (modelToLaurent k r ϖ).toRingHom (C (Ideal.Quotient.mk _ F))) = _
  rw [map_C, laurentPolynomialEval, eval₂Hom_C]; rfl

theorem extendedModelToField_X (ϖ : O) {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (i : Fin c ⊕ Fin d) :
    extendedModelToField k ϖ e y W (X i) = Sum.elim y W i := by
  show laurentPolynomialEval k e (Sum.elim y W) (MvPolynomial.map (modelToLaurent k r ϖ).toRingHom (X i)) = _
  rw [map_X, laurentPolynomialEval, eval₂Hom_X']

theorem extendedModelToField_injective (hO : Function.Injective (algebraMap O k)) (ϖ : O) (hϖ : ϖ ≠ 0) {r c d : ℕ}
    (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)
    (h : LinearIndependent k (fun t : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) =>
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n)) :
    Function.Injective (extendedModelToField k ϖ e y W) :=
  (laurentPolynomialEval_injective e _ h).comp (MvPolynomial.map_injective _ (modelToLaurent_injective hO r ϖ hϖ))

end Desingularization.SemistableReduction.LevelIdeals.LaurentModelEmbedding
