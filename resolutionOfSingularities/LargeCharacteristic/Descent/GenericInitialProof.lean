import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Descent.GenericInitialCharpoly
import LargeCharacteristic.Foundations.FiniteAlgebraDVR
import LargeCharacteristic.Descent.Completion
import LargeCharacteristic.LocalInvariant.AdmissibleFacts

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

theorem genericInitialProof_liftU_coeff {κ : Type*} [Field κ] (e f : ℕ) (g : MvPowerSeries (Fin f) κ)
    (b : Fin e →₀ ℕ) (n : Fin f →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr n)
      (genericInitialLiftU κ e f g) = if b = 0 then MvPowerSeries.coeff n g else 0 := by
  classical
  unfold genericInitialLiftU
  rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.coeff_subst
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun t =>
      MvPowerSeries.constantCoeff_X (R := κ) (Sum.inr t))]
  have hmono : ∀ d : Fin f →₀ ℕ, (d.prod fun s k =>
      (MvPowerSeries.X (Sum.inr s) : MvPowerSeries (Fin e ⊕ Fin f) κ) ^ k) =
      MvPowerSeries.monomial (Finsupp.mapDomain Sum.inr d) 1 := by
    intro d
    induction d using Finsupp.induction with
    | zero => simp
    | single_add a m d ha hm ih =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      have h1 : ((Finsupp.single a m).prod fun s k =>
          (MvPowerSeries.X (Sum.inr s) : MvPowerSeries (Fin e ⊕ Fin f) κ) ^ k) =
          MvPowerSeries.X (Sum.inr a) ^ m :=
        Finsupp.prod_single_index (pow_zero _)
      erw [h1, ih]
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul,
        Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  simp only [hmono, MvPowerSeries.coeff_monomial]
  split_ifs with hb
  · subst hb
    rw [finsum_eq_single _ n]
    · simp
    · intro d hd
      rw [if_neg]
      · simp
      · intro h
        apply hd
        simp only [Finsupp.mapDomain_zero, zero_add] at h
        exact (Finsupp.mapDomain_injective Sum.inr_injective h).symm
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [if_neg]
    · simp
    · intro h
      apply hb
      ext j
      have := congrArg (fun c : Fin e ⊕ Fin f →₀ ℕ => c (Sum.inl j)) h
      simpa [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range] using this

theorem genericInitialProof_mapDomain_sum_apply_inl {e f : ℕ} (b : Fin e →₀ ℕ) (m : Fin f →₀ ℕ) (j : Fin e) :
    (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m : Fin e ⊕ Fin f →₀ ℕ) (Sum.inl j) =
      b j := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
    Finsupp.mapDomain_of_notMem_range]
  · simp
  · simp

theorem genericInitialProof_mapDomain_sum_apply_inr {e f : ℕ} (b : Fin e →₀ ℕ) (m : Fin f →₀ ℕ) (t : Fin f) :
    (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m : Fin e ⊕ Fin f →₀ ℕ) (Sum.inr t) =
      m t := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
    Finsupp.mapDomain_of_notMem_range]
  · simp
  · simp

theorem genericInitialProof_evalLift_coeff {K : Type*} [Field K] {e f : ℕ}
    (Q : MvPolynomial (Fin e) (MvPowerSeries (Fin f) K)) (b : Fin e →₀ ℕ) (m : Fin f →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m)
      (MvPolynomial.eval₂ (genericInitialLiftU K e f).toRingHom
        (fun j => MvPowerSeries.X (Sum.inl j)) Q) = MvPowerSeries.coeff m (Q.coeff b) := by
  classical
  induction Q using MvPolynomial.induction_on generalizing b with
  | C a =>
    rw [MvPolynomial.eval₂_C, MvPolynomial.coeff_C]
    erw [genericInitialProof_liftU_coeff]
    by_cases hb : b = 0
    · simp [hb]
    · rw [if_neg hb, if_neg (Ne.symm hb), map_zero]
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, map_add, hp, hq, MvPolynomial.coeff_add_apply, map_add]
  | mul_X p j ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.coeff_mul_X',
      MvPowerSeries.X, MvPowerSeries.coeff_mul_monomial]
    have hle : Finsupp.single (Sum.inl j) 1 ≤
        Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain (Sum.inr : Fin f → Fin e ⊕ Fin f) m ↔
        j ∈ b.support := by
      rw [Finsupp.single_le_iff, genericInitialProof_mapDomain_sum_apply_inl, Finsupp.mem_support_iff]
      omega
    by_cases hj : j ∈ b.support
    · rw [if_pos (hle.mpr hj), if_pos hj, mul_one]
      have hsub : Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m -
          Finsupp.single (Sum.inl j) 1 =
          Finsupp.mapDomain Sum.inl (b - Finsupp.single j 1) + Finsupp.mapDomain Sum.inr m := by
        ext (s | t)
        · rw [Finsupp.tsub_apply, genericInitialProof_mapDomain_sum_apply_inl, genericInitialProof_mapDomain_sum_apply_inl,
            Finsupp.tsub_apply]
          by_cases hs : s = j
          · subst hs; simp
          · simp [Finsupp.single_apply, Ne.symm hs, hs]
        · rw [Finsupp.tsub_apply, genericInitialProof_mapDomain_sum_apply_inr, genericInitialProof_mapDomain_sum_apply_inr]
          simp
      rw [hsub, ih]
    · rw [if_neg (fun h => hj (hle.mp h)), if_neg hj, map_zero]

theorem genericInitialProof_decompose {e f : ℕ} (c : Fin e ⊕ Fin f →₀ ℕ) :
    ∃ (b : Fin e →₀ ℕ) (m : Fin f →₀ ℕ), c = Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m :=
  ⟨c.comapDomain Sum.inl Sum.inl_injective.injOn, c.comapDomain Sum.inr Sum.inr_injective.injOn, by
    ext (j | t)
    · rw [genericInitialProof_mapDomain_sum_apply_inl, Finsupp.comapDomain_apply]
    · rw [genericInitialProof_mapDomain_sum_apply_inr, Finsupp.comapDomain_apply]⟩

theorem genericInitialProof_weightedReesWt_sum {e f : ℕ} (n : Fin e → ℕ) (b : Fin e →₀ ℕ) (m : Fin f →₀ ℕ) :
    weightedReesWt n (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m) =
      b.sum fun s k => k * n s := by
  rw [weightedReesWt_add]
  unfold weightedReesWt
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp

theorem genericInitialProof_exists_eps {K : Type*} [Field K] (e f : ℕ) (n : Fin e → ℕ) (hn : ∀ j, 0 < n j) :
    ∃ ε : (weightedReesRing K (Fin f) n ⧸ Ideal.span {weightedReesT K (Fin f) n}) →+*
        MvPowerSeries (Fin e ⊕ Fin f) K,
      (∀ j, ε (Ideal.Quotient.mk _ (weightedReesY K (Fin f) n j)) = MvPowerSeries.X (Sum.inl j)) ∧
      ∀ (i : ℕ) (g : MvPowerSeries (Fin e ⊕ Fin f) K) (x : weightedReesRing K (Fin f) n),
        (x : LaurentPolynomial (MvPowerSeries (Fin e ⊕ Fin f) K)) =
          LaurentPolynomial.C g * LaurentPolynomial.T (-(i : ℤ)) →
        ε (Ideal.Quotient.mk _ x) =
          fun c => if weightedReesWt n c = i then MvPowerSeries.coeff c g else 0 := by
  classical
  obtain ⟨φT, hY, hcoef⟩ := weightedRees_quotient_T_equiv (κ := K) (υ := Fin f) (e := n) hn
  refine ⟨(MvPolynomial.eval₂Hom (genericInitialLiftU K e f).toRingHom
    (fun j => MvPowerSeries.X (Sum.inl j))).comp φT.toRingHom, fun j => ?_, fun i g x hx => ?_⟩
  · simp [hY]
  · ext c
    obtain ⟨b, m, rfl⟩ := genericInitialProof_decompose c
    rw [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom]
    erw [genericInitialProof_evalLift_coeff]
    rw [show φT.toRingHom (Ideal.Quotient.mk _ x) = φT (Ideal.Quotient.mk _ x) from rfl]
    change MvPowerSeries.coeff m (MvPolynomial.coeff b (φT (Ideal.Quotient.mk _ x))) =
      if weightedReesWt n (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m) = i then
        MvPowerSeries.coeff (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m) g else 0
    rw [genericInitialProof_weightedReesWt_sum]
    by_cases h : (b.sum fun s k => k * n s) = i
    · have hq : MvPolynomial.coeff b (φT (Ideal.Quotient.mk _ x)) =
          (fun n' => MvPowerSeries.coeff (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr n') g :
            MvPowerSeries (Fin f) K) := by
        rw [hcoef i g x hx b, if_pos h]
      rw [hq, if_pos h]
      rfl
    · have hq : MvPolynomial.coeff b (φT (Ideal.Quotient.mk _ x)) = 0 := by
        rw [hcoef i g x hx b, if_neg h]
        rfl
      rw [hq, if_neg h, map_zero]

theorem genericInitialProof_weightedReesWt_eq_zero_iff {e : ℕ} (n : Fin e → ℕ) (hn : ∀ j, 0 < n j)
    (b : Fin e →₀ ℕ) : (b.sum fun s k => k * n s) = 0 ↔ b = 0 := by
  constructor
  · intro h
    ext j
    by_contra hj
    have hle : b j * n j ≤ b.sum fun s k => k * n s := by
      classical
      rw [Finsupp.sum]
      exact Finset.single_le_sum (f := fun s => b s * n s) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hj)
    have : 0 < b j * n j := Nat.mul_pos (Nat.pos_of_ne_zero hj) (hn j)
    simp at hj
    omega
  · rintro rfl
    simp

theorem genericInitialProof_eps_liftU {K : Type*} [Field K] {e f : ℕ} (n : Fin e → ℕ) (hn : ∀ j, 0 < n j)
    (q : MvPowerSeries (Fin f) K) :
    (fun c => if weightedReesWt n c = 0 then MvPowerSeries.coeff c (genericInitialLiftU K e f q)
      else 0 : MvPowerSeries (Fin e ⊕ Fin f) K) = genericInitialLiftU K e f q := by
  ext c
  obtain ⟨b, m, rfl⟩ := genericInitialProof_decompose c
  change (if weightedReesWt n (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m) = 0 then
      MvPowerSeries.coeff (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m)
        (genericInitialLiftU K e f q) else 0) =
    MvPowerSeries.coeff (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m)
      (genericInitialLiftU K e f q)
  rw [genericInitialProof_weightedReesWt_sum]
  by_cases hb : b = 0
  · rw [if_pos ((genericInitialProof_weightedReesWt_eq_zero_iff n hn b).mpr hb)]
  · rw [if_neg (fun h => hb ((genericInitialProof_weightedReesWt_eq_zero_iff n hn b).mp h)), genericInitialProof_liftU_coeff, if_neg hb]

theorem genericInitialProof_prod_X_pow_eq_monomial {K : Type*} [Field K] {σ : Type*} [Fintype σ] (c : σ →₀ ℕ) :
    (∏ s, (MvPowerSeries.X s : MvPowerSeries σ K) ^ c s) = MvPowerSeries.monomial c 1 := by
  classical
  have h1 : (∏ s, (MvPowerSeries.X s : MvPowerSeries σ K) ^ c s) =
      ((∏ s, (MvPolynomial.X s : MvPolynomial σ K) ^ c s : MvPolynomial σ K) : MvPowerSeries σ K) := by
    rw [show ((∏ s, (MvPolynomial.X s : MvPolynomial σ K) ^ c s : MvPolynomial σ K) :
        MvPowerSeries σ K) = MvPolynomial.coeToMvPowerSeries.ringHom
          (∏ s, (MvPolynomial.X s : MvPolynomial σ K) ^ c s) from rfl, map_prod]
    simp [MvPolynomial.coe_X]
  rw [h1, ← Finsupp.prod_fintype c (fun s k => (MvPolynomial.X s : MvPolynomial σ K) ^ k)
    (fun _ => pow_zero _), ← one_mul (c.prod fun s k => (MvPolynomial.X s : MvPolynomial σ K) ^ k),
    ← map_one (MvPolynomial.C (σ := σ) (R := K)), ← MvPolynomial.monomial_eq,
    MvPolynomial.coe_monomial]

theorem genericInitialProof_exponentWeight_vertexWeightZero {e f : ℕ} (n : Fin e → ℕ) (N : ℕ) (b : Fin e →₀ ℕ)
    (m : Fin f →₀ ℕ) :
    exponentWeight (vertexWeightZero (f := f) n N)
        (Finsupp.mapDomain Sum.inl b + Finsupp.mapDomain Sum.inr m) =
      ((b.sum fun s k => k * n s : ℕ) : ℝ) / N := by
  unfold exponentWeight
  rw [Fintype.sum_sum_type]
  simp only [genericInitialProof_mapDomain_sum_apply_inl, genericInitialProof_mapDomain_sum_apply_inr, vertexWeightZero, Sum.elim_inl,
    Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem genericInitialProof_mem_span_of_mem_centreIdeal {K : Type*} [Field K] {e f : ℕ} (n : Fin e → ℕ) (N : ℕ)
    (hN : 0 < N) (l : ℕ) (a : MvPowerSeries (Fin e ⊕ Fin f) K)
    (ha : a ∈ (Centre.standard (vertexWeightZero (f := f) n N)
      (vertexWeightZero_nonneg n N)).ideal (l : ℝ)) :
    a ∈ Ideal.span {g | ∃ b : Fin e →₀ ℕ, (N * l : ℕ) ≤ (b.sum fun s k => k * n s) ∧
      g = MvPowerSeries.monomial (Finsupp.mapDomain Sum.inl b) 1} := by
  unfold Centre.ideal at ha
  refine (Ideal.span_le.mpr ?_) ha
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨b, m, rfl⟩ := genericInitialProof_decompose c
  simp only [Centre.standard, familyMonomial] at hc ⊢
  rw [genericInitialProof_prod_X_pow_eq_monomial, ← one_mul (1 : K), ← MvPowerSeries.monomial_mul_monomial]
  apply Ideal.mul_mem_right
  apply Ideal.subset_span
  refine ⟨b, ?_, by rw [one_mul]⟩
  rw [genericInitialProof_exponentWeight_vertexWeightZero] at hc
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hNr] at hc
  have : ((N * l : ℕ) : ℝ) ≤ ((b.sum fun s k => k * n s : ℕ) : ℝ) := by
    rw [Nat.cast_mul, mul_comm]
    exact hc
  exact_mod_cast this

theorem genericInitialProof_mem_rees {K : Type*} [Field K] {e f : ℕ} (n : Fin e → ℕ) (N : ℕ) (hN : 0 < N) (l : ℕ)
    (a : MvPowerSeries (Fin e ⊕ Fin f) K)
    (ha : a ∈ (Centre.standard (vertexWeightZero (f := f) n N)
      (vertexWeightZero_nonneg n N)).ideal (l : ℝ)) :
    LaurentPolynomial.C a * LaurentPolynomial.T (-((N * l : ℕ) : ℤ)) ∈ weightedReesRing K (Fin f) n := by
  classical
  rw [mem_weightedReesRing_iff]
  intro k
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hk
  · subst hk
    refine Ideal.span_mono ?_ (genericInitialProof_mem_span_of_mem_centreIdeal n N hN l a ha)
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨b, ?_, rfl⟩
    simp only [neg_neg]
    exact_mod_cast hb
  · exact zero_mem _

theorem genericInitialProof_coeff_comp_C_mul_X {S : Type*} [CommRing S] (p : Polynomial S) (c : S) (m : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff m = p.coeff m * c ^ m := by
  classical
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp_rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro k _ hk
    rw [if_neg (Ne.symm hk)]
  · intro hm
    rw [Polynomial.notMem_support_iff] at hm
    simp [hm]

theorem genericInitialProof_poly_of_scaled {S V : Type*} [CommRing S] [IsDomain S] [CommRing V] (t : S) (ht : t ≠ 0)
    (N μ : ℕ) (g0 : Polynomial V) (ι : V →+* S) (hg : (g0.map ι).natDegree ≤ μ) (r : ℕ → S)
    (hr : ∀ m, m ≤ μ → r m * t ^ (N * (μ - m)) = ι (g0.coeff m)) (hr0 : ∀ m, ¬ m ≤ μ → r m = 0)
    {χ : Polynomial (FractionRing S)}
    (hχ : Polynomial.C (algebraMap S (FractionRing S) t ^ (N * μ)) * χ =
      (g0.map ((algebraMap S (FractionRing S)).comp ι)).comp
        (Polynomial.C (algebraMap S (FractionRing S) t ^ N) * Polynomial.X)) :
    (∑ m ∈ Finset.range (μ + 1), Polynomial.monomial m (r m)).map (algebraMap S (FractionRing S)) = χ := by
  classical
  set g := g0.map ι with hgdef
  have hr' : ∀ m, m ≤ μ → r m * t ^ (N * (μ - m)) = g.coeff m := fun m hm => by
    rw [hgdef, Polynomial.coeff_map]; exact hr m hm
  rw [← Polynomial.map_map, ← hgdef] at hχ
  clear_value g
  clear hr
  have hr := hr'
  have hTne : algebraMap S (FractionRing S) t ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective S (FractionRing S))]
    exact ht
  have hCne : (Polynomial.C (algebraMap S (FractionRing S) t ^ (N * μ))) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero]
    exact pow_ne_zero _ hTne
  apply mul_left_cancel₀ hCne
  rw [hχ]
  ext m
  rw [Polynomial.coeff_C_mul, genericInitialProof_coeff_comp_C_mul_X, Polynomial.coeff_map, Polynomial.coeff_map,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_eq_single m (fun k _ hk => if_neg hk) (fun hm => by
    rw [Finset.mem_range, not_lt] at hm
    rw [if_pos rfl, hr0 m (by omega)]), if_pos rfl]
  by_cases hm : m ≤ μ
  · rw [← hr m hm, map_mul, map_pow, ← pow_mul,
      show N * μ = N * (μ - m) + N * m by rw [← Nat.mul_add, Nat.sub_add_cancel hm], pow_add]
    ring
  · have h0 : g.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hr0 m hm, h0]

theorem genericInitialProof_initialSystem_coeff {σ ι K : Type*} [Fintype σ] [Field K]
    (F : MonicSystem (MvPowerSeries σ K) ι) (w : σ → ℝ) (i : ι) (m : ℕ) :
    ((F.initialSystem w).f i).coeff m =
      if m = F.deg then 1 else if m < F.deg then MonicSystem.weightedPart w ((F.deg : ℝ) - m) ((F.f i).coeff m)
        else 0 := by
  classical
  simp only [MonicSystem.initialSystem, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases h1 : m = F.deg
  · subst h1
    rw [if_pos rfl, if_pos rfl, Finset.sum_eq_zero]
    · simp
    · intro k _
      rw [if_neg (by omega)]
  · rw [if_neg h1, if_neg h1, zero_add]
    by_cases h2 : m < F.deg
    · rw [if_pos h2, Finset.sum_eq_single (⟨m, h2⟩ : Fin F.deg)]
      · simp
      · intro k _ hk
        rw [if_neg]
        intro h
        apply hk
        ext
        exact h.symm
      · simp
    · rw [if_neg h2, Finset.sum_eq_zero]
      intro k _
      rw [if_neg]
      omega

theorem genericInitialProof_weightedPart_eq {K : Type*} [Field K] {e f : ℕ} (n : Fin e → ℕ) (N : ℕ) (hN : 0 < N)
    (μ m : ℕ) (hm : m < μ) (g : MvPowerSeries (Fin e ⊕ Fin f) K) :
    MonicSystem.weightedPart (vertexWeightZero (f := f) n N) ((μ : ℝ) - m) g =
      fun c => if weightedReesWt n c = N * (μ - m) then MvPowerSeries.coeff c g else 0 := by
  funext c
  obtain ⟨b, m', rfl⟩ := genericInitialProof_decompose c
  unfold MonicSystem.weightedPart
  rw [genericInitialProof_exponentWeight_vertexWeightZero, genericInitialProof_weightedReesWt_sum]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have : ((b.sum fun s k => k * n s : ℕ) : ℝ) / N = (μ : ℝ) - m ↔
      (b.sum fun s k => k * n s) = N * (μ - m) := by
    rw [div_eq_iff hNr.ne']
    constructor
    · intro h
      have : ((b.sum fun s k => k * n s : ℕ) : ℝ) = ((N * (μ - m) : ℕ) : ℝ) := by
        rw [h]; push_cast [Nat.cast_sub hm.le]; ring
      exact_mod_cast this
    · intro h
      rw [h]
      push_cast [Nat.cast_sub hm.le]
      ring
  by_cases h : (b.sum fun s k => k * n s) = N * (μ - m)
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

namespace GenericData

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B] (D : GenericData B)

theorem genericInitialSystem_proof (hB : Algebra.FiniteType k B) [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) {ι : Type u} {b : ι → D.A} (hb : IsPBasis p b)
    (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z) (hzE : EFTLocal k d (Localization.AtPrime z)) {f : ℕ} (a : Fin f → Localization.AtPrime z)
    (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z))
    (hφ : IsProjection (Completion (Localization.AtPrime z)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.Y j)))
    (hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z)) (a t))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i))))
    (sys : MonicSystem (MvPowerSeries (Fin D.e ⊕ Fin f)
      (ResidueField (Completion (Localization.AtPrime z)))) (Fin D.m))
    (hchar : IsCharacteristicSystem (Completion (Localization.AtPrime z)) φ (fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i))) sys)
    (hadm : sys.Admissible 0 (Centre.standard (vertexWeightZero D.n D.N)
      (vertexWeightZero_nonneg D.n D.N)))
    (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F)
    (α : D.A →+* MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z))))
    (hα : ∀ b : B, φ (genericInitialLiftU _ D.e f (α (Ideal.Quotient.mk D.P b))) -
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) b) ∈
      D.P.map ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
        (algebraMap B (Localization.AtPrime z)))) :
    F.deg = sys.deg ∧ ∀ i, (F.f i).map (MvPolynomial.eval₂Hom
      ((genericInitialLiftU _ D.e f).toRingHom.comp α)
      fun j => (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin D.e ⊕ Fin f) _)) =
        (sys.initialSystem (vertexWeightZero D.n D.N)).f i  := by
  classical
  have hD := isClassDD_completion p hzE
  have htf := LocalInvariant.admissibleFacts_isTorsionFreeVia hD hφ
  letI algRE := (vertexRToE (fun i => algebraMap B (Localization.AtPrime z) (D.x i))
    (fun j => algebraMap B (Localization.AtPrime z) (D.Y j)) D.N D.n φ hY).toAlgebra
  have hfinE := vertexRees_finite (fun i => algebraMap B (Localization.AtPrime z) (D.x i))
    (fun j => algebraMap B (Localization.AtPrime z) (D.Y j)) a D.N D.n φ hφ htf hY hu hsurj sys
    hchar hadm D.N_pos D.n_pos
  obtain ⟨hrE, hcE⟩ := vertexRees_rank_charpoly (fun i => algebraMap B (Localization.AtPrime z) (D.x i))
    (fun j => algebraMap B (Localization.AtPrime z) (D.Y j)) a D.N D.n φ hφ htf hY hu hsurj sys
    hchar hadm D.N_pos D.n_pos
  obtain ⟨hω, hfinT, hrT, hcT⟩ := D.initial_charpoly_mod_T hB hP hb z hz hzE a φ hφ hY hu hsurj sys
    hchar hadm hfin α hα
  obtain ⟨ε, hεY, hεmk⟩ := genericInitialProof_exists_eps (K := ResidueField (Completion (Localization.AtPrime z)))
    D.e f D.n D.n_pos
  have hεω : ∀ q, ε (D.initialOmega z α q) = MvPolynomial.eval₂Hom
      ((genericInitialLiftU _ D.e f).toRingHom.comp α) (fun j => MvPowerSeries.X (Sum.inl j)) q := by
    intro q
    suffices h : ε.comp (D.initialOmega z α) = MvPolynomial.eval₂Hom
        ((genericInitialLiftU _ D.e f).toRingHom.comp α) (fun j => MvPowerSeries.X (Sum.inl j)) from
      RingHom.congr_fun h q
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, initialOmega, MvPolynomial.eval₂Hom_C]
      rw [hεmk 0 (genericInitialLiftU _ D.e f (α c)) _ (by simp)]
      exact genericInitialProof_eps_liftU D.n D.n_pos (α c)
    · intro j
      simp [initialOmega, hεY]
  haveI : IsNoetherianRing (weightedReesRing (ResidueField (Completion (Localization.AtPrime z)))
      (Fin f) D.n) :=
    weightedReesRing_isNoetherianRing (κ := ResidueField (Completion (Localization.AtPrime z)))
      (υ := Fin f) (e := D.n)
  haveI := weightedReesT_span_isPrime (κ := ResidueField (Completion (Localization.AtPrime z)))
      (υ := Fin f) (e := D.n) D.n_pos
  haveI := hfinE
  have hT0 : weightedReesT (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n ≠ 0 := by
    intro h
    have h1 := congrArg Subtype.val h
    exact (LaurentPolynomial.isUnit_T 1).ne_zero h1
  have hE : ∀ x : vertexAlgebraE (fun i => algebraMap B (Localization.AtPrime z) (D.x i))
      (fun j => algebraMap B (Localization.AtPrime z) (D.Y j)) D.N D.n,
      weightedReesT (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n • x = 0 →
        x = 0 := by
    intro x hx
    have hcoe : ((weightedReesT (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n • x :
        vertexAlgebraE (fun i => algebraMap B (Localization.AtPrime z) (D.x i))
          (fun j => algebraMap B (Localization.AtPrime z) (D.Y j)) D.N D.n) :
          Laurent (Completion (Localization.AtPrime z)) 1) =
        AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 * (x : Laurent (Completion (Localization.AtPrime z)) 1) := by
      rw [Algebra.smul_def, Subalgebra.coe_mul]
      congr 1
      change vertexReesMap φ (AddMonoidAlgebra.single 1 1) = _
      rw [vertexReesMap_single, map_one]
    have hunit : IsUnit (AddMonoidAlgebra.single (fun _ : Fin 1 => (1 : ℤ))
        (1 : Completion (Localization.AtPrime z))) := by
      refine ⟨⟨AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1, AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) 1,
        ?_, ?_⟩, rfl⟩
      · rw [AddMonoidAlgebra.single_mul_single, one_mul]
        convert AddMonoidAlgebra.one_def.symm using 2
        funext j
        simp
      · rw [AddMonoidAlgebra.single_mul_single, one_mul]
        convert AddMonoidAlgebra.one_def.symm using 2
        funext j
        simp
    apply Subtype.ext
    have h2 := congrArg Subtype.val hx
    rw [hcoe] at h2
    exact (hunit.mul_right_eq_zero).mp h2
  have hdeg : F.deg = sys.deg := by
    rw [hF.1, ← hrT, genericRank_quotient_span_singleton hT0 hE, hrE]
  refine ⟨hdeg, fun i => ?_⟩
  have hμ : sys.deg = sys.deg := rfl
  have hmon : (sys.f i).coeff sys.deg = 1 := by
    rw [← sys.natDegree_eq i]
    exact (sys.monic i).leadingCoeff
  have hmem : ∀ m, m ≤ sys.deg →
      LaurentPolynomial.C ((sys.f i).coeff m) *
        LaurentPolynomial.T (-((D.N * (sys.deg - m) : ℕ) : ℤ)) ∈
      weightedReesRing (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n := by
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with h | h
    · rw [h, hmon, Nat.sub_self, mul_zero]
      simp only [Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero, mul_one, map_one]
      exact one_mem _
    · apply genericInitialProof_mem_rees D.n D.N D.N_pos (sys.deg - m)
      have h1 := hadm.2 i (sys.deg - m) (by omega) (by omega)
      rw [show sys.deg - (sys.deg - m) = m by omega] at h1
      simpa [Polynomial.taylor_zero] using h1
  let r : ℕ → weightedReesRing (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n := fun m => if h : m ≤ sys.deg then ⟨_, hmem m h⟩ else 0
  have hr0 : ∀ m, ¬ m ≤ sys.deg → r m = 0 := fun m hm => by simp only [r, dif_neg hm]
  have hrT : ∀ m, m ≤ sys.deg → r m * weightedReesT (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n ^ (D.N * (sys.deg - m)) =
      algebraMap (MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z)))) (weightedReesRing (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n) ((sys.f i).coeff m) := by
    intro m hm
    apply Subtype.ext
    simp only [r, dif_pos hm, Subalgebra.coe_mul, SubmonoidClass.coe_pow, Subalgebra.coe_algebraMap]
    change LaurentPolynomial.C _ * LaurentPolynomial.T _ * LaurentPolynomial.T 1 ^ _ = _
    rw [mul_assoc, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    rw [show (-((D.N * (sys.deg - m) : ℕ) : ℤ) + ((D.N * (sys.deg - m) : ℕ) : ℤ) * 1) = 0 by ring,
      LaurentPolynomial.T_zero, mul_one]
    rfl
  have hrv : ∀ m (hm : m ≤ sys.deg), ((r m : weightedReesRing (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n) : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))))) =
      LaurentPolynomial.C ((sys.f i).coeff m) *
        LaurentPolynomial.T (-((D.N * (sys.deg - m) : ℕ) : ℤ)) := fun m hm => by
    simp only [r, dif_pos hm]
  clear_value r
  have hP := genericInitialProof_poly_of_scaled _ hT0 D.N sys.deg (sys.f i) _
    ((Polynomial.natDegree_map_le).trans (sys.natDegree_eq i).le) r hrT hr0 (hcE i)
  haveI := hfinT
  have hDVR := genericCharpoly_quotient_span_singleton hT0 hE (vertexX _ _ D.N D.n i) _ hP
  have hC := hcT i (F.f i) (hF.2 i)
  have heq := Polynomial.map_injective _ (IsFractionRing.injective _ _) (hDVR.trans hC.symm)
  refine Polynomial.ext fun m => ?_
  rw [genericInitialProof_initialSystem_coeff, Polynomial.coeff_map, ← hεω]
  have hcm := congrArg (fun p => Polynomial.coeff p m) heq
  simp only [Polynomial.coeff_map] at hcm
  rw [← hcm]
  have hPm : (∑ k ∈ Finset.range (sys.deg + 1), Polynomial.monomial k (r k)).coeff m = r m := by
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_eq_single m (fun k _ hk => if_neg hk) (fun hm => by
      rw [Finset.mem_range, not_lt] at hm
      rw [if_pos rfl, hr0 m (by omega)]), if_pos rfl]
  rw [hPm]
  split_ifs with h1 h2
  · have hr1 : r m = 1 := by
      apply Subtype.ext
      rw [hrv m h1.le, h1, hmon, Nat.sub_self, mul_zero]
      simp
    exact (congrArg (fun y => ε (Ideal.Quotient.mk _ y)) hr1).trans
      ((congrArg ε (map_one _)).trans (map_one ε))
  · rw [hεmk (D.N * (sys.deg - m)) _ (r m) (hrv m h2.le),
      genericInitialProof_weightedPart_eq D.n D.N D.N_pos _ _ h2]
  · exact (congrArg (fun y => ε (Ideal.Quotient.mk _ y)) (hr0 m (by omega))).trans
      ((congrArg ε (map_zero _)).trans (map_zero ε))

end GenericData

end Descent

end LargeCharacteristic

end
