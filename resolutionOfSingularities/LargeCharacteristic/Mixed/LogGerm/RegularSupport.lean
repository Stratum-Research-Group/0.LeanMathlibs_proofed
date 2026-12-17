import LargeCharacteristic.Mixed.LogGerm.Optimal
import LargeCharacteristic.Mixed.LogGerm.ConeZero
import LargeCharacteristic.Mixed.RegularMonomial
import LargeCharacteristic.Foundations.Cohen

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

private theorem logRegularSupport_prod_pow_mem {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    (β : Fin n → ℕ) : ∏ i, z i ^ β i ∈ Ideal.span (Set.range z) ^ (∑ i, β i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _

private theorem logRegularSupport_single_mem {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    (w : Fin n → ℝ) (j : Fin n) : z j ∈ regularMonomialIdeal z w (w j) := by
  refine Ideal.subset_span ⟨Pi.single j 1, ?_, ?_⟩
  · simp [Pi.single_apply]
  · simp [Pi.single_apply]

private theorem logRegularSupport_anti {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    (w : Fin n → ℝ) {a b : ℝ} (hab : a ≤ b) :
    regularMonomialIdeal z w b ≤ regularMonomialIdeal z w a :=
  Ideal.span_mono fun _ ⟨β, hβ, hg⟩ => ⟨β, hab.trans hβ, hg⟩

private theorem logRegularSupport_exists_val {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ}
    (z : Fin n → R) (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ v : RealValuation R, (∀ (a : ℝ) (g : R),
        g ∈ regularMonomialIdeal z w a ↔ ((a : ℝ) : WithTop ℝ) ≤ v g) ∧
      v.supp = ⊥ ∧ ∀ g, (0 : WithTop ℝ) ≤ v g := by
  obtain ⟨v, hv⟩ := regularMonomial_exists_valuation z hz hdim w hw
  refine ⟨v, hv, ?_, fun g => ?_⟩
  · set W : ℝ := ∑ i, w i + 1 with hW
    have hsum : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => (hw i).le
    have hWpos : 0 < W := by linarith
    have hwW : ∀ i, w i ≤ W := fun i => by
      have := Finset.single_le_sum (f := w) (fun j _ => (hw j).le) (Finset.mem_univ i)
      linarith
    have hle : ∀ k : ℕ, regularMonomialIdeal z w ((k : ℝ) * W) ≤ maximalIdeal R ^ k := by
      intro k
      rw [regularMonomialIdeal, Ideal.span_le]
      rintro _ ⟨β, hβ, rfl⟩
      have h1 : ∑ i, (β i : ℝ) * w i ≤ (∑ i, (β i : ℝ)) * W := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hwW i) (Nat.cast_nonneg _)
      have h3 : (k : ℝ) ≤ ∑ i, (β i : ℝ) := le_of_mul_le_mul_right (hβ.trans h1) hWpos
      have hk : k ≤ ∑ i, β i := by exact_mod_cast h3
      rw [← hz]
      exact Ideal.pow_le_pow_right hk (logRegularSupport_prod_pow_mem z β)
    rw [eq_bot_iff]
    intro g hg
    rw [AddValuation.mem_supp_iff] at hg
    have hmem : g ∈ ⨅ k : ℕ, maximalIdeal R ^ k := by
      rw [Submodule.mem_iInf]
      intro k
      exact hle k ((hv _ g).mpr (by rw [hg]; exact le_top))
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at hmem
    exact hmem
  · have h1 : g ∈ regularMonomialIdeal z w 0 := by
      have htop : regularMonomialIdeal z w 0 = ⊤ :=
        (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨0, by simp, by simp⟩)
      rw [htop]
      exact Submodule.mem_top
    simpa using (hv 0 g).mp h1

private theorem logRegularSupport_minimal_comap {D : Type*} [CommRing D] (P : Ideal D) [P.IsPrime]
    [IsDomain (Localization.AtPrime P)] :
    Ideal.comap (algebraMap D (Localization.AtPrime P)) ⊥ ∈ minimalPrimes D := by
  have hprime : (Ideal.comap (algebraMap D (Localization.AtPrime P)) ⊥).IsPrime :=
    Ideal.comap_isPrime _ _
  refine ⟨⟨hprime, bot_le⟩, fun q hq hle => ?_⟩
  have hqprime : q.IsPrime := hq.1
  have hqP : q ≤ P := by
    refine hle.trans ?_
    intro d hd
    by_contra hdP
    have hu : IsUnit (algebraMap D (Localization.AtPrime P) d) :=
      IsLocalization.map_units _ (⟨d, hdP⟩ : P.primeCompl)
    rw [Ideal.mem_comap, Ideal.mem_bot] at hd
    rw [hd] at hu
    exact not_isUnit_zero hu
  have hcm := IsLocalization.under_map_of_isPrime_disjoint P.primeCompl (Localization.AtPrime P)
    hqprime (Set.disjoint_left.2 fun d hd hdq => hd (hqP hdq))
  intro d hd
  rw [Ideal.mem_comap, Ideal.mem_bot] at hd
  have hd' : d ∈ (Ideal.map (algebraMap D (Localization.AtPrime P)) q).under D := by
    rw [Ideal.under, Ideal.mem_comap, hd]
    exact zero_mem _
  rwa [hcm] at hd'

private theorem logRegularSupport_level_apply {D : Type*} [CommRing D] (P : Ideal D) [P.IsPrime]
    [IsDomain (Localization.AtPrime P)] (v : RealValuation (Localization.AtPrime P))
    (hsupp : v.supp = ⊥) (hnn : ∀ g, (0 : WithTop ℝ) ≤ v g) {t : ℕ} (z : Fin t → D)
    (ω : Fin t → ℝ) (c : ℝ) {g : D} (hg : g ∈ valuativeLevel z ω c) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ((ω i * r : ℝ) : WithTop ℝ) ≤ v (algebraMap D (Localization.AtPrime P) (z i))) :
    ((c * r : ℝ) : WithTop ℝ) ≤ v (algebraMap D (Localization.AtPrime P) g) := by
  have hs : (v.comap (algebraMap D (Localization.AtPrime P))).supp ∈ minimalPrimes D := by
    have : (v.comap (algebraMap D (Localization.AtPrime P))).supp =
        Ideal.comap (algebraMap D (Localization.AtPrime P)) ⊥ := by
      ext d
      rw [AddValuation.mem_supp_iff, Ideal.mem_comap, ← hsupp, AddValuation.mem_supp_iff]
      rfl
    rw [this]
    exact logRegularSupport_minimal_comap P
  exact hg _ hs (fun h => hnn _) r hr hz

private theorem logRegularSupport_span_top_iff {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (z : Fin n → R) (hz : ∀ j, z j ∈ maximalIdeal R) :
    Submodule.span R (Set.range fun j => (⟨z j, hz j⟩ : maximalIdeal R)) = ⊤ ↔
      Ideal.span (Set.range z) = maximalIdeal R := by
  rw [← (Submodule.map_injective_of_injective
      (Submodule.injective_subtype (maximalIdeal R))).eq_iff,
    Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
  exact Iff.rfl

private theorem logRegularSupport_span_eq {R : Type*} [CommRing R] [IsRegularLocalRing R] {m' a : ℕ}
    (X : Fin m' → R) (Y : Fin a → R)
    (hspan : Ideal.span (Set.range X ∪ Set.range Y) = maximalIdeal R)
    (hint : ∀ v : RealValuation R, v.supp = ⊥ → (∀ g, (0 : WithTop ℝ) ≤ v g) → ∀ ρ : ℝ, 0 ≤ ρ →
      (∀ j, (ρ : WithTop ℝ) ≤ v (Y j)) → ∀ i, (ρ : WithTop ℝ) ≤ v (X i)) :
    Ideal.span (Set.range Y) = maximalIdeal R := by
  have hYm : ∀ j, Y j ∈ maximalIdeal R := fun j => hspan ▸ Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  rw [← logRegularSupport_span_top_iff Y hYm, ← CotangentSpace.span_image_eq_top_iff]
  by_contra hne
  obtain ⟨ℓ, hℓ0, hℓW⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have hsmul : ∀ (r : R) (v : CotangentSpace R), ℓ (r • v) = residue R r * ℓ v := by
    intro r v
    rw [← algebraMap_smul (ResidueField R) r v, LinearMap.map_smul, smul_eq_mul]
    rfl
  obtain ⟨n, z, hdim, hz⟩ := IsRegularLocalRing.exists_span_eq_maximalIdeal R
  have hzm : ∀ j, z j ∈ maximalIdeal R := fun j => hz ▸ Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0, ℓ ((maximalIdeal R).toCotangent ⟨z j0, hzm j0⟩) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hℓ0
    have htop : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent ''
        Set.range fun j => (⟨z j, hzm j⟩ : maximalIdeal R)) = ⊤ := by
      rw [CotangentSpace.span_image_eq_top_iff, logRegularSupport_span_top_iff z hzm]
      exact hz
    have hle : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent ''
        Set.range fun j => (⟨z j, hzm j⟩ : maximalIdeal R)) ≤ LinearMap.ker ℓ := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact hall j
    rw [htop, top_le_iff, LinearMap.ker_eq_top] at hle
    exact hle
  choose c hc using fun j => IsLocalRing.residue_surjective (R := R)
    (ℓ ((maximalIdeal R).toCotangent ⟨z j, hzm j⟩) /
      ℓ ((maximalIdeal R).toCotangent ⟨z j0, hzm j0⟩))
  let z' : Fin n → R := fun j => if j = j0 then z j0 else z j - c j * z j0
  have hz'm : ∀ j, z' j ∈ maximalIdeal R := by
    intro j
    by_cases hj : j = j0
    · simp only [z', if_pos hj]
      exact hzm j0
    · simp only [z', if_neg hj]
      exact sub_mem (hzm j) (Ideal.mul_mem_left _ _ (hzm j0))
  have hz' : Ideal.span (Set.range z') = maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hz'm j
    · rw [← hz, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = j0
      · rw [hj]
        exact Ideal.subset_span ⟨j0, by simp [z']⟩
      · have hzj : z j = z' j + c j * z' j0 := by simp [z', hj]
        rw [hzj]
        exact add_mem (Ideal.subset_span ⟨j, rfl⟩)
          (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j0, rfl⟩))
  have hz'0 : ∀ j, j ≠ j0 → ℓ ((maximalIdeal R).toCotangent ⟨z' j, hz'm j⟩) = 0 := by
    intro j hj
    have heq : (⟨z' j, hz'm j⟩ : maximalIdeal R) =
        ⟨z j, hzm j⟩ - c j • ⟨z j0, hzm j0⟩ := by
      apply Subtype.ext
      simp [z', hj, smul_eq_mul]
    rw [heq, map_sub, map_smul, map_sub, hsmul, hc j, div_mul_cancel₀ _ hj0, sub_self]
  have hz'j0 : ℓ ((maximalIdeal R).toCotangent ⟨z' j0, hz'm j0⟩) ≠ 0 := by
    have heq : (⟨z' j0, hz'm j0⟩ : maximalIdeal R) = ⟨z j0, hzm j0⟩ := by
      apply Subtype.ext
      simp [z']
    rw [heq]
    exact hj0
  let w' : Fin n → ℝ := fun j => if j = j0 then 1 else 2
  have hw' : ∀ j, 0 < w' j := by
    intro j
    by_cases hj : j = j0 <;> simp [w', hj]
  have hw'1 : ∀ j, 1 ≤ w' j := by
    intro j
    by_cases hj : j = j0 <;> simp [w', hj]
  obtain ⟨v, hv, hsupp, hnn⟩ := logRegularSupport_exists_val z' hz' hdim w' hw'
  have hm1 : ∀ y ∈ maximalIdeal R, ((1 : ℝ) : WithTop ℝ) ≤ v y := by
    intro y hy
    refine (hv 1 y).mp ?_
    rw [← hz'] at hy
    refine (Ideal.span_le.2 ?_) hy
    rintro _ ⟨j, rfl⟩
    exact logRegularSupport_anti z' w' (hw'1 j) (logRegularSupport_single_mem z' w' j)
  have hker : ∀ y (hy : y ∈ maximalIdeal R),
      ℓ ((maximalIdeal R).toCotangent ⟨y, hy⟩) = 0 → ((2 : ℝ) : WithTop ℝ) ≤ v y := by
    intro y hy hℓy
    have hy' : y ∈ Ideal.span (Set.range z') := hz' ▸ hy
    obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy'
    have hsum : (⟨y, hy⟩ : maximalIdeal R) = ∑ i, r i • (⟨z' i, hz'm i⟩ : maximalIdeal R) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, smul_eq_mul]
      exact hr.symm
    rw [hsum, map_sum, map_sum] at hℓy
    simp only [map_smul, hsmul] at hℓy
    rw [Finset.sum_eq_single j0 (fun i _ hi => by rw [hz'0 i hi, mul_zero])
      (fun h => absurd (Finset.mem_univ j0) h)] at hℓy
    have hr0 : r j0 ∈ maximalIdeal R := by
      rw [← residue_eq_zero_iff]
      exact (mul_eq_zero.1 hℓy).resolve_right hz'j0
    refine (hv 2 y).mp ?_
    rw [← hr]
    refine Ideal.sum_mem _ fun i _ => ?_
    by_cases hi : i = j0
    · rw [hi]
      refine (hv 2 _).mpr ?_
      calc ((2 : ℝ) : WithTop ℝ) = ((1 : ℝ) : WithTop ℝ) + ((1 : ℝ) : WithTop ℝ) := by
            rw [← WithTop.coe_add]; norm_num
        _ ≤ v (r j0) + v (z' j0) := add_le_add (hm1 _ hr0) (hm1 _ (hz'm j0))
        _ = v (r j0 * z' j0) := (v.map_mul _ _).symm
    · have h2 : w' i = 2 := by simp [w', hi]
      refine Ideal.mul_mem_left _ _ ?_
      have := logRegularSupport_single_mem z' w' i
      rwa [h2] at this
  have hY2 : ∀ j, ((2 : ℝ) : WithTop ℝ) ≤ v (Y j) := by
    intro j
    refine hker (Y j) (hYm j) ?_
    rw [← LinearMap.mem_ker]
    exact hℓW (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  have hX2 := hint v hsupp hnn 2 (by norm_num) hY2
  have hm2 : maximalIdeal R ≤ regularMonomialIdeal z' w' 2 := by
    rw [← hspan, Ideal.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact (hv 2 _).mpr (hX2 i)
    · exact (hv 2 _).mpr (hY2 j)
  have hz0 : z' j0 ∈ regularMonomialIdealGT z' w' 1 := by
    refine (Ideal.span_mono ?_) (hm2 (hz'm j0))
    rintro g ⟨β, hβ, hg⟩
    exact ⟨β, by linarith, hg⟩
  have hprod : ∏ i, z' i ^ (Pi.single j0 1 : Fin n → ℕ) i = z' j0 := by
    simp [Pi.single_apply]
  have hwt : ∀ β ∈ ({Pi.single j0 1} : Finset (Fin n → ℕ)), ∑ i, (β i : ℝ) * w' i = 1 := by
    intro β hβ
    rw [Finset.mem_singleton] at hβ
    subst hβ
    rw [Finset.sum_eq_single j0 (fun i _ hi => by simp [hi]) (by simp)]
    simp [w']
  have h1 := regularMonomial_coeff_mem_maximalIdeal z' hz' hdim w' hw' 1 {Pi.single j0 1} hwt
    (fun _ => 1) (by rw [Finset.sum_singleton, one_mul, hprod]; exact hz0)
    (Pi.single j0 1) (Finset.mem_singleton_self _)
  exact (IsLocalRing.notMem_maximalIdeal.2 isUnit_one) h1

private theorem logRegularSupport_cone_map_C {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (d : D) :
    logConeMap x Y e N nY nE (MvPolynomial.C (Ideal.Quotient.mk _ d)) =
      algebraMap D (logGr x Y e N nY nE) d := by
  rw [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]

private theorem logRegularSupport_cone_mem_range {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (w : Fin a → ℚ)
    (hw : ∀ j, w j = (nY j : ℚ) / N) (hN : 0 < N) {g : D}
    (hg : g ∈ regularMonomialIdeal Y (fun j => (w j : ℝ)) 1) :
    ∃ b : logVertexAlgebra x Y e N nY (fun _ : Fin s => 0),
      (b : Laurent D 1) = Laurent.monomial (fun _ => -(N : ℤ)) g ∧
      Ideal.Quotient.mk _ b ∈ (logConeMap x Y e N nY (fun _ : Fin s => 0)).range := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨β, hβ, rfl⟩ := hg
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hNle : N ≤ ∑ j, β j * nY j := by
      have hw' : ∀ j, ((w j : ℚ) : ℝ) = (nY j : ℝ) / N := fun j => by rw [hw j]; push_cast; ring
      have h1 : (1 : ℝ) ≤ ∑ j, (β j : ℝ) * ((nY j : ℝ) / N) := by simpa [hw'] using hβ
      have h3 : ∑ j, (β j : ℝ) * ((nY j : ℝ) / N) = (∑ j, (β j : ℝ) * (nY j : ℝ)) / N := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h3, le_div_iff₀ hNpos, one_mul] at h1
      exact_mod_cast h1
    refine ⟨(∏ j, logVertexY x Y e N nY (fun _ : Fin s => 0) j ^ β j) *
      logVertexT x Y e N nY (fun _ : Fin s => 0) ^ (∑ j, β j * nY j - N), ?_, ?_⟩
    · rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_finsetProd]
      simp only [SubmonoidClass.coe_pow]
      simp only [logVertexY, logVertexT, Laurent.monomial, Laurent.tau, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
      congr 1
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]
      simp only [nsmul_eq_mul, mul_neg, mul_one, Finset.sum_neg_distrib]
      push_cast [Nat.cast_sub hNle]
      ring
    · rcases Nat.eq_zero_or_pos (∑ j, β j * nY j - N) with hk0 | hk0
      · rw [hk0, pow_zero, mul_one, map_prod]
        refine RingHom.mem_range.2 ⟨∏ j, MvPolynomial.X (Sum.inl j) ^ β j, ?_⟩
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow, map_pow, logConeMap, MvPolynomial.eval₂Hom_X']
        rfl
      · have hT : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY (fun _ : Fin s => 0)})
            (logVertexT x Y e N nY (fun _ : Fin s => 0)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
        rw [map_mul, map_pow, hT, zero_pow hk0.ne', mul_zero]
        exact zero_mem _
  | zero =>
    refine ⟨0, by simp [Laurent.monomial], ?_⟩
    rw [map_zero]
    exact zero_mem _
  | add g1 g2 _ _ h1 h2 =>
    obtain ⟨b1, hb1, hr1⟩ := h1
    obtain ⟨b2, hb2, hr2⟩ := h2
    refine ⟨b1 + b2, ?_, ?_⟩
    · rw [Subalgebra.coe_add, hb1, hb2]
      simp only [Laurent.monomial, AddMonoidAlgebra.single_add]
    · rw [map_add]
      exact add_mem hr1 hr2
  | smul d g _ h =>
    obtain ⟨b, hb, hr⟩ := h
    refine ⟨algebraMap D _ d * b, ?_, ?_⟩
    · rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hb, smul_eq_mul]
      simp only [Laurent.monomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        AddMonoidAlgebra.single_mul_single, zero_add, Algebra.algebraMap_self, RingHom.id_apply]
    · rw [map_mul]
      refine mul_mem (RingHom.mem_range.2 ⟨MvPolynomial.C (Ideal.Quotient.mk _ d), ?_⟩) hr
      rw [logRegularSupport_cone_map_C, Ideal.Quotient.mk_algebraMap]

private theorem logRegularSupport_cone_finrank_le_one {B G : Type*} [CommRing B] [IsDomain B] [CommRing G]
    (F : B →+* G) (h : ∀ g : G, ∃ p q : B, p ≠ 0 ∧ F p * g = F q) :
    (letI := F.toModule; genericRank B G) ≤ 1 := by
  let := F.toModule
  unfold genericRank
  refine finrank_le_one ((1 : FractionRing B) ⊗ₜ[B] (1 : G)) fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_smul _ _⟩
  | tmul k g =>
    obtain ⟨p, q, hp, hpq⟩ := h g
    have hp' : algebraMap B (FractionRing B) p ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hp)
    refine ⟨k * (algebraMap B (FractionRing B) q / algebraMap B (FractionRing B) p), ?_⟩
    have hsg : p • g = q • (1 : G) := by
      show F p * g = F q * 1
      rw [mul_one]
      exact hpq
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    calc (k * (algebraMap B (FractionRing B) q / algebraMap B (FractionRing B) p)) ⊗ₜ[B] (1 : G)
        = (q • (k / algebraMap B (FractionRing B) p)) ⊗ₜ[B] (1 : G) := by
          rw [Algebra.smul_def]
          congr 1
          ring
      _ = (k / algebraMap B (FractionRing B) p) ⊗ₜ[B] (q • (1 : G)) := TensorProduct.smul_tmul _ _ _
      _ = (k / algebraMap B (FractionRing B) p) ⊗ₜ[B] (p • g) := by rw [hsg]
      _ = (p • (k / algebraMap B (FractionRing B) p)) ⊗ₜ[B] g := (TensorProduct.smul_tmul _ _ _).symm
      _ = k ⊗ₜ[B] g := by
          rw [Algebra.smul_def]
          congr 1
          field_simp
  | add z1 z2 h1 h2 =>
    obtain ⟨c1, hc1⟩ := h1
    obtain ⟨c2, hc2⟩ := h2
    exact ⟨c1 + c2, by rw [add_smul, hc1, hc2]⟩

private theorem logRegularSupport_cone_rank_le_one {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (w : Fin a → ℚ)
    (hw : ∀ j, w j = (nY j : ℚ) / N) (hN : 0 < N)
    [IsDomain (logConeBase x Y e N nY (fun _ : Fin s => 0))]
    (ht : ∀ i, ∃ t : D, t ∉ RingHom.ker (algebraMap D (logGr x Y e N nY (fun _ : Fin s => 0))) ∧
      t * x i ∈ regularMonomialIdeal Y (fun j => (w j : ℝ)) 1) :
    (letI := (logConeMap x Y e N nY (fun _ : Fin s => 0)).toModule;
      genericRank (MvPolynomial (LogConeVar a (fun _ : Fin s => (0 : ℕ)))
        (logConeBase x Y e N nY (fun _ : Fin s => 0))) (logGr x Y e N nY (fun _ : Fin s => 0))) ≤
      1 := by
  have hx : ∀ i, ∃ p q, p ≠ 0 ∧ logConeMap x Y e N nY (fun _ : Fin s => 0) p *
      logConeX x Y e N nY (fun _ : Fin s => 0) i = logConeMap x Y e N nY (fun _ : Fin s => 0) q := by
    intro i
    obtain ⟨t, htk, htx⟩ := ht i
    obtain ⟨b, hb, hr⟩ := logRegularSupport_cone_mem_range x Y e N nY w hw hN htx
    obtain ⟨q, hq⟩ := RingHom.mem_range.1 hr
    refine ⟨MvPolynomial.C (Ideal.Quotient.mk _ t), q, ?_, ?_⟩
    · rw [Ne, MvPolynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact htk
    · have hbeq : algebraMap D (logVertexAlgebra x Y e N nY (fun _ : Fin s => 0)) t *
          logVertexX x Y e N nY (fun _ : Fin s => 0) i = b := by
        apply Subtype.ext
        rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hb]
        simp only [logVertexX, Laurent.monomial, AddMonoidAlgebra.coe_algebraMap,
          Function.comp_apply, AddMonoidAlgebra.single_mul_single, zero_add,
          Algebra.algebraMap_self, RingHom.id_apply]
      rw [hq, ← hbeq, map_mul, logRegularSupport_cone_map_C, Ideal.Quotient.mk_algebraMap]
      rfl
  have hall : ∀ b : logVertexAlgebra x Y e N nY (fun _ : Fin s => 0), ∃ p q, p ≠ 0 ∧
      logConeMap x Y e N nY (fun _ : Fin s => 0) p * Ideal.Quotient.mk _ b =
        logConeMap x Y e N nY (fun _ : Fin s => 0) q := by
    rintro ⟨y, hy⟩
    refine Algebra.adjoin_induction (p := fun y hy => ∃ p q, p ≠ 0 ∧
      logConeMap x Y e N nY (fun _ : Fin s => 0) p *
        Ideal.Quotient.mk _ (⟨y, hy⟩ : logVertexAlgebra x Y e N nY (fun _ : Fin s => 0)) =
        logConeMap x Y e N nY (fun _ : Fin s => 0) q) ?_ ?_ ?_ ?_ hy
    · intro z hz
      rcases hz with ((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        refine ⟨1, 0, one_ne_zero, ?_⟩
        rw [map_zero, map_one, one_mul]
        show Ideal.Quotient.mk _ (logVertexT x Y e N nY (fun _ : Fin s => 0)) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      · obtain ⟨p, q, hp, hpq⟩ := hx i
        exact ⟨p, q, hp, hpq⟩
      · refine ⟨1, MvPolynomial.X (Sum.inl j), one_ne_zero, ?_⟩
        rw [map_one, one_mul, logConeMap, MvPolynomial.eval₂Hom_X']
        rfl
      · refine ⟨1, MvPolynomial.C (Ideal.Quotient.mk _ (e j)), one_ne_zero, ?_⟩
        rw [map_one, one_mul, logRegularSupport_cone_map_C, ← Ideal.Quotient.mk_algebraMap]
        congr 1
    · intro r
      refine ⟨1, MvPolynomial.C (Ideal.Quotient.mk _ r), one_ne_zero, ?_⟩
      rw [map_one, one_mul, logRegularSupport_cone_map_C]
      exact Ideal.Quotient.mk_algebraMap D _ r
    · rintro y1 y2 hy1 hy2 ⟨p1, q1, hp1, h1⟩ ⟨p2, q2, hp2, h2⟩
      refine ⟨p1 * p2, p2 * q1 + p1 * q2, mul_ne_zero hp1 hp2, ?_⟩
      have hadd : (⟨y1 + y2, add_mem hy1 hy2⟩ : logVertexAlgebra x Y e N nY (fun _ : Fin s => 0)) =
          ⟨y1, hy1⟩ + ⟨y2, hy2⟩ := rfl
      rw [hadd, RingHom.map_add, map_mul, RingHom.map_add, map_mul, map_mul]
      linear_combination (logConeMap x Y e N nY (fun _ : Fin s => 0) p2) * h1 +
        (logConeMap x Y e N nY (fun _ : Fin s => 0) p1) * h2
    · rintro y1 y2 hy1 hy2 ⟨p1, q1, hp1, h1⟩ ⟨p2, q2, hp2, h2⟩
      refine ⟨p1 * p2, q1 * q2, mul_ne_zero hp1 hp2, ?_⟩
      have hmul : (⟨y1 * y2, mul_mem hy1 hy2⟩ : logVertexAlgebra x Y e N nY (fun _ : Fin s => 0)) =
          ⟨y1, hy1⟩ * ⟨y2, hy2⟩ := rfl
      rw [hmul, map_mul, map_mul, map_mul]
      linear_combination (logConeMap x Y e N nY (fun _ : Fin s => 0) p2 *
          Ideal.Quotient.mk _ (⟨y2, hy2⟩ : logVertexAlgebra x Y e N nY (fun _ : Fin s => 0))) * h1 +
        (logConeMap x Y e N nY (fun _ : Fin s => 0) q1) * h2
  refine logRegularSupport_cone_finrank_le_one _ fun g => ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective g
  exact hall b

private theorem logRegularSupport_height_map_le {D : Type*} [CommRing D] (P P₀ : Ideal D) [P.IsPrime]
    [P₀.IsPrime] (h : P₀ ≤ P) : (P.map (Ideal.Quotient.mk P₀)).height ≤ P.height := by
  have hmk : Function.Surjective (Ideal.Quotient.mk P₀) := Ideal.Quotient.mk_surjective
  have hpr : (P.map (Ideal.Quotient.mk P₀)).IsPrime :=
    Ideal.map_isPrime_of_surjective hmk (by rwa [Ideal.mk_ker])
  have hcomap : Ideal.comap (Ideal.Quotient.mk P₀) (P.map (Ideal.Quotient.mk P₀)) = P := by
    rw [Ideal.comap_map_of_surjective _ hmk, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.2 h]
  let f : PrimeSpectrum (D ⧸ P₀) → PrimeSpectrum D :=
    fun q => ⟨q.asIdeal.comap (Ideal.Quotient.mk P₀), Ideal.comap_isPrime _ _⟩
  have hf : StrictMono f := by
    refine Monotone.strictMono_of_injective (fun q1 q2 hq => Ideal.comap_mono hq) ?_
    intro q1 q2 hq
    exact PrimeSpectrum.ext
      (Ideal.comap_injective_of_surjective _ hmk (congrArg PrimeSpectrum.asIdeal hq))
  calc (P.map (Ideal.Quotient.mk P₀)).height
      = Order.height (⟨P.map (Ideal.Quotient.mk P₀), hpr⟩ : PrimeSpectrum (D ⧸ P₀)) :=
        PrimeSpectrum.height_eq_orderHeight ⟨P.map (Ideal.Quotient.mk P₀), hpr⟩
    _ ≤ Order.height (f ⟨P.map (Ideal.Quotient.mk P₀), hpr⟩) :=
        Order.height_le_height_apply_of_strictMono f hf _
    _ = Order.height (⟨P, inferInstance⟩ : PrimeSpectrum D) := by
        congr 1
        exact PrimeSpectrum.ext hcomap
    _ = P.height := (PrimeSpectrum.height_eq_orderHeight ⟨P, inferInstance⟩).symm

private theorem logRegularSupport_common_den {a : ℕ} (w : Fin a → ℚ) (hw : ∀ j, 0 < w j) :
    ∃ N : ℕ, 0 < N ∧ ∃ nY : Fin a → ℕ, (∀ j, 0 < nY j) ∧ ∀ j, w j = (nY j : ℚ) / N := by
  refine ⟨∏ j, (w j).den, Finset.prod_pos fun j _ => (w j).den_pos, ?_⟩
  have hint : ∀ j, ∃ n : ℕ, w j * ((∏ l, (w l).den : ℕ) : ℚ) = n := by
    intro j
    obtain ⟨M, hM⟩ := Finset.dvd_prod_of_mem (fun l => (w l).den) (Finset.mem_univ j)
    have hnum : 0 ≤ (w j).num := Rat.num_nonneg.2 (hw j).le
    have h1 : (((w j).num.toNat : ℕ) : ℚ) = ((w j).num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
    refine ⟨(w j).num.toNat * M, ?_⟩
    rw [hM]
    push_cast
    rw [h1, ← mul_assoc, Rat.mul_den_eq_num]
  choose n hn using hint
  have hNpos : (0 : ℚ) < ((∏ l, (w l).den : ℕ) : ℚ) := by
    exact_mod_cast Finset.prod_pos fun j _ => (w j).den_pos
  refine ⟨n, fun j => ?_, fun j => ?_⟩
  · have : (0 : ℚ) < n j := by
      rw [← hn j]
      exact mul_pos (hw j) hNpos
    exact_mod_cast this
  · rw [← hn j, mul_div_cancel_right₀ _ hNpos.ne']

private theorem logRegularSupport_level_scale {D : Type*} [CommRing D] {t : ℕ} (z : Fin t → D)
    (ω ω' : Fin t → ℝ) (c : ℝ) (hc : 0 < c) (hω : ∀ i, ω' i = c * ω i) (a : ℝ) {g : D}
    (hg : g ∈ valuativeLevel z ω a) : g ∈ valuativeLevel z ω' (c * a) := by
  intro v hv h0 r hr hz
  have h := hg v hv h0 (c * r) (mul_nonneg hc.le hr) fun i => by
    have he : ω i * (c * r) = ω' i * r := by rw [hω i]; ring
    rw [he]
    exact hz i
  rwa [show a * (c * r) = c * a * r by ring] at h

private theorem logRegularSupport_main {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}
    {p₀ N₀ Ng : ℕ} (g : Gauge Ng) (hD : IsLogGerm D e p₀ N₀) (hs : 0 < s) {m a f : ℕ}
    {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w) (hε : (fun _ => (0 : ℝ)) ∈ logOmega (e := e) x Y w)
    (P : Ideal D) [P.IsPrime] (hP : P = Ideal.span (Set.range x ∪ Set.range Y))
    (hreg : IsRegularLocalRing (Localization.AtPrime P)) : logMu D e ≤ 1 := by
  have := hD.isNoetherianRing
  have := hreg
  have : IsDomain (Localization.AtPrime P) := IsRegularLocalRing.isDomain _
  have hw := hL.2.2.1
  have hlevel := hε.2
  have hspanR : Ideal.span (Set.range (fun i => algebraMap D (Localization.AtPrime P) (x i)) ∪
      Set.range (fun j => algebraMap D (Localization.AtPrime P) (Y j))) =
        maximalIdeal (Localization.AtPrime P) := by
    calc _ = (Ideal.span (Set.range x ∪ Set.range Y)).map
          (algebraMap D (Localization.AtPrime P)) := by
          rw [Ideal.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp]
          rfl
      _ = P.map (algebraMap D (Localization.AtPrime P)) := by rw [← hP]
      _ = _ := Localization.AtPrime.map_eq_maximalIdeal
  have hint : ∀ v : RealValuation (Localization.AtPrime P), v.supp = ⊥ →
      (∀ g, (0 : WithTop ℝ) ≤ v g) → ∀ ρ : ℝ, 0 ≤ ρ →
        (∀ j, (ρ : WithTop ℝ) ≤ v (algebraMap D (Localization.AtPrime P) (Y j))) →
          ∀ i, (ρ : WithTop ℝ) ≤ v (algebraMap D (Localization.AtPrime P) (x i)) := by
    intro v hsupp hnn ρ hρ hY i
    have h1 := logRegularSupport_level_apply P v hsupp hnn (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) (fun _ => (0 : ℝ))) 1 (hlevel i) ρ hρ (fun k => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) k
        · rw [Fin.append_left, Fin.append_left]
          refine le_trans ?_ (hY j)
          rw [WithTop.coe_le_coe]
          have : (w j : ℝ) ≤ 1 := by exact_mod_cast (hw j).2
          nlinarith
        · rw [Fin.append_right, Fin.append_right, zero_mul]
          exact hnn _)
    simpa using h1
  have hspanY := logRegularSupport_span_eq _ _ hspanR hint
  have hdimR : ringKrullDim (Localization.AtPrime P) = a := by
    apply le_antisymm
    · refine (ringKrullDim_le_spanFinrank_maximalIdeal _).trans ?_
      rw [← hspanY]
      have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := Localization.AtPrime P)
        (Set.finite_range fun j => algebraMap D (Localization.AtPrime P) (Y j))
      have h2 : (Set.range fun j => algebraMap D (Localization.AtPrime P) (Y j)).ncard ≤ a := by
        have : Set.range (fun j => algebraMap D (Localization.AtPrime P) (Y j)) =
            ((Finset.univ.image fun j => algebraMap D (Localization.AtPrime P) (Y j) :
              Finset _) : Set _) := by simp
        rw [this, Set.ncard_coe_finset]
        exact Finset.card_image_le.trans (by simp)
      exact_mod_cast h1.trans h2
    · rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
      obtain ⟨P₀, hP₀, hle⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal D) ≤ P)
      have : P₀.IsPrime := hP₀.1.1
      have hc := (logOmega_centre_isPrime g hD hL hε).2.2.2.2 P₀ hP₀
      have hspan0 : Ideal.span (Set.range x ∪ Set.range Y ∪
          {z | ∃ j, 0 < (fun _ : Fin s => (0 : ℝ)) j ∧ z = e j}) = P := by
        rw [hP]
        congr 1
        ext z
        simp
      have hcard : (Finset.univ.filter fun j : Fin s => 0 < (fun _ : Fin s => (0 : ℝ)) j).card =
          0 := by simp
      rw [hspan0, hcard, add_zero] at hc
      have h3 := logRegularSupport_height_map_le P P₀ hle
      rw [hc] at h3
      exact_mod_cast h3
  obtain ⟨v, hv, hsupp, hnn⟩ := logRegularSupport_exists_val
    (fun j => algebraMap D (Localization.AtPrime P) (Y j)) hspanY hdimR (fun j => (w j : ℝ))
    (fun j => by exact_mod_cast (hw j).1)
  have hxI : ∀ i, algebraMap D (Localization.AtPrime P) (x i) ∈ regularMonomialIdeal
      (fun j => algebraMap D (Localization.AtPrime P) (Y j)) (fun j => (w j : ℝ)) 1 := by
    intro i
    refine (hv 1 _).mpr ?_
    have h1 := logRegularSupport_level_apply P v hsupp hnn (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) (fun _ => (0 : ℝ))) 1 (hlevel i) 1 zero_le_one (fun k => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) k
        · rw [Fin.append_left, Fin.append_left, mul_one]
          exact (hv _ _).mp (logRegularSupport_single_mem _ _ j)
        · rw [Fin.append_right, Fin.append_right, zero_mul]
          exact hnn _)
    simpa using h1
  have hmapI : (regularMonomialIdeal Y (fun j => (w j : ℝ)) 1).map
      (algebraMap D (Localization.AtPrime P)) = regularMonomialIdeal
        (fun j => algebraMap D (Localization.AtPrime P) (Y j)) (fun j => (w j : ℝ)) 1 := by
    rw [regularMonomialIdeal, regularMonomialIdeal, Ideal.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      exact ⟨β, hβ, by simp [map_prod, map_pow]⟩
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨_, ⟨β, hβ, rfl⟩, by simp [map_prod, map_pow]⟩
  have ht : ∀ i, ∃ t : D, t ∉ P ∧ t * x i ∈ regularMonomialIdeal Y (fun j => (w j : ℝ)) 1 := by
    intro i
    have h := hxI i
    rw [← hmapI, IsLocalization.mem_map_algebraMap_iff P.primeCompl] at h
    obtain ⟨⟨⟨j, hj⟩, ⟨c, hc⟩⟩, hjc⟩ := h
    rw [← map_mul, IsLocalization.eq_iff_exists P.primeCompl] at hjc
    obtain ⟨⟨d, hd⟩, hdc⟩ := hjc
    refine ⟨d * c, fun hmem => ?_, ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hmem with h1 | h1
      · exact Ideal.mem_primeCompl_iff.1 hd h1
      · exact Ideal.mem_primeCompl_iff.1 hc h1
    · have h2 : d * c * x i = d * j := by rw [← hdc]; ring
      rw [h2]
      exact Ideal.mul_mem_left _ _ hj
  obtain ⟨N, hN, nY, hnY, hwN⟩ := logRegularSupport_common_den w (fun j => (hw j).1)
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun _ => (0 : ℝ)) N := by
    intro i
    have h1 := logRegularSupport_level_scale (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) (fun _ => (0 : ℝ)))
      (Fin.append (fun j => (nY j : ℝ)) fun _ => (0 : ℝ)) (N : ℝ) (by exact_mod_cast hN)
      (fun k => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) k
        · rw [Fin.append_left, Fin.append_left, hwN j]
          push_cast
          field_simp
        · rw [Fin.append_right, Fin.append_right, mul_zero]) 1 (hlevel i)
    simpa using h1
  obtain ⟨-, hrank⟩ := logCone_rank_zero hD hs (IsLogGermLift.isLogPreLift g hD hL) hN hnY hmem
  have hker : RingHom.ker (algebraMap D (logGr x Y e N nY (fun _ : Fin s => 0))) = P := by
    have h := logConeNc_ker_eq x Y e N nY (fun _ : Fin s => 0) hN hnY
    rw [logConeKer] at h
    rw [h, hP]
    congr 1
    ext z
    simp
  have : (RingHom.ker (algebraMap D (logGr x Y e N nY (fun _ : Fin s => 0)))).IsPrime :=
    hker ▸ ‹P.IsPrime›
  have : IsDomain (logConeBase x Y e N nY (fun _ : Fin s => 0)) := Ideal.Quotient.isDomain _
  have hle1 := logRegularSupport_cone_rank_le_one x Y e N nY w hwN hN (fun i => by
    obtain ⟨t, htP, htx⟩ := ht i
    exact ⟨t, by rwa [hker], htx⟩)
  exact (hrank inferInstance).symm.le.trans hle1

theorem logRegularSupport_mu_le_one {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {p₀ N₀ : ℕ} [NeZero N₀] (g : Gauge N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hD : IsLogGerm D e p₀ N₀) (hs : 0 < s)
    (h0 : logEpStar D e g g = 0) [(logPStar D e g g).IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime (logPStar D e g g))) :
    logMu D e ≤ 1 := by
  obtain ⟨hmem, -, -⟩ := logEpStar_spec g hg hD
  obtain ⟨m, a, f, x, Y, u, w, hL, hε⟩ := hmem
  have h0' : (fun j => (logEpStar D e g g j : ℝ)) = fun _ => (0 : ℝ) := by
    funext j
    simp [h0]
  have hε' : (fun _ => (0 : ℝ)) ∈ logOmega (e := e) x Y w := h0' ▸ hε
  have hP := (logDIdeal_eq g hg hD hL hε).2
  have hP' : logPStar D e g g = Ideal.span (Set.range x ∪ Set.range Y) := by
    rw [hP]
    congr 1
    ext z
    simp [h0]
  exact logRegularSupport_main g hD hs hL hε' (logPStar D e g g) hP' hreg

end LargeCharacteristic.Mixed

end
