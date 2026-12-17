import LargeCharacteristic.Excellent.Descent.DescentTheorem
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.ExcDescentLift
import LargeCharacteristic.CharZero.ExcDescentCompletion
import LargeCharacteristic.CharZero.ClassDDIndependence
import LargeCharacteristic.CharZero.MonicSystemUnique
import LargeCharacteristic.CharZero.CompletionFacts
import LargeCharacteristic.Mixed.GRingMixed

noncomputable section

universe u

open IsLocalRing LargeCharacteristic.Descent

namespace LargeCharacteristic.CharZero

section VertexGlue

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {m e f : ℕ}
  (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

private theorem excVertex_algebraMap_tmul {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (r : R) :
    (algebraMap R A r ⊗ₜ[R] (1 : B)) = (1 : A) ⊗ₜ[R] algebraMap R B r := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]

private theorem excVertex_completion_mem {A : Type*} [CommRing A] [IsNoetherianRing A]
    (o : Ideal A) [o.IsPrime] (z : A) (hz : z ∈ o) :
    algebraMap (Localization.AtPrime o) (Completion (Localization.AtPrime o))
      (algebraMap A (Localization.AtPrime o) z) ∈
        maximalIdeal (Completion (Localization.AtPrime o)) := by
  have h1 : algebraMap A (Localization.AtPrime o) z ∈ maximalIdeal (Localization.AtPrime o) := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime o) o]
    exact hz
  exact map_nonunit (algebraMap (Localization.AtPrime o) (Completion (Localization.AtPrime o))) _ h1

private theorem excVertex_vertexMap_mem (o : Ideal (vertexAlgebra x Y N n)) [o.IsPrime]
    [IsNoetherianRing (vertexAlgebra x Y N n)] (z : vertexAlgebra x Y N n) (hz : z ∈ o) :
    vertexMap o z ∈ maximalIdeal (Completion (Localization.AtPrime o)) :=
  excVertex_completion_mem o z hz

private theorem excVertex_coeff_comp_C_mul_X {A : Type*} [CommRing A] (q : Polynomial A) (c : A)
    (l : ℕ) : (q.comp (Polynomial.C c * Polynomial.X)).coeff l = q.coeff l * c ^ l := by
  classical
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add, add_mul]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rfl
    · rw [zero_mul]

private theorem excVertex_scaled {V W K L : Type*} [CommRing V] [CommRing W] [Field K] [Field L]
    (Λ : K →+* L) (ψ : V →+* K) (ι : W →+* L) (θ : V → W) (hψ : ∀ a, Λ (ψ a) = ι (θ a))
    (z : W) (τ : K) (hτ : Λ τ = ι z) (hz : ι z ≠ 0) (N μ : ℕ) (P : Polynomial V)
    (Q : Polynomial W) (hP : P.natDegree ≤ μ) (hQ : Q.natDegree ≤ μ)
    (hPQ : ∀ l ≤ μ, θ (P.coeff l) = z ^ (N * (μ - l)) * Q.coeff l) (χ : Polynomial K)
    (hcp : Polynomial.C (τ ^ (N * μ)) * χ = (P.map ψ).comp (Polynomial.C (τ ^ N) * Polynomial.X)) :
    χ.map Λ = Q.map ι := by
  have hkey : ((P.map ψ).map Λ).comp (Polynomial.C (ι z ^ N) * Polynomial.X) =
      Polynomial.C (ι z ^ (N * μ)) * Q.map ι := by
    ext l
    rw [excVertex_coeff_comp_C_mul_X, Polynomial.coeff_map, Polynomial.coeff_map,
      Polynomial.coeff_C_mul, Polynomial.coeff_map]
    by_cases hl : l ≤ μ
    · rw [hψ, hPQ l hl, map_mul, map_pow, ← pow_mul,
        show N * μ = N * (μ - l) + N * l by rw [← mul_add, Nat.sub_add_cancel hl], pow_add]
      ring
    · have ha : P.coeff l = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hb : Q.coeff l = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [ha, hb]
      simp
  have h1 := congrArg (Polynomial.map Λ) hcp
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, show Λ (τ ^ (N * μ)) = ι z ^ (N * μ) by rw [map_pow, hτ],
    show Λ (τ ^ N) = ι z ^ N by rw [map_pow, hτ], hkey] at h1
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero _ hz)) h1

private theorem excVertex_vertexRToE_T
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j)) :
    vertexRToE x Y N n φ hY (weightedReesT (ResidueField (Completion O)) (Fin f) n) =
      vertexToE x Y N n (vertexT x Y N n) := by
  apply Subtype.ext
  rw [vertexRToE_apply, vertexToE_apply]
  change vertexReesMap φ (AddMonoidAlgebra.single 1 1) = _
  rw [vertexReesMap_single, map_one]
  simp only [vertexT, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coe_mapRingHom,
    AddMonoidAlgebra.map_single]
  congr 1
  funext i
  fin_cases i
  rfl

private theorem excVertex_vertexRToE_Y
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j)) (s : Fin e) :
    vertexRToE x Y N n φ hY (weightedReesY (ResidueField (Completion O)) (Fin f) n s) =
      vertexToE x Y N n (vertexY x Y N n s) := by
  apply Subtype.ext
  rw [vertexRToE_apply, vertexToE_apply]
  change vertexReesMap φ (LaurentPolynomial.C (MvPowerSeries.X (Sum.inl s)) *
    LaurentPolynomial.T (-(n s : ℤ))) = _
  rw [← LaurentPolynomial.single_eq_C_mul_T, vertexReesMap_single, hY]
  simp only [vertexY, Laurent.monomial, AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
  rfl

private theorem excVertex_vertexRToE_U
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) = algebraMap O (Completion O) (u t)) (t : Fin f) :
    vertexRToE x Y N n φ hY (weightedReesU (ResidueField (Completion O)) (Fin f) n t) =
      vertexToE x Y N n (algebraMap O (vertexAlgebra x Y N n) (u t)) := by
  apply Subtype.ext
  rw [vertexRToE_apply, vertexToE_apply]
  change vertexReesMap φ (AddMonoidAlgebra.single 0 (MvPowerSeries.X (Sum.inr t))) = _
  rw [vertexReesMap_single, hu]
  change _ = AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (algebraMap O (Completion O))
    (AddMonoidAlgebra.single 0 (u t))
  simp only [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
  rfl

private theorem excVertex_vertexToE_X (i : Fin m) :
    vertexToE x Y N n (vertexX x Y N n i) =
      vertexX (fun i => algebraMap O (Completion O) (x i))
        (fun j => algebraMap O (Completion O) (Y j)) N n i := by
  apply Subtype.ext
  rw [vertexToE_apply]
  simp only [vertexX, Laurent.monomial, AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
  rfl

private theorem excVertex_vertexReesMap_coeff
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (q : LaurentPolynomial (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))) (k : ℤ) :
    (vertexReesMap φ q).coeff (fun _ => k) = φ (q.coeff k) := by
  classical
  induction q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  | single k' a =>
    rw [vertexReesMap_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : k' = k
    · subst h; simp
    · have h' : (fun _ : Fin 1 => k') ≠ fun _ => k := fun h'' => h (congrFun h'' 0)
      rw [if_neg h, if_neg h', map_zero]

private theorem excVertex_vertexRToE_injective
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hφ : Function.Injective φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j)) :
    Function.Injective (vertexRToE x Y N n φ hY) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  have h0 : vertexReesMap φ r.1 = 0 := by
    rw [← vertexRToE_apply x Y N n φ hY r, hr]
    rfl
  apply Subtype.ext
  change r.1 = 0
  apply AddMonoidAlgebra.ext
  refine Finsupp.ext fun k => ?_
  have hk := congrArg (fun z : Laurent (Completion O) 1 => z.coeff (fun _ => k)) h0
  simp only [excVertex_vertexReesMap_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hk
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact hφ (by rw [hk, map_zero])

end VertexGlue

section VertexIdeal

variable {O : Type*} [CommRing O] {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O)
  (N : ℕ) (n : Fin e → ℕ)

private theorem excVertex_coeff_neg_mem (h : Laurent O 1) (hh : h ∈ vertexAlgebra x Y N n)
    (l : Fin 1 → ℤ) (hl : l 0 < 0) :
    h.coeff l ∈ Ideal.span (Set.range x ∪ Set.range Y) := by
  classical
  set I := Ideal.span (Set.range x ∪ Set.range Y)
  induction hh using Algebra.adjoin_induction generalizing l with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      have hne : Pi.single (0 : Fin 1) (1 : ℤ) ≠ l := by
        intro h'
        have := congrFun h' 0
        simp at this
        omega
      simp [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, hne]
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
      · exact I.zero_mem
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
      · exact I.zero_mem
  | algebraMap r =>
    have hne : (0 : Fin 1 → ℤ) ≠ l := by
      intro h'
      rw [← h'] at hl
      simp at hl
    simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coeff_single, hne]
  | add a b _ _ ha hb =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact I.add_mem (ha l hl) (hb l hl)
  | mul a b _ _ ha hb =>
    rw [AddMonoidAlgebra.coeff_mul]
    refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
    dsimp only
    split_ifs with hm
    · by_cases h₁ : m₁ 0 < 0
      · exact I.mul_mem_right _ (ha m₁ h₁)
      · have h₂ : m₂ 0 < 0 := by
          have := congrFun hm 0
          simp only [Pi.add_apply] at this
          omega
        exact I.mul_mem_left _ (hb m₂ h₂)
    · exact I.zero_mem

private def excVertexIdealZero : Ideal (vertexAlgebra x Y N n) :=
  Ideal.span ({vertexT x Y N n} ∪ Set.range (vertexX x Y N n) ∪ Set.range (vertexY x Y N n))

private theorem excVertexIdealZero_le : excVertexIdealZero x Y N n ≤ vertexIdeal x Y u N n := by
  apply Ideal.span_mono
  rintro z ((hz | hz) | hz)
  · exact Or.inl (Or.inl (Or.inr hz))
  · exact Or.inl (Or.inr hz)
  · exact Or.inr hz

private theorem excVertex_exists_sub_mem (h : vertexAlgebra x Y N n) :
    ∃ c : O, h - algebraMap O _ c ∈ excVertexIdealZero x Y N n := by
  obtain ⟨h, hh⟩ := h
  induction hh using Algebra.adjoin_induction with
  | mem g hg =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    apply Ideal.subset_span
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩
  | algebraMap r =>
    refine ⟨r, ?_⟩
    have : (⟨algebraMap O (Laurent O 1) r, Subalgebra.algebraMap_mem _ r⟩ : vertexAlgebra x Y N n) =
        algebraMap O _ r := rfl
    rw [this, sub_self]
    exact Ideal.zero_mem _
  | add a b ha' hb' ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    refine ⟨c + c', ?_⟩
    have e : (⟨a + b, add_mem ha' hb'⟩ : vertexAlgebra x Y N n) - algebraMap O _ (c + c') =
        ((⟨a, ha'⟩ : vertexAlgebra x Y N n) - algebraMap O _ c) + (⟨b, hb'⟩ - algebraMap O _ c') := by
      rw [map_add]
      have : (⟨a + b, add_mem ha' hb'⟩ : vertexAlgebra x Y N n) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
      rw [this]
      ring
    rw [e]
    exact add_mem hc hc'
  | mul a b ha' hb' ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    refine ⟨c * c', ?_⟩
    have e : (⟨a * b, mul_mem ha' hb'⟩ : vertexAlgebra x Y N n) - algebraMap O _ (c * c') =
        ((⟨a, ha'⟩ : vertexAlgebra x Y N n) - algebraMap O _ c) * ⟨b, hb'⟩ +
          algebraMap O _ c * (⟨b, hb'⟩ - algebraMap O _ c') := by
      rw [map_mul]
      have : (⟨a * b, mul_mem ha' hb'⟩ : vertexAlgebra x Y N n) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
      rw [this]
      ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_left _ _ hc')

private theorem excVertex_coeff_nonpos_mem (t : vertexAlgebra x Y N n)
    (ht : t ∈ excVertexIdealZero x Y N n) (l : Fin 1 → ℤ) (hl : l 0 ≤ 0) :
    (t : Laurent O 1).coeff l ∈ Ideal.span (Set.range x ∪ Set.range Y) := by
  classical
  set I := Ideal.span (Set.range x ∪ Set.range Y)
  induction ht using Submodule.span_induction generalizing l with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      have hne : Pi.single (0 : Fin 1) (1 : ℤ) ≠ l := by
        intro h'
        have := congrFun h' 0
        simp at this
        omega
      simp [vertexT, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, hne]
    · simp only [vertexX, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
      · exact I.zero_mem
    · simp only [vertexY, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
      · exact I.zero_mem
  | zero => simp
  | add a b _ _ ha hb =>
    rw [AddMemClass.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact I.add_mem (ha l hl) (hb l hl)
  | smul a t _ ht =>
    rw [smul_eq_mul, Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul]
    refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
    dsimp only
    split_ifs with hm
    · by_cases h₂ : m₂ 0 ≤ 0
      · exact I.mul_mem_left _ (ht m₂ h₂)
      · have h₁ : m₁ 0 < 0 := by
          have := congrFun hm 0
          simp only [Pi.add_apply] at this
          omega
        exact I.mul_mem_right _ (excVertex_coeff_neg_mem x Y N n a.1 a.2 m₁ h₁)
    · exact I.zero_mem

private theorem excVertex_algebraMap_x (i : Fin m) :
    algebraMap O (vertexAlgebra x Y N n) (x i) = vertexX x Y N n i * vertexT x Y N n ^ N := by
  apply Subtype.ext
  change AddMonoidAlgebra.single 0 (x i) =
    AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) * AddMonoidAlgebra.single (Pi.single 0 1) 1 ^ N
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
  congr 1
  funext j
  fin_cases j
  simp

private theorem excVertex_algebraMap_Y (j : Fin e) :
    algebraMap O (vertexAlgebra x Y N n) (Y j) = vertexY x Y N n j * vertexT x Y N n ^ n j := by
  apply Subtype.ext
  change AddMonoidAlgebra.single 0 (Y j) =
    AddMonoidAlgebra.single (fun _ => -(n j : ℤ)) (Y j) *
      AddMonoidAlgebra.single (Pi.single 0 1) 1 ^ n j
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
  congr 1
  funext i
  fin_cases i
  simp

end VertexIdeal

section VertexLocal

variable {O : Type*} [CommRing O] [IsLocalRing O] {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O)
  (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

private theorem excVertex_map_maximalIdeal_le
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O) :
    (maximalIdeal O).map (algebraMap O (vertexAlgebra x Y N n)) ≤ vertexIdeal x Y u N n := by
  rw [← hm, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩
  · rw [excVertex_algebraMap_x]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
  · rw [excVertex_algebraMap_Y]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  · exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))

private theorem excVertex_single_coeff_mem (J : Ideal O) (l₀ : Fin 1 → ℤ) (a : O) (ha : a ∈ J)
    (l : Fin 1 → ℤ) : (AddMonoidAlgebra.single l₀ a : Laurent O 1).coeff l ∈ J := by
  classical
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ha
  · exact J.zero_mem

private theorem excVertex_T_coeff_nonpos (l : Fin 1 → ℤ) (hl : l 0 ≤ 0) :
    ((vertexT x Y N n : vertexAlgebra x Y N n) : Laurent O 1).coeff l = 0 := by
  have hne : Pi.single (0 : Fin 1) (1 : ℤ) ≠ l := by
    intro h'
    have := congrFun h' 0
    simp at this
    omega
  simp [vertexT, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, hne]

private theorem excVertex_coeff_nonpos_mem_span (J : Ideal O)
    (hJ : Ideal.span (Set.range x ∪ Set.range Y) ≤ J) (G : Set (vertexAlgebra x Y N n))
    (hG : ∀ g ∈ G, ∀ l : Fin 1 → ℤ, l 0 ≤ 0 → (g : Laurent O 1).coeff l ∈ J)
    (t : vertexAlgebra x Y N n) (ht : t ∈ Ideal.span G) (l : Fin 1 → ℤ) (hl : l 0 ≤ 0) :
    (t : Laurent O 1).coeff l ∈ J := by
  classical
  induction ht using Submodule.span_induction generalizing l with
  | mem g hg => exact hG g hg l hl
  | zero => simp
  | add a b _ _ ha hb =>
    rw [AddMemClass.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact J.add_mem (ha l hl) (hb l hl)
  | smul a t _ ht =>
    rw [smul_eq_mul, Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul]
    refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
    dsimp only
    split_ifs with hm
    · by_cases h₂ : m₂ 0 ≤ 0
      · exact J.mul_mem_left _ (ht m₂ h₂)
      · have h₁ : m₁ 0 < 0 := by
          have := congrFun hm 0
          simp only [Pi.add_apply] at this
          omega
        exact J.mul_mem_right _ (hJ (excVertex_coeff_neg_mem x Y N n a.1 a.2 m₁ h₁))
    · exact J.zero_mem

private theorem excVertex_ideal_coeff_nonpos_mem
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (t : vertexAlgebra x Y N n) (ht : t ∈ vertexIdeal x Y u N n) (l : Fin 1 → ℤ) (hl : l 0 ≤ 0) :
    (t : Laurent O 1).coeff l ∈ maximalIdeal O := by
  have hI : Ideal.span (Set.range x ∪ Set.range Y) ≤ maximalIdeal O := by
    rw [← hm]
    exact Ideal.span_mono Set.subset_union_left
  have hx : ∀ i, x i ∈ maximalIdeal O := fun i => hI (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
  have hY : ∀ j, Y j ∈ maximalIdeal O := fun j => hI (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  have hu : ∀ i, u i ∈ maximalIdeal O := fun i => by
    rw [← hm]
    exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  refine excVertex_coeff_nonpos_mem_span x Y N n _ hI _ ?_ t ht l hl
  rintro g (((⟨i, rfl⟩ | hg) | ⟨i, rfl⟩) | ⟨j, rfl⟩) l hl
  · exact excVertex_single_coeff_mem _ 0 _ (hu i) l
  · rw [Set.mem_singleton_iff] at hg
    subst hg
    rw [excVertex_T_coeff_nonpos x Y N n l hl]
    exact Ideal.zero_mem _
  · exact excVertex_single_coeff_mem _ _ _ (hx i) l
  · exact excVertex_single_coeff_mem _ _ _ (hY j) l

private theorem excVertex_algebraMap_coeff_zero (c : O) :
    ((algebraMap O (vertexAlgebra x Y N n) c : vertexAlgebra x Y N n) : Laurent O 1).coeff 0 = c := by
  change (AddMonoidAlgebra.single 0 c : Laurent O 1).coeff 0 = c
  simp [AddMonoidAlgebra.coeff_single]

private theorem excVertex_mem_of_coeff_zero_mem
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (h : vertexAlgebra x Y N n) (h0 : (h : Laurent O 1).coeff 0 ∈ maximalIdeal O) :
    h ∈ vertexIdeal x Y u N n := by
  obtain ⟨c, hc⟩ := excVertex_exists_sub_mem x Y N n h
  have hI : Ideal.span (Set.range x ∪ Set.range Y) ≤ maximalIdeal O := by
    rw [← hm]
    exact Ideal.span_mono Set.subset_union_left
  have hc0 := excVertex_coeff_nonpos_mem x Y N n _ hc 0 le_rfl
  have hcm : c ∈ maximalIdeal O := by
    have e : c = (h : Laurent O 1).coeff 0 -
        ((h - algebraMap O (vertexAlgebra x Y N n) c : vertexAlgebra x Y N n) :
          Laurent O 1).coeff 0 := by
      rw [AddSubgroupClass.coe_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        excVertex_algebraMap_coeff_zero]
      ring
    rw [e]
    exact sub_mem h0 (hI hc0)
  have e : h = algebraMap O _ c + (h - algebraMap O _ c) := by ring
  rw [e]
  exact add_mem (excVertex_map_maximalIdeal_le x Y u N n hm (Ideal.mem_map_of_mem _ hcm))
    (excVertexIdealZero_le x Y u N n hc)

private theorem excVertex_ideal_isMaximal
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O) :
    (vertexIdeal x Y u N n).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => ?_, fun J h hoJ hh hJ => ?_⟩
  · have h10 := excVertex_ideal_coeff_nonpos_mem x Y u N n hm 1 h1 0 le_rfl
    have e : ((1 : vertexAlgebra x Y N n) : Laurent O 1).coeff 0 = 1 := by
      have := excVertex_algebraMap_coeff_zero x Y N n (1 : O)
      rwa [map_one] at this
    rw [e] at h10
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h10)
  · have hc : (h : Laurent O 1).coeff 0 ∉ maximalIdeal O := fun h0 =>
      hh (excVertex_mem_of_coeff_zero_mem x Y u N n hm h h0)
    have hu : IsUnit ((h : Laurent O 1).coeff 0) := by
      simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hc
    have hd : h - algebraMap O _ ((h : Laurent O 1).coeff 0) ∈ vertexIdeal x Y u N n := by
      apply excVertex_mem_of_coeff_zero_mem x Y u N n hm
      rw [AddSubgroupClass.coe_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        excVertex_algebraMap_coeff_zero, sub_self]
      exact Ideal.zero_mem _
    have hcJ : algebraMap O (vertexAlgebra x Y N n) ((h : Laurent O 1).coeff 0) ∈ J := by
      have := J.sub_mem hJ (hoJ hd)
      rwa [sub_sub_cancel] at this
    exact (Ideal.eq_top_iff_one _).1 (Ideal.eq_top_of_isUnit_mem _ hcJ (hu.map _))

private def excVertexContract (P : Ideal O) : Ideal (vertexAlgebra x Y N n) :=
  RingHom.ker ((AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (Ideal.Quotient.mk P)).comp
    (vertexAlgebra x Y N n).val.toRingHom)

private theorem excVertex_mem_contract (P : Ideal O) (h : vertexAlgebra x Y N n) :
    h ∈ excVertexContract x Y N n P ↔ ∀ l, (h : Laurent O 1).coeff l ∈ P := by
  rw [excVertexContract, RingHom.mem_ker, RingHom.comp_apply]
  constructor
  · intro h0 l
    have := congrArg (fun z : Laurent (O ⧸ P) 1 => z.coeff l) h0
    simpa [Ideal.Quotient.eq_zero_iff_mem] using this
  · intro hl
    apply AddMonoidAlgebra.ext
    ext l
    simpa [Ideal.Quotient.eq_zero_iff_mem] using hl l

private theorem excVertex_contract_isPrime [IsDomain O] (P : Ideal O) [P.IsPrime] :
    (excVertexContract x Y N n P).IsPrime :=
  RingHom.ker_isPrime _

private theorem excVertex_ideal_height_ge [IsNoetherianRing O] [IsDomain O]
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (hdim : ringKrullDim O = ((e + f : ℕ) : WithBot ℕ∞)) :
    ((e + f : ℕ) : ℕ∞) + 1 ≤ (vertexIdeal x Y u N n).height := by
  have hmax := excVertex_ideal_isMaximal x Y u N n hm
  let φ : PrimeSpectrum O → PrimeSpectrum (vertexAlgebra x Y N n) := fun P =>
    ⟨excVertexContract x Y N n P.asIdeal, by
      have := P.isPrime
      exact excVertex_contract_isPrime x Y N n P.asIdeal⟩
  have hφ : StrictMono φ := by
    intro P P' hPP'
    have hlt : P.asIdeal < P'.asIdeal := hPP'
    obtain ⟨c, hc', hc⟩ := SetLike.exists_of_lt hlt
    show excVertexContract x Y N n P.asIdeal < excVertexContract x Y N n P'.asIdeal
    refine lt_of_le_of_ne (fun h hh => (excVertex_mem_contract x Y N n _ h).2 fun l =>
      hlt.le ((excVertex_mem_contract x Y N n _ h).1 hh l)) fun heq => hc ?_
    have hmem : algebraMap O (vertexAlgebra x Y N n) c ∈ excVertexContract x Y N n P'.asIdeal := by
      refine (excVertex_mem_contract x Y N n _ _).2 fun l => ?_
      change (AddMonoidAlgebra.single 0 c : Laurent O 1).coeff l ∈ _
      exact excVertex_single_coeff_mem _ 0 c hc' l
    rw [← heq, excVertex_mem_contract] at hmem
    have := hmem 0
    rwa [excVertex_algebraMap_coeff_zero] at this
  let Pm : PrimeSpectrum O := ⟨maximalIdeal O, inferInstance⟩
  have h1 := Order.height_le_height_apply_of_strictMono φ hφ Pm
  have hmh : Order.height Pm = ((e + f : ℕ) : ℕ∞) := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := O)
    rw [hdim] at this
    exact_mod_cast this
  have hlt : excVertexContract x Y N n (maximalIdeal O) < vertexIdeal x Y u N n := by
    refine lt_of_le_of_ne (fun h hh => excVertex_mem_of_coeff_zero_mem x Y u N n hm h
      ((excVertex_mem_contract x Y N n _ h).1 hh 0)) fun heq => ?_
    have hT : vertexT x Y N n ∈ vertexIdeal x Y u N n :=
      Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl)))
    rw [← heq, excVertex_mem_contract] at hT
    have := hT (Pi.single 0 1)
    simp [vertexT, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single] at this
  have := excVertex_contract_isPrime x Y N n (maximalIdeal O)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h3 : (excVertexContract x Y N n (maximalIdeal O)).height = Order.height (φ Pm) :=
    PrimeSpectrum.height_eq_orderHeight (φ Pm)
  calc ((e + f : ℕ) : ℕ∞) + 1 = Order.height Pm + 1 := by rw [hmh]
    _ ≤ Order.height (φ Pm) + 1 := by gcongr
    _ = (excVertexContract x Y N n (maximalIdeal O)).height + 1 := by rw [h3]
    _ ≤ _ := h2

private theorem excVertex_sum_single (s : Finset ℕ) (D : Fin 1 → ℤ) (a : ℕ → O) :
    ∑ l ∈ s, (AddMonoidAlgebra.single D (a l) : Laurent O 1) =
      AddMonoidAlgebra.single D (∑ l ∈ s, a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.single_zero]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ih, AddMonoidAlgebra.single_add]

private theorem excVertex_weighted_mem (hN : 0 < N) (l : ℕ) (hl : 1 ≤ l) (c : O)
    (hc : c ∈ weightedMonomialIdeal Y (fun j => (((n j : ℚ) / N : ℚ) : ℝ)) l) :
    ∃ z ∈ Ideal.span (Set.range (vertexY x Y N n)),
      (z : Laurent O 1) = AddMonoidAlgebra.single (fun _ => -((N * l : ℕ) : ℤ)) c := by
  classical
  induction hc using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨b, hb, rfl⟩ := hg
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : ∑ j, (b j : ℝ) * ((((n j : ℚ) / N : ℚ)) : ℝ) = ((∑ j, b j * n j : ℕ) : ℝ) / N := by
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hs : N * l ≤ ∑ j, b j * n j := by
      have h1 := hb
      rw [h2, le_div_iff₀ hNr] at h1
      have : ((N * l : ℕ) : ℝ) ≤ ((∑ j, b j * n j : ℕ) : ℝ) := by push_cast at h1 ⊢; linarith
      exact_mod_cast this
    have hb0 : ∃ j₀, b j₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : ∑ j, (b j : ℝ) * ((((n j : ℚ) / N : ℚ)) : ℝ) = 0 := by simp [hcon]
      have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith [hb]
    obtain ⟨j₀, hj₀⟩ := hb0
    refine ⟨(∏ j, vertexY x Y N n j ^ b j) * vertexT x Y N n ^ (∑ j, b j * n j - N * l), ?_, ?_⟩
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self j₀)) _
          (Nat.pos_of_ne_zero hj₀)))
    · rw [Subalgebra.coe_mul, Subalgebra.coe_pow, SubmonoidClass.coe_finsetProd]
      have hY : ∀ j, ((vertexY x Y N n j ^ b j : vertexAlgebra x Y N n) : Laurent O 1) =
          AddMonoidAlgebra.single (b j • fun _ => -(n j : ℤ)) (Y j ^ b j) := by
        intro j
        rw [Subalgebra.coe_pow]
        change AddMonoidAlgebra.single (fun _ => -(n j : ℤ)) (Y j) ^ b j = _
        rw [AddMonoidAlgebra.single_pow]
      simp_rw [hY]
      rw [AddMonoidAlgebra.prod_single]
      change _ * AddMonoidAlgebra.single (Pi.single 0 1) 1 ^ _ = _
      rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
      congr 1
      funext i
      fin_cases i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply]
      simp only [Fin.isValue, nsmul_eq_mul]
      push_cast
      rw [Nat.cast_sub hs]
      push_cast
      simp only [Pi.single_eq_same, mul_one, mul_neg, Finset.sum_neg_distrib]
      ring
  | zero => exact ⟨0, Ideal.zero_mem _, by simp [AddMonoidAlgebra.single_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨z, hz, hzc⟩ := ha
    obtain ⟨z', hz', hzc'⟩ := hb
    exact ⟨z + z', add_mem hz hz', by rw [AddMemClass.coe_add, hzc, hzc', AddMonoidAlgebra.single_add]⟩
  | smul r a _ ha =>
    obtain ⟨z, hz, hzc⟩ := ha
    refine ⟨algebraMap O _ r * z, Ideal.mul_mem_left _ _ hz, ?_⟩
    rw [Subalgebra.coe_mul, hzc, smul_eq_mul]
    change AddMonoidAlgebra.single 0 r * _ = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add]

private theorem excVertex_X_pow_mem (hN : 0 < N) (μ : ℕ) (i : Fin m) (c : ℕ → O)
    (hc : ∀ l, 1 ≤ l → l ≤ μ →
      c l ∈ weightedMonomialIdeal Y (fun j => (((n j : ℚ) / N : ℚ) : ℝ)) l)
    (hrel : x i ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * x i ^ (μ - l) = 0) :
    vertexX x Y N n i ^ μ ∈ Ideal.span (Set.range (vertexY x Y N n)) := by
  classical
  have hK : ∀ l, ∃ z : vertexAlgebra x Y N n, 1 ≤ l → l ≤ μ →
      z ∈ Ideal.span (Set.range (vertexY x Y N n)) ∧
        (z : Laurent O 1) = AddMonoidAlgebra.single (fun _ => -((N * l : ℕ) : ℤ)) (c l) := by
    intro l
    by_cases h : 1 ≤ l ∧ l ≤ μ
    · obtain ⟨z, hz, hzc⟩ := excVertex_weighted_mem x Y N n hN l h.1 (c l) (hc l h.1 h.2)
      exact ⟨z, fun _ _ => ⟨hz, hzc⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose z hz using hK
  set D : Fin 1 → ℤ := fun _ => -((N * μ : ℕ) : ℤ) with hD
  have e : vertexX x Y N n i ^ μ + ∑ l ∈ Finset.Icc 1 μ, z l * vertexX x Y N n i ^ (μ - l) = 0 := by
    apply Subtype.ext
    have h1 : ((vertexX x Y N n i ^ μ : vertexAlgebra x Y N n) : Laurent O 1) =
        AddMonoidAlgebra.single D (x i ^ μ) := by
      rw [Subalgebra.coe_pow]
      change AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) ^ μ = _
      rw [AddMonoidAlgebra.single_pow]
      congr 1
      funext j
      simp only [Pi.smul_apply, hD]
      push_cast
      ring
    have h2 : ∀ l ∈ Finset.Icc 1 μ,
        ((z l * vertexX x Y N n i ^ (μ - l) : vertexAlgebra x Y N n) : Laurent O 1) =
          AddMonoidAlgebra.single D (c l * x i ^ (μ - l)) := by
      intro l hl
      obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.1 hl
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, (hz l hl1 hl2).2]
      change AddMonoidAlgebra.single _ (c l) *
        AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) ^ (μ - l) = _
      rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
      congr 1
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, hD]
      rw [nsmul_eq_mul, Nat.cast_sub hl2]
      push_cast
      ring
    rw [AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl h2,
      excVertex_sum_single, h1, ← AddMonoidAlgebra.single_add, hrel, AddMonoidAlgebra.single_zero]
    rfl
  rw [eq_neg_of_add_eq_zero_left e]
  exact neg_mem (Ideal.sum_mem _ fun l hl =>
    Ideal.mul_mem_right _ _ (hz l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2).1)

private theorem excVertex_ideal_height_le [IsNoetherianRing O] (hN : 0 < N) {μ : ℕ}
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (hrel : ∀ i, ∃ c : ℕ → O, (∀ l, 1 ≤ l → l ≤ μ →
      c l ∈ weightedMonomialIdeal Y (fun j => (((n j : ℚ) / N : ℚ) : ℝ)) l) ∧
        x i ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * x i ^ (μ - l) = 0) :
    (vertexIdeal x Y u N n).height ≤ ((e + f : ℕ) : ℕ∞) + 1 := by
  classical
  have := vertexAlgebra_isNoetherianRing x Y N n
  have hmax := excVertex_ideal_isMaximal x Y u N n hm
  set s : Finset (vertexAlgebra x Y N n) :=
    Finset.univ.image (fun i => algebraMap O (vertexAlgebra x Y N n) (u i)) ∪
      {vertexT x Y N n} ∪ Finset.univ.image (vertexY x Y N n) with hs
  set J : Ideal (vertexAlgebra x Y N n) := Ideal.span (s : Set (vertexAlgebra x Y N n)) with hJ
  have hsJ : ∀ z ∈ s, z ∈ J := fun z hz => Ideal.subset_span hz
  have hYJ : Ideal.span (Set.range (vertexY x Y N n)) ≤ J := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hsJ _ (by simp [hs])
  have hJo : J ≤ vertexIdeal x Y u N n := by
    rw [hJ, Ideal.span_le]
    intro z hz
    simp only [hs, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Finset.coe_singleton, Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at hz
    rcases hz with (⟨i, rfl⟩ | rfl) | ⟨j, rfl⟩
    · exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
    · exact Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl)))
    · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  have hmin : vertexIdeal x Y u N n ∈ J.minimalPrimes := by
    refine ⟨⟨hmax.isPrime, hJo⟩, fun q hq hqo => ?_⟩
    obtain ⟨hqp, hJq⟩ := hq
    rw [vertexIdeal, Ideal.span_le]
    rintro z (((⟨i, rfl⟩ | hz) | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · exact hJq (hsJ _ (by simp [hs]))
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hJq (hsJ _ (by simp [hs]))
    · obtain ⟨c, hc, hc'⟩ := hrel i
      exact hqp.mem_of_pow_mem μ (hJq (hYJ (excVertex_X_pow_mem x Y N n hN μ i c hc hc')))
    · exact hJq (hYJ (Ideal.subset_span ⟨j, rfl⟩))
  have h1 := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes J _ hmin
  have h2 : J.spanRank.toENat ≤ (s.card : ℕ∞) := by
    rw [Submodule.spanRank_toENat_eq_iInf_finset_card]
    exact iInf_le_of_le ⟨s, rfl⟩ le_rfl
  have h3 : s.card ≤ e + f + 1 := by
    have a1 := Finset.card_union_le (Finset.univ.image
      (fun i => algebraMap O (vertexAlgebra x Y N n) (u i)) ∪ {vertexT x Y N n})
      (Finset.univ.image (vertexY x Y N n))
    have a2 := Finset.card_union_le (Finset.univ.image
      (fun i => algebraMap O (vertexAlgebra x Y N n) (u i))) {vertexT x Y N n}
    have a3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin f)))
      (f := fun i => algebraMap O (vertexAlgebra x Y N n) (u i))
    have a4 := Finset.card_image_le (s := (Finset.univ : Finset (Fin e))) (f := vertexY x Y N n)
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at a1 a2 a3 a4
    rw [hs]
    omega
  calc (vertexIdeal x Y u N n).height ≤ (s.card : ℕ∞) := h1.trans h2
    _ ≤ ((e + f : ℕ) : ℕ∞) + 1 := by exact_mod_cast h3

end VertexLocal

section VertexHyperplane

private def excVertexEps (κ : Type*) [Field κ] (e f : ℕ) :
    MvPowerSeries (Option (Fin e ⊕ Fin f)) κ →ₐ[κ] MvPowerSeries (Fin e ⊕ Fin f) κ where
  toRingHom := weightedReesEps κ (Fin e) (Fin f)
  commutes' c := by
    change weightedReesEps κ (Fin e) (Fin f) (algebraMap κ _ c) = algebraMap κ _ c
    rw [weightedReesEps, RingHom.comp_apply]
    change PowerSeries.constantCoeff
      ((MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ) (algebraMap κ _ c)) = _
    rw [AlgEquiv.commutes]
    rfl

private theorem excVertexEps_toRingHom (κ : Type*) [Field κ] (e f : ℕ) :
    (excVertexEps κ e f).toRingHom = weightedReesEps κ (Fin e) (Fin f) := rfl

private theorem excVertexEps_surjective (κ : Type*) [Field κ] (e f : ℕ) :
    Function.Surjective (excVertexEps κ e f) := by
  intro h
  refine ⟨(MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ).symm (PowerSeries.C h), ?_⟩
  change weightedReesEps κ (Fin e) (Fin f) _ = h
  rw [weightedReesEps, RingHom.comp_apply]
  change PowerSeries.constantCoeff ((MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ)
    ((MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ).symm (PowerSeries.C h))) = h
  rw [AlgEquiv.apply_symm_apply, PowerSeries.constantCoeff_C]

private theorem excVertexEps_ker (κ : Type*) [Field κ] (e f : ℕ) :
    RingHom.ker (excVertexEps κ e f).toRingHom = Ideal.span {MvPowerSeries.X none} := by
  ext w
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, excVertexEps_toRingHom, weightedReesEps,
    RingHom.comp_apply]
  change PowerSeries.constantCoeff ((MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ) w) = 0 ↔ _
  rw [← PowerSeries.X_dvd_iff]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ).symm q, ?_⟩
    apply (MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, MvPowerSeries.optionEquivLeft_X_none]
    exact hq
  · rintro ⟨q, rfl⟩
    rw [map_mul, MvPowerSeries.optionEquivLeft_X_none]
    exact dvd_mul_right _ _

private theorem excVertex_linearPart_X_none (κ : Type*) [Field κ] (e f : ℕ) :
    linearPart (MvPowerSeries.X none : MvPowerSeries (Option (Fin e ⊕ Fin f)) κ) ≠ 0 := by
  classical
  rw [linearPart_X]
  intro h
  have := congrFun h none
  simp at this

private theorem excVertex_inv_map_hyperplane_le {N : ℕ} [NeZero N] {σ τ κ ι : Type*} [Fintype σ]
    [Fintype τ] [Field κ] (F : MonicSystem (MvPowerSeries σ κ) ι) (g : Gauge N) (hg : GoodLarge g)
    (hσ : Fintype.card σ ≤ N) (π : MvPowerSeries σ κ →ₐ[κ] MvPowerSeries τ κ)
    (hπ : Function.Surjective π) (h : MvPowerSeries σ κ) (hker : RingHom.ker π = Ideal.span {h})
    (hlin : linearPart h ≠ 0) (hcard : Fintype.card τ + 1 = Fintype.card σ) :
    (F.map π.toRingHom).inv g ≤ F.inv g := by
  obtain ⟨p₀, hp⟩ := hg
  refine le_iInf₂ fun c v => le_iInf fun had => ?_
  obtain ⟨v', had', hlt⟩ := F.hyperplane_restrict g (hp p₀ le_rfl) hσ π hπ h hker hlin hcard had
  refine ((F.map π.toRingHom).inv_le g had').trans (ENNReal.ofReal_le_ofReal ?_)
  rcases hlt with hlt | ⟨heq, -, -⟩
  · exact hlt.le
  · exact heq.le

end VertexHyperplane

section VertexCharZero

private theorem excVertex_isExcellentRing_of_finiteType {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] (h : IsExcellentRing R) : IsExcellentRing S := by
  have := h.1
  obtain ⟨n, f, hf⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType R S)
  exact ⟨Algebra.FiniteType.isNoetherianRing R S,
    Excellent.gRingStable_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)
      (Excellent.gRingStable_quotient _ (Mixed.gRingMixed_mvPolynomial h.2.1 n)),
    Excellent.finiteTypeStable_jTwo h.2.2.1, Excellent.finiteTypeStable_universallyCatenary h.2.2.2⟩

private theorem excVertex_charZero_residueField {k : Type u} [Field k] [CharZero k]
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A] :
    CharZero (ResidueField (Completion A)) :=
  charZero_of_injective_ringHom (f := (IsLocalRing.residue (Completion A)).comp
    ((algebraMap A (Completion A)).comp (algebraMap k A))) (RingHom.injective _)

end VertexCharZero

variable {k : Type u} [Field k] [CharZero k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]
  {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

theorem vertex_lift_projection (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O)
    (hN : 0 < N)
    (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u fun j => (n j : ℚ) / N) :
    ∃ (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
      (F : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) (Fin m)),
      IsReductionProjection (Completion O) φ ∧
      (∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j)) ∧
      (∀ t, φ (MvPowerSeries.X (Sum.inr t)) = algebraMap O (Completion O) (u t)) ∧
      Function.Surjective
        (MvPolynomial.eval₂Hom φ fun i => algebraMap O (Completion O) (x i)) ∧
      IsCharacteristicSystem (Completion O) φ (fun i => algebraMap O (Completion O) (x i)) F ∧
      F.IsOptimal g 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)) ∧
      projectionRank (Completion O) φ = mu O := by
  classical
  obtain ⟨F, σ, hφX, hFw, ⟨hm, hFx⟩, hpsi⟩ :=
    CharZero.exists_optimal_weightedProjection_of_lift g hg hO x Y u (fun j => (n j : ℚ) / N) hL
  have hD : IsClassDD (Completion O) := CharZero.isClassDD_completion hO
  obtain ⟨-, -, -, hdim, -, -, -⟩ := hL
  have hdimD : ringKrullDim (Completion O) = ((e + f : ℕ) : WithBot ℕ∞) :=
    (CharZero.completion_ringKrullDim O).trans hdim
  have hef : e + f ≤ d + 1 := by
    have h2 := hO.dim_le
    rw [hdim] at h2
    exact_mod_cast h2
  have hdimN : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [hdimD]
    exact_mod_cast (by omega : e + f < d + 2)

  set κ := ResidueField (Completion O)
  let ρ : MvPowerSeries (Fin e ⊕ Fin f) κ ≃ₐ[κ] MvPowerSeries (Fin F.n) κ :=
    MvPowerSeries.renameEquiv κ σ.symm
  let φ' : MvPowerSeries (Fin e ⊕ Fin f) κ →+* Completion O := F.φ.comp (ρ : _ →+* _)
  have hρX : ∀ s, ρ (MvPowerSeries.X s) = MvPowerSeries.X (σ.symm s) := fun s =>
    MvPowerSeries.rename_X _ s
  have hφ'X : ∀ s, φ' (MvPowerSeries.X s) = algebraMap O (Completion O) (Sum.elim Y u s) := by
    intro s
    show F.φ (ρ (MvPowerSeries.X s)) = _
    rw [hρX, hφX, Equiv.apply_symm_apply]
  let x' : Fin m → Completion O := fun i => algebraMap O (Completion O) (x i)
  have hx' : ∀ j, F.x j = x' (Fin.cast hm j) := by
    intro j
    have := hFx (Fin.cast hm j)
    simpa using this

  have hproj' : IsProjection (Completion O) φ' := by
    refine ⟨F.isProjection.injective.comp ρ.injective, ⟨fun a ha => ?_⟩, fun c => ?_, ?_⟩
    · have h1 := F.isProjection.isLocalHom.map_nonunit (ρ a) ha
      have h2 := h1.map (ρ.symm : MvPowerSeries (Fin F.n) κ →+* MvPowerSeries (Fin e ⊕ Fin f) κ)
      simpa using h2
    · show IsLocalRing.residue (Completion O) (F.φ (ρ (MvPowerSeries.C c))) = c
      rw [show ρ (MvPowerSeries.C c) = MvPowerSeries.C c from MvPowerSeries.rename_C _ c]
      exact F.isProjection.residue_apply_C c
    · exact F.isProjection.finite.comp (RingHom.Finite.of_surjective _ ρ.surjective)
  have hsurj' : Function.Surjective (MvPolynomial.eval₂Hom φ' x') := by
    intro z
    obtain ⟨q, hq⟩ := F.surjective_eval z
    refine ⟨MvPolynomial.map (ρ.symm : MvPowerSeries (Fin F.n) κ →+* MvPowerSeries (Fin e ⊕ Fin f) κ)
      (MvPolynomial.rename (Fin.cast hm) q), ?_⟩
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, MvPolynomial.eval₂_rename, ← hq,
      MvPolynomial.coe_eval₂Hom]
    congr 1
    · refine RingHom.ext fun v => ?_
      show F.φ (ρ (ρ.symm v)) = F.φ v
      rw [AlgEquiv.apply_symm_apply]
    · funext j
      exact (hx' j).symm

  let sys : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) κ) (Fin m) :=
    { deg := F.system.deg
      f := fun i => (F.system.f (Fin.cast hm.symm i)).map
        (ρ.symm : MvPowerSeries (Fin F.n) κ →+* MvPowerSeries (Fin e ⊕ Fin f) κ)
      monic := fun i => (F.system.monic _).map _
      natDegree_eq := fun i => by
        rw [(F.system.monic _).natDegree_map, F.system.natDegree_eq]
      deg_pos := F.system.deg_pos }
  have hdomV : IsDomain (MvPowerSeries (Fin e ⊕ Fin f) κ) := NoZeroDivisors.to_isDomain _
  have hdomV' : IsDomain (MvPowerSeries (Fin F.n) κ) := NoZeroDivisors.to_isDomain _
  let algρ : Algebra (MvPowerSeries (Fin e ⊕ Fin f) κ) (MvPowerSeries (Fin F.n) κ) :=
    (ρ : MvPowerSeries (Fin e ⊕ Fin f) κ →+* MvPowerSeries (Fin F.n) κ).toAlgebra
  have hinjρ : Function.Injective
      (algebraMap (MvPowerSeries (Fin e ⊕ Fin f) κ) (MvPowerSeries (Fin F.n) κ)) := ρ.injective
  have hbijρ : Function.Bijective
      (algebraMap (MvPowerSeries (Fin e ⊕ Fin f) κ) (MvPowerSeries (Fin F.n) κ)) := ρ.bijective
  have hrankchar : projectionRank (Completion O) F.φ = projectionRank (Completion O) φ' ∧
      ∀ z, projectionCharpoly (Completion O) F.φ z =
        (projectionCharpoly (Completion O) φ' z).map (ClassDDTransport.fracMap hinjρ) := by
    let _ : Algebra (MvPowerSeries (Fin e ⊕ Fin f) κ) (Completion O) := φ'.toAlgebra
    let _ : Algebra (MvPowerSeries (Fin F.n) κ) (Completion O) := F.φ.toAlgebra
    have _ : IsScalarTower (MvPowerSeries (Fin e ⊕ Fin f) κ) (MvPowerSeries (Fin F.n) κ)
        (Completion O) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hA : Module.Finite (MvPowerSeries (Fin e ⊕ Fin f) κ) (Completion O) := hproj'.finite
    have hA' : Module.Finite (MvPowerSeries (Fin F.n) κ) (Completion O) := F.isProjection.finite
    let β : Completion O ≃ₐ[MvPowerSeries (Fin e ⊕ Fin f) κ] Completion O :=
      { RingEquiv.refl (Completion O) with commutes' := fun _ => rfl }
    refine ⟨ClassDDTransport.genericRank_eq_of_bijective hbijρ β, fun z => ?_⟩
    rw [projectionCharpoly, projectionCharpoly, dif_pos hA', dif_pos hA]
    exact ClassDDTransport.genericCharpoly_eq_of_bijective hbijρ β z
  have hchar' : IsCharacteristicSystem (Completion O) φ' x' sys := by
    refine ⟨F.isCharacteristicSystem.deg_eq.trans hrankchar.1, fun i => ?_⟩
    apply Polynomial.map_injective _ (ClassDDTransport.fracMap hinjρ).injective
    rw [← hrankchar.2, show x' i = F.x (Fin.cast hm.symm i) from (hFx i).symm,
      ← F.isCharacteristicSystem.map_eq]
    show Polynomial.map _ (Polynomial.map _ ((F.system.f (Fin.cast hm.symm i)).map _)) = _
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun v => ?_
    simp only [RingHom.comp_apply]
    rw [ClassDDTransport.fracMap_algebraMap]
    exact congrArg (algebraMap (MvPowerSeries (Fin F.n) κ) (FractionRing (MvPowerSeries (Fin F.n) κ)))
      (ρ.apply_symm_apply v)

  have hredF := LocalInvariant.isReductionProjection_of_admissible hD F.isProjection F.surjective_eval
    F.isCharacteristicSystem F.admissible
  have hPI : projectionIdeal (Completion O) φ' = projectionIdeal (Completion O) F.φ := by
    unfold projectionIdeal
    congr 1
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨σ.symm s, by show F.φ (MvPowerSeries.X (σ.symm s)) = F.φ (ρ (MvPowerSeries.X s)); rw [hρX]⟩
    · rintro ⟨t, rfl⟩
      refine ⟨σ t, ?_⟩
      show F.φ (ρ (MvPowerSeries.X (σ t))) = F.φ (MvPowerSeries.X t)
      rw [hρX, Equiv.symm_apply_apply]
  have hred' : IsReductionProjection (Completion O) φ' :=
    ⟨hproj', by rw [hPI]; exact hredF.exists_reduction⟩

  have hFw' : ∀ s, F.w s = vertexWeightZero (f := f) n N (σ s) := by
    intro s
    rw [hFw]
    rcases σ s with j | t
    · simp [vertexWeightZero]
    · simp [vertexWeightZero]
  have hFwc : F.w = vertexWeightZero (f := f) n N ∘ σ := funext hFw'

  have hmapIdeal : ∀ (l : ℝ) (a : MvPowerSeries (Fin F.n) κ),
      a ∈ (Centre.standard F.w F.w_nonneg).ideal l →
      ρ.symm a ∈ (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)).ideal l := by
    intro l a ha
    have h1 := Ideal.mem_map_of_mem
      (ρ.symm : MvPowerSeries (Fin F.n) κ →+* MvPowerSeries (Fin e ⊕ Fin f) κ) ha
    rw [Centre.ideal, Ideal.map_span] at h1
    refine (Ideal.span_mono ?_) h1
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨b.mapDomain σ, ?_, ?_⟩
    · show l ≤ exponentWeight (vertexWeightZero n N) (b.mapDomain σ)
      have hw : exponentWeight (vertexWeightZero (f := f) n N) (b.mapDomain σ) =
          exponentWeight F.w b := by
        unfold exponentWeight
        rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finsupp.mapDomain_apply_of_injective σ.injective, hFw']
      rw [hw]
      exact hb
    · show familyMonomial MvPowerSeries.X (b.mapDomain σ) =
        ρ.symm (familyMonomial MvPowerSeries.X b)
      unfold familyMonomial
      rw [map_prod, ← Equiv.prod_comp σ]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [map_pow, Finsupp.mapDomain_apply_of_injective σ.injective]
      congr 1
      show MvPowerSeries.X (σ s) = MvPowerSeries.rename (σ.symm.symm) (MvPowerSeries.X s)
      rw [MvPowerSeries.rename_X]
      rfl
  have hadm' : sys.Admissible 0
      (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)) := by
    refine ⟨fun t => ?_, fun i l hl1 hl2 => ?_⟩
    · show vertexWeightZero n N t ≤ 1
      rw [← Equiv.apply_symm_apply σ t, ← hFw']
      exact F.admissible.1 _
    · have h0 := F.admissible.2 (Fin.cast hm.symm i) l hl1 hl2
      simp only [Pi.zero_apply, Polynomial.taylor_zero] at h0 ⊢
      show ((F.system.f (Fin.cast hm.symm i)).map _).coeff (F.system.deg - l) ∈ _
      rw [Polynomial.coeff_map]
      exact hmapIdeal _ _ h0
  have := excVertex_charZero_residueField (k := k) O
  have hinv := CharZero.ClassDD.inv_eq_inv hD g hg hdimN hred' hsurj' hchar'
  have hopt : sys.IsOptimal g 0
      (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)) := by
    refine ⟨hadm', ?_⟩
    rw [← hinv]
    show ENNReal.ofReal (g.psi (vertexWeightZero n N)) = inv g O
    rw [← hpsi, hFwc, LocalInvariant.psi_comp_equiv]
  refine ⟨φ', sys, hred', fun j => ?_, fun t => ?_, hsurj', hchar', hopt,
    ClassDD.projectionRank_eq_mu hD hred'⟩
  · rw [hφ'X]
    rfl
  · rw [hφ'X]
    rfl

set_option maxHeartbeats 4000000 in

theorem vertex_projection (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (d : WithBot ℕ∞)) (hμ : 1 < mu O) (hN : 0 < N)
    (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u fun j => (n j : ℚ) / N)
    (o : Ideal (vertexAlgebra x Y N n)) [o.IsPrime]
    (ho : o = Ideal.span (Set.range (fun i => algebraMap O (vertexAlgebra x Y N n) (u i)) ∪
      {vertexT x Y N n} ∪ Set.range (vertexX x Y N n) ∪ Set.range (vertexY x Y N n)))
    [IsNoetherianRing (vertexAlgebra x Y N n)] :
    ∃ (φ : MvPowerSeries (Option (Fin e ⊕ Fin f))
          (ResidueField (Completion (Localization.AtPrime o))) →+*
        Completion (Localization.AtPrime o))
      (F : MonicSystem (MvPowerSeries (Option (Fin e ⊕ Fin f))
        (ResidueField (Completion (Localization.AtPrime o)))) (Fin m))
      (F₀ : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f)
        (ResidueField (Completion (Localization.AtPrime o)))) (Fin m)),
      IsProjection (Completion (Localization.AtPrime o)) φ ∧
      φ (MvPowerSeries.X none) = vertexMap o (vertexT x Y N n) ∧
      (∀ j, φ (MvPowerSeries.X (some (Sum.inl j))) = vertexMap o (vertexY x Y N n j)) ∧
      (∀ t, φ (MvPowerSeries.X (some (Sum.inr t))) =
        vertexMap o (algebraMap O (vertexAlgebra x Y N n) (u t))) ∧
      Function.Surjective (MvPolynomial.eval₂Hom φ fun i => vertexMap o (vertexX x Y N n i)) ∧
      IsCharacteristicSystem (Completion (Localization.AtPrime o)) φ
        (fun i => vertexMap o (vertexX x Y N n i)) F ∧
      F.Admissible 0 (Centre.standard (vertexWeight n N) (vertexWeight_nonneg n N)) ∧
      projectionRank (Completion (Localization.AtPrime o)) φ = mu O ∧
      F₀.IsOptimal g 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)) ∧
      F.map (weightedReesEps (ResidueField (Completion (Localization.AtPrime o))) (Fin e) (Fin f)) =
        F₀.initialSystem (vertexWeightZero n N) := by
  classical
  obtain ⟨φV, F, hred, hY, hu, hsurj, hchar, hopt, hrank⟩ :=
    vertex_lift_projection x Y u N n g hg hO hN hL
  have hD : IsClassDD (Completion O) := CharZero.isClassDD_completion hO
  have htf := LocalInvariant.admissibleFacts_isTorsionFreeVia hD hred.isProjection
  have hn : ∀ j, 0 < n j := fun j => by
    have h := (hL.1 j).1
    have : (0 : ℚ) < n j := by
      by_contra hle
      push Not at hle
      have : (n j : ℚ) / N ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _)
      linarith
    exact_mod_cast this
  have hm := hL.2.1
  have ho' : o = vertexIdealO x Y u N n := ho
  letI : Algebra (weightedReesRing (ResidueField (Completion O)) (Fin f) n) (vertexAlgebraE x Y N n) :=
    (vertexRToE x Y N n φV hY).toAlgebra
  have hfin := vertexRees_finite x Y u N n φV hred.isProjection htf hY hu hsurj F hchar hopt.1 hN hn
  have hadj := vertexRees_adjoin_eq_top x Y u N n φV hred.isProjection htf hY hu hsurj F hchar hopt.1 hN hn
  obtain ⟨hrk, hcp⟩ :=
    vertexRees_rank_charpoly x Y u N n φV hred.isProjection htf hY hu hsurj F hchar hopt.1 hN hn
  obtain ⟨Ψ, hΨ⟩ :=
    vertex_completion_tensor x Y u N n φV hred.isProjection htf hY hu hsurj F hchar hopt.1 hN hn hm o ho'
  obtain ⟨χ, hχT, hχY, hχU, hχV⟩ :=
    weightedRees_adicCompletion_equiv (κ := ResidueField (Completion O)) (υ := Fin f) (e := n) hn
  obtain ⟨G, hGdeg, hG⟩ := vertex_scaled_exists n N hN F hopt.1
  obtain ⟨hGadm, hGinit⟩ := vertex_scaled_admissible_initialSystem n N hN F hopt.1 G hGdeg hG
  letI : IsDomain (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) :=
    NoZeroDivisors.to_isDomain _
  haveI hRnoeth : IsNoetherianRing (weightedReesRing (ResidueField (Completion O)) (Fin f) n) :=
    weightedReesRing_isNoetherianRing (Fin f)
  haveI := hfin
  have hRE : Function.Injective (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
      (vertexAlgebraE x Y N n)) :=
    excVertex_vertexRToE_injective x Y N n φV hred.isProjection.injective hY
  have hI : weightedReesIdeal (ResidueField (Completion O)) (Fin f) n ≠ ⊤ := by
    intro h
    have h1 : (1 : weightedReesRing (ResidueField (Completion O)) (Fin f) n) ∈
        weightedReesIdeal (ResidueField (Completion O)) (Fin f) n := h ▸ Submodule.mem_top
    have := weightedReesPhi_constantCoeff h1
    simp at this
  have htm : ∀ r : weightedReesRing (ResidueField (Completion O)) (Fin f) n,
      (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
        (AdicCompletion (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n)
          (weightedReesRing (ResidueField (Completion O)) (Fin f) n)) r ⊗ₜ[weightedReesRing
            (ResidueField (Completion O)) (Fin f) n] (1 : vertexAlgebraE x Y N n)) =
        (1 : AdicCompletion (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n)
          (weightedReesRing (ResidueField (Completion O)) (Fin f) n)) ⊗ₜ[weightedReesRing
            (ResidueField (Completion O)) (Fin f) n] vertexRToE x Y N n φV hY r := fun r => by
    rw [excVertex_algebraMap_tmul, RingHom.algebraMap_toAlgebra]
  have hmem : ∀ z ∈ vertexIdealO x Y u N n,
      vertexMap o z ∈ maximalIdeal (Completion (Localization.AtPrime o)) := by
    intro z hz
    rw [← ho'] at hz
    exact excVertex_vertexMap_mem x Y N n o z hz
  have hT : Ψ (χ.symm (MvPowerSeries.X none) ⊗ₜ 1) = vertexMap o (vertexT x Y N n) := by
    rw [show χ.symm (MvPowerSeries.X none) = AdicCompletion.of _ _
      (weightedReesT (ResidueField (Completion O)) (Fin f) n) from (χ.symm_apply_eq.mpr hχT.symm)]
    rw [show AdicCompletion.of _ _ (weightedReesT (ResidueField (Completion O)) (Fin f) n) =
      algebraMap _ _ (weightedReesT (ResidueField (Completion O)) (Fin f) n) from rfl, htm,
      excVertex_vertexRToE_T, hΨ]
  have hYv : ∀ s, Ψ (χ.symm (MvPowerSeries.X (some (Sum.inl s))) ⊗ₜ 1) =
      vertexMap o (vertexY x Y N n s) := fun s => by
    rw [show χ.symm (MvPowerSeries.X (some (Sum.inl s))) = AdicCompletion.of _ _
      (weightedReesY (ResidueField (Completion O)) (Fin f) n s) from (χ.symm_apply_eq.mpr (hχY s).symm)]
    rw [show AdicCompletion.of _ _ (weightedReesY (ResidueField (Completion O)) (Fin f) n s) =
      algebraMap _ _ (weightedReesY (ResidueField (Completion O)) (Fin f) n s) from rfl, htm,
      excVertex_vertexRToE_Y, hΨ]
  have hUv : ∀ t, Ψ (χ.symm (MvPowerSeries.X (some (Sum.inr t))) ⊗ₜ 1) =
      vertexMap o (algebraMap O (vertexAlgebra x Y N n) (u t)) := fun t => by
    rw [show χ.symm (MvPowerSeries.X (some (Sum.inr t))) = AdicCompletion.of _ _
      (weightedReesU (ResidueField (Completion O)) (Fin f) n t) from (χ.symm_apply_eq.mpr (hχU t).symm)]
    rw [show AdicCompletion.of _ _ (weightedReesU (ResidueField (Completion O)) (Fin f) n t) =
      algebraMap _ _ (weightedReesU (ResidueField (Completion O)) (Fin f) n t) from rfl, htm,
      excVertex_vertexRToE_U x Y u N n φV hY hu, hΨ]
  have hXv : ∀ i, Ψ (1 ⊗ₜ vertexX (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) N n i) = vertexMap o (vertexX x Y N n i) :=
    fun i => by rw [← excVertex_vertexToE_X, hΨ]
  have hX : ∀ s, Ψ (χ.symm (MvPowerSeries.X s) ⊗ₜ 1) ∈
      maximalIdeal (Completion (Localization.AtPrime o)) := by
    rintro (_ | s | t)
    · rw [hT]
      exact hmem _ (Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl))))
    · rw [hYv]
      exact hmem _ (Ideal.subset_span (Or.inr ⟨s, rfl⟩))
    · rw [hUv]
      exact hmem _ (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨t, rfl⟩))))
  have hxm : ∀ i, Ψ (1 ⊗ₜ vertexX (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) N n i) ∈
        maximalIdeal (Completion (Localization.AtPrime o)) := fun i => by
    rw [hXv]
    exact hmem _ (Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
  obtain ⟨j, φ, hφj, hproj, hsurj', hrank', hcp'⟩ :=
    projection_of_completedTensor hRE _ hI χ Ψ _ hadj hX hxm

  let αs : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) ≃+*
      MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime o))) :=
    RingEquiv.ofRingHom (MvPowerSeries.map j.toRingHom) (MvPowerSeries.map j.symm.toRingHom)
      (RingHom.ext fun a => MvPowerSeries.ext fun b => by simp)
      (RingHom.ext fun a => MvPowerSeries.ext fun b => by simp)
  have hαs : αs.toRingHom = MvPowerSeries.map j.toRingHom := rfl
  have hc0 : ∀ {τ : Type} (h : MvPowerSeries τ (ResidueField (Completion O)) →+*
      MvPowerSeries τ (ResidueField (Completion (Localization.AtPrime o)))),
      (fun i : Fin m => h ((0 : Fin m → MvPowerSeries τ (ResidueField (Completion O))) i)) = 0 :=
    fun h => funext fun i => by simp
  refine ⟨φ, G.map (MvPowerSeries.map j.toRingHom), F.map (MvPowerSeries.map j.toRingHom), hproj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hφj (MvPowerSeries.X none)
    rw [MvPowerSeries.map_X] at h1
    rw [h1, hT]
  · intro s
    have h1 := hφj (MvPowerSeries.X (some (Sum.inl s)))
    rw [MvPowerSeries.map_X] at h1
    rw [h1, hYv]
  · intro t
    have h1 := hφj (MvPowerSeries.X (some (Sum.inr t)))
    rw [MvPowerSeries.map_X] at h1
    rw [h1, hUv]
  · have e1 : (fun i => vertexMap o (vertexX x Y N n i)) = fun i => Ψ (1 ⊗ₜ vertexX
        (fun i => algebraMap O (Completion O) (x i)) (fun j => algebraMap O (Completion O) (Y j)) N n i) :=
      funext fun i => (hXv i).symm
    rw [e1]
    exact hsurj'
  · refine ⟨?_, fun i => ?_⟩
    · rw [MonicSystem.map_deg, hGdeg, hrank', hrk]
    · letI : IsDomain (MvPowerSeries (Option (Fin e ⊕ Fin f))
          (ResidueField (Completion (Localization.AtPrime o)))) := NoZeroDivisors.to_isDomain _
      haveI : IsHausdorff (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n)
          (weightedReesRing (ResidueField (Completion O)) (Fin f) n) := by
        refine ⟨fun z hz => ?_⟩
        have hmem' : z ∈ ⨅ k : ℕ, weightedReesIdeal (ResidueField (Completion O)) (Fin f) n ^ k := by
          refine (Submodule.mem_iInf _).2 fun k => ?_
          have := hz k
          rw [SModEq.zero] at this
          simpa using this
        rwa [Ideal.iInf_pow_eq_bot_of_isDomain _ hI, Ideal.mem_bot] at hmem'
      have hinjR : Function.Injective (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
          (AdicCompletion (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n)
            (weightedReesRing (ResidueField (Completion O)) (Fin f) n))) :=
        AdicCompletion.of_injective _ _
      let αo : MvPowerSeries (Option (Fin e ⊕ Fin f)) (ResidueField (Completion O)) ≃+*
          MvPowerSeries (Option (Fin e ⊕ Fin f)) (ResidueField (Completion (Localization.AtPrime o))) :=
        RingEquiv.ofRingHom (MvPowerSeries.map j.toRingHom) (MvPowerSeries.map j.symm.toRingHom)
          (RingHom.ext fun a => MvPowerSeries.ext fun b => by simp)
          (RingHom.ext fun a => MvPowerSeries.ext fun b => by simp)
      have hinj : Function.Injective ((algebraMap (MvPowerSeries (Option (Fin e ⊕ Fin f))
          (ResidueField (Completion (Localization.AtPrime o)))) (FractionRing (MvPowerSeries
            (Option (Fin e ⊕ Fin f)) (ResidueField (Completion (Localization.AtPrime o)))))).comp
          ((MvPowerSeries.map j.toRingHom).comp (χ.toRingHom.comp
            (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
              (AdicCompletion (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n)
                (weightedReesRing (ResidueField (Completion O)) (Fin f) n)))))) :=
        (IsFractionRing.injective _ _).comp (αo.injective.comp (χ.injective.comp hinjR))
      have hΛ := fun r => IsFractionRing.lift_algebraMap (K := FractionRing
        (weightedReesRing (ResidueField (Completion O)) (Fin f) n)) hinj r
      rw [← hXv i, hcp' _ hΛ i]
      have ht0 : algebraMap (MvPowerSeries (Option (Fin e ⊕ Fin f))
          (ResidueField (Completion (Localization.AtPrime o)))) (FractionRing (MvPowerSeries
            (Option (Fin e ⊕ Fin f)) (ResidueField (Completion (Localization.AtPrime o)))))
              (MvPowerSeries.X none) ≠ 0 := by
        intro h
        have h2 := (IsFractionRing.injective _ _) (h.trans (map_zero _).symm)
        have h3 := congrArg (MvPowerSeries.coeff (Finsupp.single none 1)) h2
        simp at h3
      rw [MonicSystem.map_f]
      refine (excVertex_scaled _ _ _ (fun a => MvPowerSeries.map j.toRingHom
          (MvPowerSeries.subst (weightedReesSubstVars (ResidueField (Completion O)) (Fin f) n) a))
        (fun a => ?_) (MvPowerSeries.X none) _ ?_ ht0 N F.deg (F.f i) ((G.f i).map
          (MvPowerSeries.map j.toRingHom)) (F.natDegree_eq i).le ?_ (fun l hl => ?_) _ (hcp i)).symm
      · rw [RingHom.comp_apply, hΛ]
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        rw [show χ (algebraMap _ _ (algebraMap _ (weightedReesRing (ResidueField (Completion O)) (Fin f) n) a)) =
          MvPowerSeries.subst (weightedReesSubstVars (ResidueField (Completion O)) (Fin f) n) a from hχV a]
      · rw [hΛ]
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        rw [show χ (algebraMap _ _ (weightedReesT (ResidueField (Completion O)) (Fin f) n)) =
          MvPowerSeries.X none from hχT, MvPowerSeries.map_X]
      · rw [Polynomial.natDegree_map_eq_of_injective αo.injective, G.natDegree_eq i, hGdeg]
      · rw [Polynomial.coeff_map, hG i l hl, map_mul, map_pow, MvPowerSeries.map_X]
  · obtain ⟨v', hvY, hvw, -, hv⟩ := G.transport_admissible_map j.toRingHom hGadm
    have hv' : v' = Centre.standard (vertexWeight n N) (vertexWeight_nonneg n N) := by
      obtain ⟨Yv, wv, hP, hnn⟩ := v'
      simp only at hvY hvw
      subst hvw
      have : Yv = MvPowerSeries.X := by
        rw [hvY]
        funext s
        simp [Centre.standard]
      subst this
      rfl
    rw [hv', hc0] at hv
    exact hv
  · rw [hrank', hrk, hchar.deg_eq, hrank]
  · obtain ⟨v', hvY, hvw, -, hv⟩ := F.transport_admissible_map j.toRingHom hopt.1
    have hv' : v' = Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N) := by
      obtain ⟨Yv, wv, hP, hnn⟩ := v'
      simp only at hvY hvw
      subst hvw
      have : Yv = MvPowerSeries.X := by
        rw [hvY]
        funext s
        simp [Centre.standard]
      subst this
      rfl
    rw [hv', hc0] at hv
    refine ⟨hv, ?_⟩
    rw [← hαs, F.inv_map_ringEquiv αs (Equiv.refl _) g]
    exact hopt.2
  · have hcomm : (weightedReesEps (ResidueField (Completion (Localization.AtPrime o))) (Fin e) (Fin f)).comp
        (MvPowerSeries.map j.toRingHom) =
        (MvPowerSeries.map j.toRingHom).comp (weightedReesEps (ResidueField (Completion O)) (Fin e) (Fin f)) := by
      ext a b
      simp only [RingHom.comp_apply, weightedReesEps_coeff, MvPowerSeries.coeff_map]
    rw [MonicSystem.map_map, hcomm, ← MonicSystem.map_map, hGinit,
      MonicSystem.transport_initialSystem_map]

theorem vertexIdeal_isPrime_and_eftLocal (g : Gauge (d + 2)) (hO : Excellent.ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (d : WithBot ℕ∞)) (hN : 0 < N)
    (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u fun j => (n j : ℚ) / N) :
    ∃ _ : (vertexIdeal x Y u N n).IsPrime,
      Excellent.ExcLocal k d (Localization.AtPrime (vertexIdeal x Y u N n)) ∧
        ringKrullDim (Localization.AtPrime (vertexIdeal x Y u N n)) = ringKrullDim O + 1 := by
  have hm := hL.2.1
  have hdimO := hL.2.2.2.1
  have := hO.isDomain
  have hmax := excVertex_ideal_isMaximal x Y u N n hm
  have hprime := hmax.isPrime
  refine ⟨hprime, ?_⟩
  have hheight : (vertexIdeal x Y u N n).height = ((e + f : ℕ) : ℕ∞) + 1 :=
    le_antisymm (excVertex_ideal_height_le x Y u N n hN hm hL.2.2.2.2.2.2)
      (excVertex_ideal_height_ge x Y u N n hm hdimO)
  have hdimE : ringKrullDim (Localization.AtPrime (vertexIdeal x Y u N n)) = ringKrullDim O + 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (vertexIdeal x Y u N n)
      (Localization.AtPrime (vertexIdeal x Y u N n)), hheight, hdimO]
    norm_cast
  have hft : Algebra.FiniteType O (vertexAlgebra x Y N n) := by
    classical
    have hfin : Set.Finite ({Laurent.tau 0} ∪
        Set.range (fun i => Laurent.monomial (fun _ => -(N : ℤ)) (x i)) ∪
        Set.range (fun j => Laurent.monomial (fun _ => -(n j : ℤ)) (Y j)) : Set (Laurent O 1)) :=
      ((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)
    have hfg : (vertexAlgebra x Y N n).FG := by
      unfold vertexAlgebra
      rw [← hfin.coe_toFinset]
      exact Subalgebra.fg_adjoin_finset _
    exact (Subalgebra.fg_iff_finiteType _).mp hfg
  have hexc : IsExcellentRing (vertexAlgebra x Y N n) :=
    excVertex_isExcellentRing_of_finiteType hO.excellent
  refine ⟨⟨inferInstance, inferInstance,
    Excellent.isExcellentRing_localization (vertexIdeal x Y u N n).primeCompl _ hexc, ?_, ?_⟩, hdimE⟩
  · rw [hdimE]
    have h1 : ringKrullDim O + 1 ≤ (d : WithBot ℕ∞) + 1 := by gcongr
    exact h1.trans (le_of_eq (by norm_cast))
  · obtain ⟨s, hs⟩ := hO.infinite_field
    refine ⟨algebraMap O _ s, fun p hp => ?_⟩
    rw [Polynomial.aeval_algebraMap_apply]
    exact (hs p hp).map _

theorem vertex_io_eq (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (d : WithBot ℕ∞)) (hμ : 1 < mu O) (hN : 0 < N)
    (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u fun j => (n j : ℚ) / N)
    [(vertexIdeal x Y u N n).IsPrime] [IsNoetherianRing (vertexAlgebra x Y N n)] :
    io g (Localization.AtPrime (vertexIdeal x Y u N n)) = io g O ∧
      centre g (Localization.AtPrime (vertexIdeal x Y u N n)) =
        (Ideal.span (Set.range (vertexX x Y N n) ∪ Set.range (vertexY x Y N n))).map
          (algebraMap (vertexAlgebra x Y N n) (Localization.AtPrime (vertexIdeal x Y u N n))) := by
  classical
  obtain ⟨_, hEFT, -⟩ := vertexIdeal_isPrime_and_eftLocal x Y u N n g hO hdim hN hL
  have hD : IsClassDD (Completion (Localization.AtPrime (vertexIdeal x Y u N n))) :=
    CharZero.isClassDD_completion hEFT
  haveI := excVertex_charZero_residueField (k := k) (Localization.AtPrime (vertexIdeal x Y u N n))
  have hdimN : ringKrullDim (Completion (Localization.AtPrime (vertexIdeal x Y u N n))) <
      ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [CharZero.completion_ringKrullDim (Localization.AtPrime (vertexIdeal x Y u N n))]
    exact lt_of_le_of_lt hEFT.dim_le (by exact_mod_cast (by omega : d + 1 < d + 2))
  have hef : e + f ≤ d := by
    have h1 : ((e + f : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := hL.2.2.2.1 ▸ hdim
    exact_mod_cast h1
  have hσ : Fintype.card (Fin e ⊕ Fin f) ≤ d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hσ₁ : Fintype.card (Fin e ⊕ Fin f) + 1 ≤ d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hσ' : Fintype.card (Option (Fin e ⊕ Fin f)) ≤ d + 2 := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨φ, F, F₀, hproj, -, hφY, -, hsurj, hchar, hadm, hrank, hopt₀, hinit⟩ :=
    vertex_projection x Y u N n g hg hO hdim hμ hN hL (vertexIdeal x Y u N n) rfl
  have hred := LocalInvariant.isReductionProjection_of_admissible hD hproj hsurj hchar hadm

  have hmu : mu (Localization.AtPrime (vertexIdeal x Y u N n)) = mu O := by
    change ClassDD.mu _ = _
    rw [← ClassDD.projectionRank_eq_mu hD hred, hrank]

  have hψ₀ : ENNReal.ofReal (g.psi (vertexWeightZero (f := f) n N)) = inv g O := by
    obtain ⟨F', σ', -, hw', -, hψ'⟩ :=
      CharZero.exists_optimal_weightedProjection_of_lift g hg hO x Y u _ hL
    have hcomp : F'.w = vertexWeightZero (f := f) n N ∘ σ' := by
      funext s
      rw [hw' s, Function.comp_apply]
      rcases σ' s with j | t <;> rfl
    rw [← hψ', hcomp, LocalInvariant.psi_comp_equiv]
  have hψ : g.psi (vertexWeight (f := f) n N) = g.psi (vertexWeightZero (f := f) n N) :=
    MonicSystem.transport_psi_option_zero g hσ₁ _
  have hinvF : ClassDD.inv (Completion (Localization.AtPrime (vertexIdeal x Y u N n))) g =
      F.inv g := CharZero.ClassDD.inv_eq_inv hD g hg hdimN hred hsurj hchar
  have hle : F.inv g ≤ inv g O := by
    refine (F.inv_le g hadm).trans (le_of_eq ?_)
    change ENNReal.ofReal (g.psi (vertexWeight (f := f) n N)) = _
    rw [hψ, hψ₀]
  have hge : inv g O ≤ F.inv g := by
    have h1 := excVertex_inv_map_hyperplane_le F g hg hσ' (excVertexEps _ e f)
      (excVertexEps_surjective _ e f) (MvPowerSeries.X none) (excVertexEps_ker _ e f)
      (excVertex_linearPart_X_none _ e f) (by simp [Fintype.card_option])
    rw [excVertexEps_toRingHom, hinit,
      CharZero.MonicSystem.inv_initialSystem F₀ g hg hσ _ _ hopt₀, ← hopt₀.2] at h1
    change ENNReal.ofReal (g.psi (vertexWeightZero (f := f) n N)) ≤ _ at h1
    rw [hψ₀] at h1
    exact h1
  have hinv : inv g (Localization.AtPrime (vertexIdeal x Y u N n)) = inv g O := by
    change ClassDD.inv _ g = _
    rw [hinvF]
    exact le_antisymm hle hge
  refine ⟨?_, ?_⟩
  · change ioValue (mu _) (inv g _) = ioValue (mu O) (inv g O)
    rw [hmu, hinv]

  have hoptF : F.IsOptimal g 0 (Centre.standard (vertexWeight n N) (vertexWeight_nonneg n N)) := by
    refine ⟨hadm, ?_⟩
    change ENNReal.ofReal (g.psi (vertexWeight (f := f) n N)) = _
    rw [hψ, hψ₀]
    exact (le_antisymm hle hge).symm
  have hP := CharZero.ClassDD.pStar_eq hD g hg hdimN hred hsurj hchar hoptF
  have hpos : ∀ j, (0 : ℝ) < (((n j : ℚ) / N : ℚ) : ℝ) := fun j => by
    exact_mod_cast (hL.1 j).1
  have hplus : (Centre.standard (vertexWeight (f := f) n N) (vertexWeight_nonneg n N)).plusIdeal.map φ =
      Ideal.span (Set.range fun j => vertexMap (vertexIdeal x Y u N n) (vertexY x Y N n j)) := by
    rw [Centre.plusIdeal, Ideal.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      rcases s with _ | (j | t)
      · exact absurd hs (by simp [Centre.plusIndices, Centre.standard, vertexWeight])
      · exact ⟨j, (hφY j).symm⟩
      · exact absurd hs (by simp [Centre.plusIndices, Centre.standard, vertexWeight, vertexWeightZero])
    · rintro ⟨j, rfl⟩
      refine ⟨MvPowerSeries.X (some (Sum.inl j)), ⟨some (Sum.inl j), ?_, rfl⟩, hφY j⟩
      change 0 < vertexWeight (f := f) n N (some (Sum.inl j))
      exact hpos j
  have hx0 : (Set.range fun i => vertexMap (vertexIdeal x Y u N n) (vertexX x Y N n i) -
      φ ((0 : Fin m → MvPowerSeries (Option (Fin e ⊕ Fin f))
        (ResidueField (Completion (Localization.AtPrime (vertexIdeal x Y u N n))))) i)) =
      Set.range fun i => vertexMap (vertexIdeal x Y u N n) (vertexX x Y N n i) := by
    simp
  rw [hx0, hplus, ← Ideal.span_union] at hP
  have hJ : Ideal.span ((Set.range fun i => vertexMap (vertexIdeal x Y u N n) (vertexX x Y N n i)) ∪
      Set.range fun j => vertexMap (vertexIdeal x Y u N n) (vertexY x Y N n j)) =
      ((Ideal.span (Set.range (vertexX x Y N n) ∪ Set.range (vertexY x Y N n))).map
        (algebraMap (vertexAlgebra x Y N n) (Localization.AtPrime (vertexIdeal x Y u N n)))).map
          (algebraMap (Localization.AtPrime (vertexIdeal x Y u N n))
            (Completion (Localization.AtPrime (vertexIdeal x Y u N n)))) := by
    rw [Ideal.map_map, Ideal.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl
  rw [hJ] at hP
  change (ClassDD.pStar _ g).comap _ = _
  rw [hP]
  have := hD.isNoetherianRing
  exact flatLocal_comap_map_eq _

theorem vertex_io_lt (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (d : WithBot ℕ∞)) (hμ : 1 < mu O) (hN : 0 < N)
    (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u fun j => (n j : ℚ) / N)
    [(vertexIdeal x Y u N n).IsPrime] [IsNoetherianRing (vertexAlgebra x Y N n)]
    (hdesc : DescentAt g (Localization.AtPrime (vertexIdeal x Y u N n)))
    (q₁ : Ideal (vertexAlgebra x Y N n)) [q₁.IsPrime] (hq₁ : q₁ ≤ vertexIdeal x Y u N n)
    (hxy : ¬ ((∀ i, vertexX x Y N n i ∈ q₁) ∧ ∀ j, vertexY x Y N n j ∈ q₁)) :
    io g O < io g (Localization.AtPrime q₁) := by
  obtain ⟨hio, hcen⟩ := vertex_io_eq x Y u N n g hg hO hdim hμ hN hL
  obtain ⟨hle, hiff⟩ := io_atPrime_le_of_le g q₁ (vertexIdeal x Y u N n) hq₁ hdesc
  rw [← hio]
  refine lt_of_le_of_ne hle fun heq => hxy ?_
  have hc := hiff.mp heq.symm
  rw [hcen] at hc
  have hdisj : Disjoint ((vertexIdeal x Y u N n).primeCompl : Set (vertexAlgebra x Y N n))
      (q₁ : Set (vertexAlgebra x Y N n)) := by
    rw [Set.disjoint_left]
    intro a ha haq
    exact ha (hq₁ haq)
  have hcomap : (q₁.map (algebraMap (vertexAlgebra x Y N n)
      (Localization.AtPrime (vertexIdeal x Y u N n)))).comap
      (algebraMap (vertexAlgebra x Y N n) (Localization.AtPrime (vertexIdeal x Y u N n))) = q₁ :=
    IsLocalization.under_map_of_isPrime_disjoint (vertexIdeal x Y u N n).primeCompl _
      inferInstance hdisj
  have hmem : ∀ z ∈ Set.range (vertexX x Y N n) ∪ Set.range (vertexY x Y N n), z ∈ q₁ := by
    intro z hz
    rw [← hcomap, Ideal.mem_comap]
    exact hc (Ideal.mem_map_of_mem _ (Ideal.subset_span hz))
  exact ⟨fun i => hmem _ (Or.inl ⟨i, rfl⟩), fun j => hmem _ (Or.inr ⟨j, rfl⟩)⟩

end LargeCharacteristic.CharZero

end
