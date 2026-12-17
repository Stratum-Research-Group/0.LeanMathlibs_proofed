import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesProperties
universe u

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

open MvPowerSeries

namespace SubstSeries.Dimension

section

variable {K L : Type*} [CommRing K] [CommRing L]

def blockDiagOne {a : ℕ} (A' : Matrix (Fin a) (Fin a) K) : Matrix (Fin (a + 1)) (Fin (a + 1)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A' 0 0 1)

theorem blockDiagOne_castSucc_castSucc {a : ℕ} (A' : Matrix (Fin a) (Fin a) K) (i j : Fin a) :
    blockDiagOne A' i.castSucc j.castSucc = A' i j := by
  simp [blockDiagOne, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castSucc]

theorem blockDiagOne_castSucc_last {a : ℕ} (A' : Matrix (Fin a) (Fin a) K) (i : Fin a) :
    blockDiagOne A' i.castSucc (Fin.last a) = 0 := by
  simp [blockDiagOne, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last]

theorem blockDiagOne_map {a : ℕ} (A' : Matrix (Fin a) (Fin a) K) (f : K →+* L) : (blockDiagOne A').map f = blockDiagOne (A'.map f) := by
  ext i j
  simp only [blockDiagOne, Matrix.reindex_apply, Matrix.map_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;>
    simp [Matrix.one_apply, apply_ite f]

theorem isUnit_blockDiagOne {a : ℕ} (A' : Matrix (Fin a) (Fin a) K) (h : IsUnit A') : IsUnit (blockDiagOne A') := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  simpa [blockDiagOne, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁] using h

end

section

variable {Ω : Type u} [NontriviallyNormedField Ω]

private theorem substAlgHom_congr {σ τ : Type*} {a b : σ → MvPowerSeries τ Ω} (ha : HasSubst a)
    (hb : HasSubst b) (h : a = b) (f : MvPowerSeries σ Ω) :
    substAlgHom (R := Ω) ha f = substAlgHom hb f := by
  subst h; rfl

private theorem substAlgHom_C {σ τ : Type*} {a : σ → MvPowerSeries τ Ω} (ha : HasSubst a) (c : Ω) :
    substAlgHom (R := Ω) ha (C c) = C c := by
  have := (substAlgHom (R := Ω) ha).commutes c
  simpa [MvPowerSeries.algebraMap_apply] using this

theorem linearSubst_linearSubst {a : ℕ} (M N : Matrix (Fin a) (Fin a) Ω) (f : MvPowerSeries (Fin a) Ω) :
    linearSubst M (linearSubst N f) = linearSubst (N * M) f := by
  unfold linearSubst
  rw [substAlgHom_comp_substAlgHom_apply]
  refine substAlgHom_congr _ _ ?_ f
  funext s
  simp only [map_sum, map_mul, substAlgHom_C, substAlgHom_X, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem linearSubst_one {a : ℕ} (f : MvPowerSeries (Fin a) Ω) : linearSubst (1 : Matrix (Fin a) (Fin a) Ω) f = f := by
  unfold linearSubst
  rw [substAlgHom_congr _ HasSubst.X (by funext i; simp [Matrix.one_apply]) f, substAlgHom_apply, subst_self]
  rfl

theorem embedFirstVars_eq_rename {d a : ℕ} (h : d ≤ a) (g : MvPowerSeries (Fin d) Ω) :
    embedFirstVars h g = rename (Fin.castLEEmb h) g := by
  rw [rename_eq_subst, embedFirstVars, substAlgHom_apply]
  rfl

theorem embedFirstVars_refl {a : ℕ} (g : MvPowerSeries (Fin a) Ω) : embedFirstVars (le_refl a) g = g := by
  unfold embedFirstVars
  rw [substAlgHom_congr _ HasSubst.X (by funext i; simp) g, substAlgHom_apply, subst_self]
  rfl

theorem embedFirstVars_embedFirstVars {d b a : ℕ} (h1 : d ≤ b) (h2 : b ≤ a) (g : MvPowerSeries (Fin d) Ω) :
    embedFirstVars h2 (embedFirstVars h1 g) = embedFirstVars (h1.trans h2) g := by
  unfold embedFirstVars
  rw [substAlgHom_comp_substAlgHom_apply]
  refine substAlgHom_congr _ _ ?_ g
  funext i
  rw [substAlgHom_X]
  simp

theorem embedFirstVars_linearSubst {a : ℕ} (A' : Matrix (Fin a) (Fin a) Ω) (g : MvPowerSeries (Fin a) Ω) :
    embedFirstVars (Nat.le_succ a) (linearSubst A' g) = linearSubst (blockDiagOne A') (embedFirstVars (Nat.le_succ a) g) := by
  unfold embedFirstVars linearSubst
  rw [substAlgHom_comp_substAlgHom_apply, substAlgHom_comp_substAlgHom_apply]
  refine substAlgHom_congr _ _ ?_ g
  funext i
  simp only [map_sum, map_mul, substAlgHom_C, substAlgHom_X]
  rw [Fin.sum_univ_castSucc]
  have hi : Fin.castLE (Nat.le_succ a) i = i.castSucc := rfl
  simp only [hi, blockDiagOne_castSucc_castSucc, blockDiagOne_castSucc_last, map_zero, zero_mul, add_zero]
  rfl

noncomputable def coeffLastVar {a : ℕ} (r : MvPowerSeries (Fin (a + 1)) Ω) (j : ℕ) : MvPowerSeries (Fin a) Ω :=
  fun m => MvPowerSeries.coeff (Finsupp.embDomain Fin.castSuccEmb m + Finsupp.single (Fin.last a) j) r

variable {F₁ : Subfield Ω}

open scoped Classical in
theorem coeff_rename_embedding {σ τ R : Type*} [CommSemiring R] (e : σ ↪ τ) (p : MvPowerSeries σ R)
    (x : τ →₀ ℕ) :
    coeff x (rename e p) =
      if h : ∀ t, t ∉ Set.range e → x t = 0 then coeff (x.comapDomain e e.injective.injOn) p else 0 := by
  split_ifs with h
  · have hx : Finsupp.embDomain e (x.comapDomain e e.injective.injOn) = x := by
      ext t
      by_cases ht : t ∈ Set.range e
      · obtain ⟨s, rfl⟩ := ht
        simp [Finsupp.embDomain_apply_self]
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ ht, h t ht]
    conv_lhs => rw [← hx]
    exact coeff_embDomain_rename e p _
  · apply coeff_rename_eq_zero
    rintro ⟨y, hy⟩
    apply h
    intro t ht
    rw [← hy, ← Finsupp.embDomain_eq_mapDomain]
    exact Finsupp.embDomain_of_notMem_range _ _ _ ht

theorem coeff_substPoint {F₁ : Subfield Ω} {k a : ℕ} (y : Fin k → Ω) (G : MvPowerSeries (Fin k ⊕ Fin a) F₁)
    (m : Fin a →₀ ℕ) :
    coeff m (substPoint F₁ y G) =
      ∑' n : Fin k →₀ ℕ, ((coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G : F₁) : Ω) *
        ∏ i, y i ^ n i := rfl

theorem castLE_le_succ_eq_castSucc {a : ℕ} (i : Fin a) : Fin.castLE (Nat.le_succ a) i = i.castSucc := rfl

theorem coeff_embedFirstVars_mul_X_last_pow {a : ℕ} (s : MvPowerSeries (Fin a) Ω) (j : ℕ) (m : Fin (a + 1) →₀ ℕ) :
    coeff m (embedFirstVars (Nat.le_succ a) s * X (Fin.last a) ^ j) =
      if m (Fin.last a) = j then coeff (m.comapDomain Fin.castSucc (Fin.castSucc_injective a).injOn) s
      else 0 := by
  rw [X_pow_eq, coeff_mul_monomial, embedFirstVars_eq_rename]
  by_cases h1 : Finsupp.single (Fin.last a) j ≤ m
  · rw [if_pos h1, mul_one, coeff_rename_embedding]
    by_cases h2 : m (Fin.last a) = j
    · rw [if_pos h2, dif_pos]
      · refine congrArg (fun x => coeff x s) ?_
        ext i
        simp [Finsupp.comapDomain_apply, castLE_le_succ_eq_castSucc, Finsupp.single_apply,
          (Fin.castSucc_ne_last i), (Fin.castSucc_ne_last i).symm]
      · intro t ht
        have : t = Fin.last a := by
          by_contra hne
          exact ht ⟨t.castPred hne, by simp [castLE_le_succ_eq_castSucc]⟩
        subst this
        simp [h2]
    · rw [if_neg h2, dif_neg]
      intro H
      have := H (Fin.last a) (by
        rintro ⟨i, hi⟩
        exact Fin.castSucc_ne_last i (by simpa [castLE_le_succ_eq_castSucc] using hi))
      rw [Finsupp.single_le_iff] at h1
      simp at this
      omega
  · rw [if_neg h1, if_neg]
    intro h2
    exact h1 (Finsupp.single_le_iff.2 h2.ge)

theorem eq_sum_coeffLastVar_mul_X_pow {a : ℕ} (r : MvPowerSeries (Fin (a + 1)) Ω) (D : ℕ) (hr : DegreeLtInLastVar r D) :
    r = ∑ j ∈ Finset.range D, embedFirstVars (Nat.le_succ a) (coeffLastVar r j) * X (Fin.last a) ^ j := by
  ext m
  rw [map_sum]
  simp_rw [coeff_embedFirstVars_mul_X_last_pow]
  by_cases hlt : m (Fin.last a) < D
  · rw [Finset.sum_eq_single_of_mem (m (Fin.last a)) (Finset.mem_range.2 hlt)
      (fun j _ hj => if_neg (Ne.symm hj)), if_pos rfl]
    show coeff m r = coeff (Finsupp.embDomain Fin.castSuccEmb
      (m.comapDomain Fin.castSucc (Fin.castSucc_injective a).injOn) +
        Finsupp.single (Fin.last a) (m (Fin.last a))) r
    symm
    refine congrArg (fun x => coeff x r) ?_
    ext t
    induction t using Fin.lastCases with
    | last =>
      rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range]
      · simp
      · rintro ⟨i, hi⟩
        exact Fin.castSucc_ne_last i hi
    | cast i =>
      rw [Finsupp.add_apply]
      have : (Fin.castSucc i : Fin (a + 1)) = Fin.castSuccEmb i := rfl
      rw [this, Finsupp.embDomain_apply_self]
      simp [Finsupp.single_apply, (Fin.castSucc_ne_last i).symm]
  · rw [Finset.sum_eq_zero, hr m (by omega)]
    intro j hj
    rw [if_neg]
    have := Finset.mem_range.1 hj
    omega

theorem memIntegralSubstSeries_embedFirstVars {d a : ℕ} (h : d ≤ a) {g : MvPowerSeries (Fin d) Ω} (hg : MemIntegralSubstSeries F₁ g) :
    MemIntegralSubstSeries F₁ (embedFirstVars h g) := by
  obtain ⟨k, y, G, hy, rfl⟩ := hg
  refine ⟨k, y, rename (Function.Embedding.sumMap (Function.Embedding.refl (Fin k)) (Fin.castLEEmb h)) G,
    hy, ?_⟩
  rw [embedFirstVars_eq_rename]
  ext m
  rw [coeff_rename_embedding, coeff_substPoint]
  split_ifs with hm
  · rw [coeff_substPoint]
    congr 1
    funext n
    rw [coeff_rename_embedding, dif_pos]
    · congr 4
      ext x
      rcases x with i | i <;> simp [Finsupp.comapDomain_apply]
    · intro t ht
      rcases t with i | i
      · exact absurd ⟨Sum.inl i, rfl⟩ ht
      · simp only [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
        apply hm
        rintro ⟨j, rfl⟩
        exact ht ⟨Sum.inr j, rfl⟩
  · symm
    refine (tsum_congr fun n => ?_).trans tsum_zero
    rw [coeff_rename_embedding, dif_neg]
    · simp
    · intro H
      apply hm
      intro t ht
      have := H (Sum.inr t) (by
        rintro ⟨s, hs⟩
        rcases s with i | i
        · simp at hs
        · simp at hs
          exact ht ⟨i, hs⟩)
      simpa using this

theorem memIntegralSubstSeries_coeffLastVar {a : ℕ} {r : MvPowerSeries (Fin (a + 1)) Ω} (hr : MemIntegralSubstSeries F₁ r) (j : ℕ) :
    MemIntegralSubstSeries F₁ (coeffLastVar r j) := by
  obtain ⟨k, y, G, hy, rfl⟩ := hr
  let G' : MvPowerSeries (Fin k ⊕ Fin a) F₁ := fun x => coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm
    ((Finsupp.sumFinsuppEquivProdFinsupp x).1,
      Finsupp.embDomain Fin.castSuccEmb (Finsupp.sumFinsuppEquivProdFinsupp x).2 +
        Finsupp.single (Fin.last a) j)) G
  refine ⟨k, y, G', hy, ?_⟩
  ext m
  rw [coeff_substPoint]
  show coeff _ (substPoint F₁ y G) = _
  rw [coeff_substPoint]
  congr 1
  funext n
  have hG' : coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m)) G' = coeff
      (Finsupp.sumFinsuppEquivProdFinsupp.symm
        (n, Finsupp.embDomain Fin.castSuccEmb m + Finsupp.single (Fin.last a) j)) G := by
    show coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm
      ((Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (n, m))).1, _)) G = _
    rw [Equiv.apply_symm_apply]
  rw [hG']

theorem memSubstSeries_embedFirstVars {d a : ℕ} (h : d ≤ a) {g : MvPowerSeries (Fin d) Ω} (hg : MemSubstSeries F₁ g) :
    MemSubstSeries F₁ (embedFirstVars h g) := by
  obtain ⟨c, g', hg', rfl⟩ := hg
  exact ⟨c, _, memIntegralSubstSeries_embedFirstVars h hg', by simp⟩

end

section

variable {R S : Type*} [CommRing R] [CommRing S]

def PrimeChainLengthLE (R : Type*) [CommRing R] (n : ℕ) : Prop := ∀ p : LTSeries (PrimeSpectrum R), p.length ≤ n

theorem primeChainLengthLE_of_isIntegral [Algebra R S] [Algebra.IsIntegral R S] {n : ℕ} (h : PrimeChainLengthLE R n) :
    PrimeChainLengthLE S n := by
  intro p
  have hmono : StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
    intro P Q hPQ
    have h1 : P.asIdeal < Q.asIdeal := hPQ
    have h2 := Ideal.IsIntegral.comap_lt_comap (R := R) h1
    exact h2
  simpa using h (p.map _ hmono)

theorem exists_ltSeries_length_eq_of_isIntegral [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) (p : LTSeries (PrimeSpectrum R)) :
    ∃ p' : LTSeries (PrimeSpectrum S), p'.length = p.length := by
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) p.head.asIdeal ⊥ (by
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot, ← map_zero (algebraMap R S)] at hx
    rw [hinj hx]
    exact zero_mem _)
  have := hQ
  have : Q.LiesOver p.head.asIdeal := ⟨hQc.symm⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp p Q
  exact ⟨L, hL⟩

theorem primeChainLengthLE_zero_of_isField (h : IsField R) : PrimeChainLengthLE R 0 := by
  intro p
  by_contra hne
  have hpos : 0 < p.length := by omega
  have hlt : p (Fin.castSucc ⟨0, hpos⟩) < p (Fin.succ ⟨0, hpos⟩) := p.step ⟨0, hpos⟩
  obtain ⟨-, x, hx1, hx0⟩ := SetLike.lt_iff_le_and_exists.mp
    (show (p (Fin.castSucc ⟨0, hpos⟩)).asIdeal < (p (Fin.succ ⟨0, hpos⟩)).asIdeal from hlt)
  have hx : x ≠ 0 := fun h0 => hx0 (h0 ▸ zero_mem _)
  obtain ⟨y, hy⟩ := h.mul_inv_cancel hx
  have h1 : (1 : R) ∈ (p (Fin.succ ⟨0, hpos⟩)).asIdeal := hy ▸ Ideal.mul_mem_right y _ hx1
  exact (p (Fin.succ ⟨0, hpos⟩)).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem primeChainLengthLE_succ {n : ℕ} (H : ∀ f : R, f ≠ 0 → PrimeChainLengthLE (R ⧸ Ideal.span {f}) n) :
    PrimeChainLengthLE R (n + 1) := by
  intro p
  by_contra hne
  have hpos : 0 < p.length := by omega
  have hlt : p (Fin.castSucc ⟨0, hpos⟩) < p (Fin.succ ⟨0, hpos⟩) := p.step ⟨0, hpos⟩
  obtain ⟨-, x, hx1, hx0⟩ := SetLike.lt_iff_le_and_exists.mp
    (show (p (Fin.castSucc ⟨0, hpos⟩)).asIdeal < (p (Fin.succ ⟨0, hpos⟩)).asIdeal from hlt)
  have hx : x ≠ 0 := fun h0 => hx0 (h0 ▸ zero_mem _)
  let I := Ideal.span {x}
  have hmem : ∀ j : Fin (p.length - 1 + 1), I ≤ (p ⟨j.val + 1, by omega⟩).asIdeal := by
    intro j
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have hle : p (Fin.succ ⟨0, hpos⟩) ≤ p ⟨j.val + 1, by omega⟩ :=
      p.monotone (by simp [Fin.le_def])
    exact hle hx1
  have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have hker : ∀ j : Fin (p.length - 1 + 1),
      RingHom.ker (Ideal.Quotient.mk I) ≤ (p ⟨j.val + 1, by omega⟩).asIdeal := by
    intro j
    rw [Ideal.mk_ker]
    exact hmem j
  have hcm : ∀ j : Fin (p.length - 1 + 1),
      ((p ⟨j.val + 1, by omega⟩).asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) =
        (p ⟨j.val + 1, by omega⟩).asIdeal := by
    intro j
    rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.mpr (hker j)
  let q : LTSeries (PrimeSpectrum (R ⧸ I)) := LTSeries.mk (p.length - 1)
    (fun j => ⟨(p ⟨j.val + 1, by omega⟩).asIdeal.map (Ideal.Quotient.mk I),
      by
        have := (p ⟨j.val + 1, by omega⟩).isPrime
        exact Ideal.map_isPrime_of_surjective hsurj (hker j)⟩)
    (by
      intro j k hjk
      have hpp : p ⟨j.val + 1, by omega⟩ < p ⟨k.val + 1, by omega⟩ :=
        p.strictMono (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hjk; omega))
      have hpp' : (p ⟨j.val + 1, by omega⟩).asIdeal < (p ⟨k.val + 1, by omega⟩).asIdeal := hpp
      show (p ⟨j.val + 1, by omega⟩).asIdeal.map (Ideal.Quotient.mk I) <
        (p ⟨k.val + 1, by omega⟩).asIdeal.map (Ideal.Quotient.mk I)
      refine lt_of_le_of_ne (Ideal.map_mono hpp'.le) (fun heq => hpp'.ne ?_)
      rw [← hcm j, ← hcm k, heq])
  have h1 := H x hx q
  have hl : q.length = p.length - 1 := rfl
  omega

end

section

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {F₁ : Subfield Ω}

theorem memSubstSeries_of_memIntegralSubstSeries {a : ℕ} {f : MvPowerSeries (Fin a) Ω} (hf : MemIntegralSubstSeries F₁ f) : MemSubstSeries F₁ f :=
  ⟨1, f, hf, by simp⟩

theorem memSubstSeries_smul {a : ℕ} (c : Ω) {f : MvPowerSeries (Fin a) Ω} (hf : MemSubstSeries F₁ f) : MemSubstSeries F₁ (c • f) := by
  obtain ⟨c', g, hg, rfl⟩ := hf
  exact ⟨c * c', g, hg, by rw [smul_smul]⟩

theorem map_coe_mul {a : ℕ} (A B : Matrix (Fin a) (Fin a) F₁) :
    (A * B).map ((↑) : F₁ → Ω) = A.map ((↑) : F₁ → Ω) * B.map ((↑) : F₁ → Ω) :=
  Matrix.map_mul (f := F₁.subtype)

theorem map_coe_one {a : ℕ} : (1 : Matrix (Fin a) (Fin a) F₁).map ((↑) : F₁ → Ω) = 1 :=
  Matrix.map_one _ (by simp) (by simp)

variable (hS : SubstSeriesIsSubring F₁) (hLin : LinearSubstPreserves F₁)
include hS hLin

noncomputable def linearChangeInclRingHom {d a : ℕ} (h : d ≤ a) (A : Matrix (Fin a) (Fin a) F₁) (hA : IsUnit A) :
    substSeries F₁ hS d →+* substSeries F₁ hS a where
  toFun x := ⟨linearSubst (A.map (↑)) (embedFirstVars h x.1), (hLin a A hA _).1 (memSubstSeries_embedFirstVars h x.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem coe_linearChangeInclRingHom_apply {d a : ℕ} (h : d ≤ a) (A : Matrix (Fin a) (Fin a) F₁) (hA : IsUnit A) (x : substSeries F₁ hS d) :
    (linearChangeInclRingHom hS hLin h A hA x : MvPowerSeries (Fin a) Ω) = linearSubst (A.map (↑)) (embedFirstVars h x.1) := rfl

theorem linearChangeInclRingHom_refl_one_apply {a : ℕ} (x : substSeries F₁ hS a) : linearChangeInclRingHom hS hLin le_rfl 1 isUnit_one x = x :=
  Subtype.ext (by rw [coe_linearChangeInclRingHom_apply, map_coe_one, linearSubst_one, embedFirstVars_refl])

theorem isField_substSeries_zero : IsField (substSeries F₁ hS 0) := by
  have hC : ∀ x : substSeries F₁ hS 0, (x : MvPowerSeries (Fin 0) Ω) = C (constantCoeff (x : MvPowerSeries (Fin 0) Ω)) := by
    intro x
    ext m
    have hm : m = 0 := Subsingleton.elim _ _
    subst hm
    simp
  refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, fun {x} hx => ?_⟩
  · have := congrArg (fun y : substSeries F₁ hS 0 => constantCoeff (y : MvPowerSeries (Fin 0) Ω)) h
    simp at this
  · set c := constantCoeff (x : MvPowerSeries (Fin 0) Ω)
    have hc : c ≠ 0 := fun h0 => hx (Subtype.ext (by rw [hC x]; simp [c, h0]))
    have hmem : MemSubstSeries F₁ (C c⁻¹ : MvPowerSeries (Fin 0) Ω) := by
      have := memSubstSeries_smul c⁻¹ ((hS 0).2.1)
      simpa [MvPowerSeries.smul_eq_C_mul] using this
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    show (x : MvPowerSeries (Fin 0) Ω) * C c⁻¹ = 1
    rw [hC x, ← map_mul, mul_inv_cancel₀ hc, map_one]

theorem primeChainLengthLE_substSeries_zero : PrimeChainLengthLE (substSeries F₁ hS 0) 0 := primeChainLengthLE_zero_of_isField (isField_substSeries_zero hS hLin)

theorem exists_finite_generators_mod_of_ne_zero (hC : ContainsConstantsAndVariables F₁) (hDiv : WeierstrassDivisionExists F₁) (hPrep : WeierstrassPreparation F₁) {a : ℕ} (f : substSeries F₁ hS (a + 1)) (hf : f ≠ 0) :
    ∃ (B : Matrix (Fin (a + 1)) (Fin (a + 1)) F₁) (hB' : IsUnit B) (n : ℕ) (w : Fin n → substSeries F₁ hS (a + 1)),
      ∀ r : substSeries F₁ hS (a + 1), ∃ (q : substSeries F₁ hS (a + 1)) (b : Fin n → substSeries F₁ hS a),
        r = q * f + ∑ i, linearChangeInclRingHom hS hLin (Nat.le_succ a) B hB' (b i) * w i := by
  have hLin' := hLin
  obtain ⟨c, A, H, D, hc, hA, hgo, hred, hreg⟩ :=
    hPrep a f.1 f.2 (fun h => hf (Subtype.ext h))
  obtain ⟨u, rfl⟩ := hA
  set B : Matrix (Fin (a + 1)) (Fin (a + 1)) F₁ := ↑u⁻¹ with hBdef
  have hBu : IsUnit B := (u⁻¹).isUnit
  have inv1 : ∀ g, linearSubst (B.map ((↑) : F₁ → Ω)) (linearSubst ((u : Matrix _ _ F₁).map ((↑) : F₁ → Ω)) g) = g := by
    intro g
    rw [linearSubst_linearSubst, ← map_coe_mul, hBdef, Units.mul_inv, map_coe_one, linearSubst_one]
  have hX : ∀ j : ℕ, MemSubstSeries F₁ (X (Fin.last a) ^ j : MvPowerSeries (Fin (a + 1)) Ω) := fun j =>
    (substSeries F₁ hS (a + 1)).pow_mem (memSubstSeries_of_memIntegralSubstSeries ((hC (a + 1)).2.2 (Fin.last a))) j
  refine ⟨B, hBu, D, fun j => ⟨linearSubst (B.map (↑)) (X (Fin.last a) ^ (j : ℕ)), (hLin' _ B hBu _).1 (hX j)⟩, ?_⟩
  intro r
  obtain ⟨cr, r0, hr0, hσr⟩ := (hLin' _ (u : Matrix _ _ F₁) u.isUnit r.1).1 r.2
  obtain ⟨q0, rem, hq0, hrem, hdeg, hdiv⟩ := hDiv a _ r0 H D hgo hr0 hred hreg
  refine ⟨⟨c • linearSubst (B.map (↑)) (cr • q0),
      memSubstSeries_smul c ((hLin' _ B hBu _).1 (memSubstSeries_smul cr (memSubstSeries_of_memIntegralSubstSeries hq0)))⟩,
    fun j => ⟨cr • coeffLastVar rem j, memSubstSeries_smul cr (memSubstSeries_of_memIntegralSubstSeries (memIntegralSubstSeries_coeffLastVar hrem j))⟩, Subtype.ext ?_⟩
  have e1 : r.1 = linearSubst (B.map (↑)) (linearSubst ((u : Matrix _ _ F₁).map (↑)) r.1) := (inv1 _).symm
  rw [hσr, hdiv, eq_sum_coeffLastVar_mul_X_pow rem D hdeg] at e1
  simp only [Subring.coe_add, Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, coe_linearChangeInclRingHom_apply]
  rw [e1]
  simp only [smul_add, map_add, map_smul, map_mul, map_sum, inv1, Finset.smul_sum, embedFirstVars_eq_rename]
  rw [Finset.sum_range]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c cr]

theorem exists_ringHom_finite_quotient_span_singleton (hC : ContainsConstantsAndVariables F₁) (hDiv : WeierstrassDivisionExists F₁) (hPrep : WeierstrassPreparation F₁) {a : ℕ} (f : substSeries F₁ hS (a + 1))
    (hf : f ≠ 0) :
    ∃ ψ : substSeries F₁ hS a →+* substSeries F₁ hS (a + 1), ((Ideal.Quotient.mk (Ideal.span {f})).comp ψ).Finite := by
  classical
  obtain ⟨B, hB', n, w, hK⟩ := exists_finite_generators_mod_of_ne_zero hS hLin hC hDiv hPrep f hf
  refine ⟨linearChangeInclRingHom hS hLin (Nat.le_succ a) B hB', ?_⟩
  letI : Algebra (substSeries F₁ hS a) (substSeries F₁ hS (a + 1) ⧸ Ideal.span {f}) :=
    ((Ideal.Quotient.mk (Ideal.span {f})).comp (linearChangeInclRingHom hS hLin (Nat.le_succ a) B hB')).toAlgebra
  show Module.Finite _ _
  refine ⟨⟨Finset.univ.image (fun i => Ideal.Quotient.mk (Ideal.span {f}) (w i)), ?_⟩⟩
  rw [eq_top_iff]
  rintro t -
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨q, b, hr⟩ := hK r
  have : Ideal.Quotient.mk (Ideal.span {f}) r = ∑ i, b i • Ideal.Quotient.mk (Ideal.span {f}) (w i) := by
    rw [hr, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f), mul_zero,
      zero_add, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    rfl
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem isNoetherianRing_substSeries (hC : ContainsConstantsAndVariables F₁) (hDiv : WeierstrassDivisionExists F₁) (hPrep : WeierstrassPreparation F₁) :
    ∀ a, IsNoetherianRing (substSeries F₁ hS a) := by
  intro a
  induction a with
  | zero =>
    refine ⟨fun I => ?_⟩
    by_cases hI : I = ⊥
    · rw [hI]; exact Submodule.fg_bot
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨y, hy⟩ := (isField_substSeries_zero hS hLin).mul_inv_cancel hx0
      have : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hx ⟨⟨x, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩
      rw [this]
      exact Module.finite_def.mp inferInstance
  | succ a ih =>
    refine ⟨fun I => ?_⟩
    by_cases hI : I = ⊥
    · rw [hI]; exact Submodule.fg_bot
    obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨ψ, hψ⟩ := exists_ringHom_finite_quotient_span_singleton hS hLin hC hDiv hPrep f hf0
    letI : Algebra (substSeries F₁ hS a) (substSeries F₁ hS (a + 1) ⧸ Ideal.span {f}) :=
      ((Ideal.Quotient.mk (Ideal.span {f})).comp ψ).toAlgebra
    haveI : Module.Finite (substSeries F₁ hS a) (substSeries F₁ hS (a + 1) ⧸ Ideal.span {f}) := hψ
    haveI : IsNoetherian (substSeries F₁ hS a) (substSeries F₁ hS (a + 1) ⧸ Ideal.span {f}) :=
      isNoetherian_of_isNoetherianRing_of_finite _ _
    haveI : IsNoetherianRing (substSeries F₁ hS (a + 1) ⧸ Ideal.span {f}) :=
      isNoetherian_of_tower (substSeries F₁ hS a) inferInstance
    refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (f := Ideal.Quotient.mk (Ideal.span {f}))
      (IsNoetherian.noetherian _) ?_ Ideal.Quotient.mk_surjective
    rw [Ideal.mk_ker, inf_eq_right.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hfI)]
    exact Submodule.fg_span_singleton f

theorem hasDimension_of_linearChangeInclRingHom {a d : ℕ} (q : Ideal (substSeries F₁ hS a)) (h : d ≤ a) (A : Matrix (Fin a) (Fin a) F₁) (hA : IsUnit A)
    (hinj : ∀ x : substSeries F₁ hS d, linearChangeInclRingHom hS hLin h A hA x ∈ q → x = 0)
    {ι : Type u} [Fintype ι] (w : ι → substSeries F₁ hS a)
    (hspan : ∀ f : substSeries F₁ hS a, ∃ b : ι → substSeries F₁ hS d, f - ∑ i, linearChangeInclRingHom hS hLin h A hA (b i) * w i ∈ q) :
    HasDimension hS q d := by
  classical
  refine ⟨h, A, hA, ?_, Finset.univ.image w, fun f => ?_⟩
  · intro g hg x hx hxq
    have := hinj ⟨g, hg⟩ (by convert hxq using 1; exact Subtype.ext hx.symm)
    exact congrArg Subtype.val this
  · obtain ⟨b, hb⟩ := hspan f
    let bb : substSeries F₁ hS a → substSeries F₁ hS d := fun e => ∑ i ∈ Finset.univ.filter (fun i => w i = e), b i
    refine ⟨fun e => (bb e).1, fun e => linearChangeInclRingHom hS hLin h A hA (bb e), fun e => (bb e).2, fun e => rfl, ?_⟩
    convert hb using 2
    rw [Finset.sum_image' (fun i => linearChangeInclRingHom hS hLin h A hA (b i) * w i)]
    intro i _
    simp only [bb, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]

theorem exists_linearChangeInclRingHom_of_hasDimension {a d : ℕ} {q : Ideal (substSeries F₁ hS a)} (hd : HasDimension hS q d) :
    ∃ (h : d ≤ a) (A : Matrix (Fin a) (Fin a) F₁) (hA : IsUnit A),
      (∀ x : substSeries F₁ hS d, linearChangeInclRingHom hS hLin h A hA x ∈ q → x = 0) ∧
      ∃ s : Finset (substSeries F₁ hS a), ∀ f : substSeries F₁ hS a, ∃ b : substSeries F₁ hS a → substSeries F₁ hS d,
        f - ∑ x ∈ s, linearChangeInclRingHom hS hLin h A hA (b x) * x ∈ q := by
  obtain ⟨h, A, hA, hinj, s, hs⟩ := hd
  refine ⟨h, A, hA, fun x hx => Subtype.ext (hinj x.1 x.2 _ rfl hx), s, fun f => ?_⟩
  obtain ⟨c, y, hc, hy, hf⟩ := hs f
  have hyx : ∀ x, y x = linearChangeInclRingHom hS hLin h A hA ⟨c x, hc x⟩ := fun x => Subtype.ext (hy x)
  refine ⟨fun x => ⟨c x, hc x⟩, ?_⟩
  simp only [hyx] at hf
  exact hf

theorem exists_injective_finite_of_hasDimension {a d : ℕ} {q : Ideal (substSeries F₁ hS a)} (hd : HasDimension hS q d) :
    ∃ φ : substSeries F₁ hS d →+* substSeries F₁ hS a ⧸ q, Function.Injective φ ∧ φ.Finite := by
  classical
  obtain ⟨h, A, hA, hinj, s, hs⟩ := exists_linearChangeInclRingHom_of_hasDimension hS hLin hd
  refine ⟨(Ideal.Quotient.mk q).comp (linearChangeInclRingHom hS hLin h A hA), ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    exact hinj x (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  · letI := ((Ideal.Quotient.mk q).comp (linearChangeInclRingHom hS hLin h A hA)).toAlgebra
    show Module.Finite _ _
    refine ⟨⟨s.image (Ideal.Quotient.mk q), ?_⟩⟩
    rw [eq_top_iff]
    rintro t -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨b, hb⟩ := hs f
    have h1 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    rw [map_sub, sub_eq_zero, map_sum] at h1
    rw [h1]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [map_mul]
    exact Submodule.smul_mem _ (b x) (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)))

theorem isMaximal_of_hasDimension_zero {a : ℕ} (q : Ideal (substSeries F₁ hS a)) (hq : q.IsPrime) (hd : HasDimension hS q 0) : q.IsMaximal := by
  obtain ⟨φ, -, hfin⟩ := exists_injective_finite_of_hasDimension hS hLin hd
  letI := φ.toAlgebra
  haveI : Module.Finite (substSeries F₁ hS 0) (substSeries F₁ hS a ⧸ q) := hfin
  haveI := hq
  exact Ideal.Quotient.maximal_of_isField q (isField_of_isIntegral_of_isField' (R := substSeries F₁ hS 0) (S := substSeries F₁ hS a ⧸ q) (isField_substSeries_zero hS hLin))

theorem primeChainLengthLE_substSeries (hC : ContainsConstantsAndVariables F₁) (hDiv : WeierstrassDivisionExists F₁) (hPrep : WeierstrassPreparation F₁) :
    ∀ d, PrimeChainLengthLE (substSeries F₁ hS d) d := by
  intro d
  induction d with
  | zero => exact primeChainLengthLE_substSeries_zero hS hLin
  | succ d ih =>
    refine primeChainLengthLE_succ fun f hf => ?_
    obtain ⟨ψ, hψ⟩ := exists_ringHom_finite_quotient_span_singleton hS hLin hC hDiv hPrep f hf
    letI := ((Ideal.Quotient.mk (Ideal.span {f})).comp ψ).toAlgebra
    haveI : Module.Finite (substSeries F₁ hS d) (substSeries F₁ hS (d + 1) ⧸ Ideal.span {f}) := hψ
    exact primeChainLengthLE_of_isIntegral ih

local instance instIsDomainMvPowerSeriesFin (i : ℕ) : IsDomain (MvPowerSeries (Fin i) Ω) := NoZeroDivisors.to_isDomain _

noncomputable def primeKerZeroLastVars (d i : ℕ) (hi : i ≤ d) : PrimeSpectrum (substSeries F₁ hS d) :=
  ⟨RingHom.ker (((killCompl (R := Ω) (Fin.castLEEmb hi)).toRingHom).comp (substSeries F₁ hS d).subtype),
    RingHom.ker_isPrime _⟩

theorem mem_primeKerZeroLastVars {d i : ℕ} (hi : i ≤ d) (x : substSeries F₁ hS d) :
    x ∈ (primeKerZeroLastVars hS d i hi).asIdeal ↔ killCompl (R := Ω) (Fin.castLEEmb hi) x.1 = 0 := by
  simp [primeKerZeroLastVars]

theorem primeKerZeroLastVars_succ_lt (hC : ContainsConstantsAndVariables F₁) {d i : ℕ} (hi : i < d) :
    primeKerZeroLastVars hS d (i + 1) hi < primeKerZeroLastVars hS d i hi.le := by
  classical
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
  let Xi : substSeries F₁ hS d := ⟨X ⟨i, hi⟩, memSubstSeries_of_memIntegralSubstSeries ((hC d).2.2 _)⟩
  refine SetLike.lt_iff_le_and_exists.mpr ⟨fun x hx => ?_, Xi, ?_, ?_⟩
  · rw [mem_primeKerZeroLastVars hS hLin] at hx ⊢
    have : killCompl (R := Ω) (Fin.castLEEmb hi.le) x.1 =
        killCompl (R := Ω) (Fin.castLEEmb (Nat.le_succ i))
          (killCompl (R := Ω) (Fin.castLEEmb (show i + 1 ≤ d from hi)) x.1) := by
      ext m
      simp only [coeff_killCompl]
      congr 1
      rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain,
        ← Finsupp.mapDomain_comp]
      congr 1
    rw [this, hx, map_zero]
  · rw [mem_primeKerZeroLastVars hS hLin]
    exact killCompl_X_eq_zero (by
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp at this
      omega)
  · rw [mem_primeKerZeroLastVars hS hLin]
    have e : (⟨i, hi⟩ : Fin d) = Fin.castLEEmb (show i + 1 ≤ d from hi) ⟨i, Nat.lt_succ_self i⟩ := rfl
    show killCompl (R := Ω) (Fin.castLEEmb (show i + 1 ≤ d from hi)) (X ⟨i, hi⟩) ≠ 0
    rw [e, killCompl_X]
    intro h
    have := congrArg (coeff (Finsupp.single (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)) 1)) h
    simp [coeff_X] at this

theorem exists_ltSeries_substSeries_length_eq (hC : ContainsConstantsAndVariables F₁) (d : ℕ) :
    ∃ p : LTSeries (PrimeSpectrum (substSeries F₁ hS d)), p.length = d := by
  refine ⟨LTSeries.mk d (fun j => primeKerZeroLastVars hS d (d - j) (Nat.sub_le _ _)) ?_, rfl⟩
  rw [Fin.strictMono_iff_lt_succ]
  intro j
  have h1 : d - (j.succ : ℕ) < d := by have := j.2; simp; omega
  have := primeKerZeroLastVars_succ_lt hS hLin hC (d := d) (i := d - (j.succ : ℕ)) h1
  convert this using 2
  have := j.2
  simp
  omega

theorem hasDimension_unique (hC : ContainsConstantsAndVariables F₁) (hDiv : WeierstrassDivisionExists F₁) (hPrep : WeierstrassPreparation F₁) {a : ℕ} (q : Ideal (substSeries F₁ hS a))
    (d d' : ℕ) (h1 : HasDimension hS q d) (h2 : HasDimension hS q d') : d = d' := by
  have key2 : ∀ e e' : ℕ, HasDimension hS q e → HasDimension hS q e' → e' ≤ e := by
    intro e e' he he'
    obtain ⟨φ, -, hφ⟩ := exists_injective_finite_of_hasDimension hS hLin he
    obtain ⟨φ', hinj', hφ'⟩ := exists_injective_finite_of_hasDimension hS hLin he'
    have hb : PrimeChainLengthLE (substSeries F₁ hS a ⧸ q) e := by
      letI := φ.toAlgebra
      haveI : Module.Finite (substSeries F₁ hS e) (substSeries F₁ hS a ⧸ q) := hφ
      exact primeChainLengthLE_of_isIntegral (primeChainLengthLE_substSeries hS hLin hC hDiv hPrep e)
    obtain ⟨p, hp⟩ := exists_ltSeries_substSeries_length_eq hS hLin hC e'
    obtain ⟨p', hp'⟩ : ∃ p' : LTSeries (PrimeSpectrum (substSeries F₁ hS a ⧸ q)), p'.length = p.length := by
      letI := φ'.toAlgebra
      haveI : Module.Finite (substSeries F₁ hS e') (substSeries F₁ hS a ⧸ q) := hφ'
      exact exists_ltSeries_length_eq_of_isIntegral hinj' p
    have := hb p'
    omega
  exact le_antisymm (key2 _ _ h2 h1) (key2 _ _ h1 h2)

theorem eq_bot_of_isPrime_substSeries_zero (q : Ideal (substSeries F₁ hS 0)) (hq : q.IsPrime) : q = ⊥ := by
  by_contra hq0
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
  obtain ⟨y, hy⟩ := (isField_substSeries_zero hS hLin).mul_inv_cancel hx0
  exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q hx ⟨⟨x, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩)

theorem exists_hasDimension_of_isPrime (hC : ContainsConstantsAndVariables F₁) (hDiv : WeierstrassDivisionExists F₁) (hPrep : WeierstrassPreparation F₁) :
    ∀ (a : ℕ) (q : Ideal (substSeries F₁ hS a)), q.IsPrime → ∃ d, HasDimension hS q d := by
  have hbot : ∀ (a : ℕ) (q : Ideal (substSeries F₁ hS a)), q = ⊥ → HasDimension hS q a := by
    intro a q hq
    subst hq
    refine hasDimension_of_linearChangeInclRingHom hS hLin ⊥ le_rfl 1 isUnit_one (fun x hx => ?_)
      (fun _ : ULift (Fin 1) => (1 : substSeries F₁ hS a)) (fun f => ⟨fun _ => f, ?_⟩)
    · rw [linearChangeInclRingHom_refl_one_apply] at hx
      exact (Submodule.mem_bot _).mp hx
    · simp [linearChangeInclRingHom_refl_one_apply]
  intro a
  induction a with
  | zero =>
    intro q hq
    exact ⟨0, hbot 0 q (eq_bot_of_isPrime_substSeries_zero hS hLin q hq)⟩
  | succ a ih =>
    intro q hq
    by_cases hq0 : q = ⊥
    · exact ⟨a + 1, hbot _ q hq0⟩
    obtain ⟨f, hfq, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
    obtain ⟨B, hB', n, w, hK⟩ := exists_finite_generators_mod_of_ne_zero hS hLin hC hDiv hPrep f hf0
    set ψ := linearChangeInclRingHom hS hLin (Nat.le_succ a) B hB' with hψ
    haveI := hq
    obtain ⟨d, hd⟩ := ih (q.comap ψ) (Ideal.comap_isPrime _ _)
    obtain ⟨h', A', hA', hinj', s', hs'⟩ := exists_linearChangeInclRingHom_of_hasDimension hS hLin hd
    have hM : IsUnit (blockDiagOne A' * B) := (isUnit_blockDiagOne A' hA').mul hB'
    have hbm : (blockDiagOne A').map ((↑) : F₁ → Ω) = blockDiagOne (A'.map ((↑) : F₁ → Ω)) := blockDiagOne_map A' F₁.subtype
    have hcomp : ∀ x, linearChangeInclRingHom hS hLin (h'.trans (Nat.le_succ a)) (blockDiagOne A' * B) hM x =
        ψ (linearChangeInclRingHom hS hLin h' A' hA' x) := by
      intro x
      apply Subtype.ext
      rw [hψ, coe_linearChangeInclRingHom_apply, coe_linearChangeInclRingHom_apply, coe_linearChangeInclRingHom_apply, map_coe_mul, hbm, embedFirstVars_linearSubst, linearSubst_linearSubst, embedFirstVars_embedFirstVars]
    refine ⟨d, hasDimension_of_linearChangeInclRingHom hS hLin q (h'.trans (Nat.le_succ a)) (blockDiagOne A' * B) hM ?_
      (fun p : ULift (Fin n × s') => w p.down.1 * ψ p.down.2) ?_⟩
    · intro x hx
      rw [hcomp] at hx
      exact hinj' x hx
    · intro f'
      obtain ⟨q0, b, hb⟩ := hK f'
      choose β hβ using fun i => hs' (b i)
      refine ⟨fun p => β p.down.1 p.down.2, ?_⟩
      simp only [hcomp]
      have e2 : ∀ i, ∑ x : s', ψ (linearChangeInclRingHom hS hLin h' A' hA' (β i x)) * (w i * ψ x) =
          ∑ x ∈ s', ψ (linearChangeInclRingHom hS hLin h' A' hA' (β i x)) * ψ x * w i := fun i => by
        rw [← Finset.sum_coe_sort s']
        exact Finset.sum_congr rfl fun x _ => by ring
      have : f' - ∑ p : ULift (Fin n × s'), ψ (linearChangeInclRingHom hS hLin h' A' hA' (β p.down.1 p.down.2)) *
            (w p.down.1 * ψ p.down.2) =
          q0 * f + ∑ i, ψ (b i - ∑ x ∈ s', linearChangeInclRingHom hS hLin h' A' hA' (β i x) * x) * w i := by
        rw [hb, ← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.ulift_symm_down, e2, map_sub, map_sum, map_mul, sub_mul, Finset.sum_mul,
          Finset.sum_sub_distrib]
        ring
      rw [this]
      exact q.add_mem (q.mul_mem_left _ hfq) (q.sum_mem fun i _ => q.mul_mem_right _ (hβ i))

end

end SubstSeries.Dimension

open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.Dimension

variable {Ω : Type u} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem noetherianOfBase_of_isCoefficientField (F₁ : Subfield Ω) (_hF : IsCoefficientField F₁) : NoetherianOfBase F₁ := fun hS hB =>
  isNoetherianRing_substSeries hS hB.2.2.2.2.2.2.2.2 hB.1 hB.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1

theorem hasDimensionPropertiesOfNoetherian_of_isCoefficientField (F₁ : Subfield Ω) (_hF : IsCoefficientField F₁) : HasDimensionPropertiesOfNoetherian F₁ := fun hS hB _ =>
  ⟨fun a q hq => exists_hasDimension_of_isPrime hS hB.2.2.2.2.2.2.2.2 hB.1 hB.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1 a q hq,
   fun _ q d d' _ h1 h2 =>
     hasDimension_unique hS hB.2.2.2.2.2.2.2.2 hB.1 hB.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.1 q d d' h1 h2,
   fun _ q hq hd => isMaximal_of_hasDimension_zero hS hB.2.2.2.2.2.2.2.2 q hq hd⟩

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
