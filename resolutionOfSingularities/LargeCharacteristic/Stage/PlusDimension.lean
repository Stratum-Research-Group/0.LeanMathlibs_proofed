import LargeCharacteristic.Stage.GeneralStep

noncomputable section

namespace LargeCharacteristic

namespace AffineStage

namespace StageFiltration

variable {R : Type*} [CommRing R] {r : ℕ} {st : AffineStage R r} (D : st.StageFiltration)

private def plusDimensionPoly : Polynomial st.algebra →+* D.plus :=
  Polynomial.eval₂RingHom (D.includeBase : st.algebra →+* D.plus) D.plusT

private theorem plusDimension_coe_plusT :
    ((D.plusT : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.single (Pi.single (Fin.last r) 1) 1 := rfl

private theorem plusDimension_poly_X : D.plusDimensionPoly Polynomial.X = D.plusT :=
  Polynomial.eval₂_X _ _

private theorem plusDimension_poly_C (x : st.algebra) :
    D.plusDimensionPoly (Polynomial.C x) = D.includeBase x :=
  Polynomial.eval₂_C _ _

private theorem plusDimension_coe_poly_C_mul_X_pow (x : st.algebra) (n : ℕ) :
    ((D.plusDimensionPoly (Polynomial.C x * Polynomial.X ^ n) : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.mapDomain baseDegree (x : Laurent R r) *
        AddMonoidAlgebra.single (n • (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)) 1 := by
  rw [map_mul, map_pow, plusDimension_poly_X, plusDimension_poly_C, Subalgebra.coe_mul,
    SubmonoidClass.coe_pow, plusDimension_coe_plusT, AddMonoidAlgebra.single_pow, one_pow]
  rfl

private theorem plusDimension_baseDegree_injective :
    Function.Injective (baseDegree : (Fin r → ℤ) → (Fin (r + 1) → ℤ)) := by
  intro a b h
  have h' := congrArg Fin.init h
  simpa [baseDegree] using h'

private theorem plusDimension_exists_mul_pow (y : D.plus) :
    ∃ (k : ℕ) (f : Polynomial st.algebra), y * D.plusT ^ k = D.plusDimensionPoly f := by
  classical
  let P : Laurent R (r + 1) → Prop := fun z => ∃ (k : ℕ) (f : Polynomial st.algebra),
    z * ((D.plusT : D.plus) : Laurent R (r + 1)) ^ k =
      ((D.plusDimensionPoly f : D.plus) : Laurent R (r + 1))
  have hadd : ∀ a b, P a → P b → P (a + b) := by
    rintro a b ⟨k₁, f₁, h₁⟩ ⟨k₂, f₂, h₂⟩
    refine ⟨k₁ + k₂, f₁ * Polynomial.X ^ k₂ + f₂ * Polynomial.X ^ k₁, ?_⟩
    rw [map_add, map_mul D.plusDimensionPoly, map_mul D.plusDimensionPoly,
      map_pow D.plusDimensionPoly, map_pow D.plusDimensionPoly, plusDimension_poly_X,
      Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, SubmonoidClass.coe_pow,
      SubmonoidClass.coe_pow, ← h₁, ← h₂]
    ring
  have hsingle : ∀ v, P (AddMonoidAlgebra.single v ((y : Laurent R (r + 1)).coeff v)) := by
    intro v
    have hc : (y : Laurent R (r + 1)).coeff v ∈ st.J (Fin.init v) := (Ideal.mem_inf.1 (y.2 v)).1
    obtain ⟨k, n, hkn⟩ : ∃ k n : ℕ, (n : ℤ) = v (Fin.last r) + k :=
      ⟨(-(v (Fin.last r))).toNat, (v (Fin.last r) + (-(v (Fin.last r))).toNat).toNat, by omega⟩
    refine ⟨k, Polynomial.C ⟨AddMonoidAlgebra.single (Fin.init v) ((y : Laurent R (r + 1)).coeff v),
      st.monomial_mem_algebra hc⟩ * Polynomial.X ^ n, ?_⟩
    rw [plusDimension_coe_poly_C_mul_X_pow, plusDimension_coe_plusT, AddMonoidAlgebra.single_pow,
      one_pow, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single]
    try simp only [mul_one]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [baseDegree, hkn]
    · simp [baseDegree, Fin.init, Fin.castSucc_ne_last]
  have hy : P (y : Laurent R (r + 1)) := by
    rw [← AddMonoidAlgebra.sum_coeff_single (y : Laurent R (r + 1)), Finsupp.sum]
    exact Finset.sum_induction _ P hadd ⟨0, 0, by simp⟩ fun v _ => hsingle v
  obtain ⟨k, f, hf⟩ := hy
  exact ⟨k, f, Subtype.ext (by rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow]; exact hf)⟩

private theorem plusDimension_coeff_poly (f : Polynomial st.algebra) (l : Fin r → ℤ) (n : ℕ) :
    ((D.plusDimensionPoly f : D.plus) : Laurent R (r + 1)).coeff (Fin.snoc l (n : ℤ)) =
      ((f.coeff n : st.algebra) : Laurent R r).coeff l := by
  classical
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      Polynomial.coeff_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | monomial m x =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, plusDimension_coe_poly_C_mul_X_pow,
      AddMonoidAlgebra.coeff_mul_single_apply, mul_one, AddMonoidAlgebra.coeff_mapDomain,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h : n = m
    · subst h
      have hdeg : (Fin.snoc l (n : ℤ) : Fin (r + 1) → ℤ) +
          -(n • (Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)) = baseDegree l := by
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [baseDegree]
        · simp [baseDegree, Fin.castSucc_ne_last]
      rw [if_pos rfl, hdeg, Finsupp.mapDomain_apply_of_injective plusDimension_baseDegree_injective]
    · rw [if_neg h, Finsupp.mapDomain_of_notMem_range]
      · simp
      · rintro ⟨l', hl'⟩
        have h' := congrFun hl' (Fin.last r)
        simp [baseDegree] at h'
        omega

private theorem plusDimension_poly_injective : Function.Injective D.plusDimensionPoly := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_zero]
  apply Subtype.ext
  apply AddMonoidAlgebra.coeff_injective
  ext l
  rw [← plusDimension_coeff_poly, hf]
  simp

private theorem plusDimension_isLocalization (Q : Ideal D.plus) [Q.IsPrime] (hT : D.plusT ∉ Q) :
    letI : Algebra (Polynomial st.algebra) (Localization.AtPrime Q) :=
      ((algebraMap D.plus (Localization.AtPrime Q)).comp D.plusDimensionPoly).toAlgebra
    IsLocalization (Q.comap D.plusDimensionPoly).primeCompl (Localization.AtPrime Q) := by
  let : Algebra (Polynomial st.algebra) (Localization.AtPrime Q) :=
    ((algebraMap D.plus (Localization.AtPrime Q)).comp D.plusDimensionPoly).toAlgebra
  have halg : ∀ f, algebraMap (Polynomial st.algebra) (Localization.AtPrime Q) f =
      algebraMap D.plus (Localization.AtPrime Q) (D.plusDimensionPoly f) := fun f => rfl
  have hTk : ∀ k : ℕ, D.plusT ^ k ∉ Q := fun k h => hT (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h)
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    rw [halg]
    exact IsLocalization.map_units (Localization.AtPrime Q)
      (⟨D.plusDimensionPoly f, hf⟩ : Q.primeCompl)
  · intro z
    obtain ⟨⟨y, u⟩, hz⟩ := IsLocalization.surj Q.primeCompl z
    obtain ⟨k₁, f₁, h₁⟩ := D.plusDimension_exists_mul_pow y
    obtain ⟨k₂, f₂, h₂⟩ := D.plusDimension_exists_mul_pow (u : D.plus)
    have hu : f₂ * Polynomial.X ^ k₁ ∈ (Q.comap D.plusDimensionPoly).primeCompl := by
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_comap, map_mul, map_pow, plusDimension_poly_X, ← h₂,
        mul_assoc, ← pow_add]
      intro h
      rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
      · exact u.2 h
      · exact hTk _ h
    refine ⟨⟨f₁ * Polynomial.X ^ k₂, ⟨_, hu⟩⟩, ?_⟩
    dsimp only at hz ⊢
    rw [halg, halg, map_mul D.plusDimensionPoly, map_mul D.plusDimensionPoly,
      map_pow D.plusDimensionPoly, map_pow D.plusDimensionPoly, plusDimension_poly_X, ← h₁, ← h₂]
    simp only [map_mul, map_pow]
    rw [← hz]
    ring
  · intro f g hfg
    rw [halg, halg] at hfg
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) hfg
    obtain ⟨k, h, hh⟩ := D.plusDimension_exists_mul_pow (c : D.plus)
    have hhQ : h ∈ (Q.comap D.plusDimensionPoly).primeCompl := by
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_comap, ← hh]
      intro h'
      rcases Ideal.IsPrime.mem_or_mem ‹_› h' with h' | h'
      · exact c.2 h'
      · exact hTk _ h'
    refine ⟨⟨h, hhQ⟩, D.plusDimension_poly_injective ?_⟩
    simp only [map_mul]
    rw [← hh, mul_right_comm, hc, mul_right_comm]

private theorem plusDimension_height_comap_C_le {A : Type*} [CommRing A]
    (P : Ideal (Polynomial A)) [P.IsPrime] :
    (P.comap (Polynomial.C : A →+* Polynomial A)).height ≤ P.height := by
  have : (P.comap (Polynomial.C : A →+* Polynomial A)).IsPrime := Ideal.comap_isPrime _ _
  let p : PrimeSpectrum A := ⟨P.comap (Polynomial.C : A →+* Polynomial A), inferInstance⟩
  let p' : PrimeSpectrum (Polynomial A) := ⟨P, inferInstance⟩
  have e1 : (P.comap (Polynomial.C : A →+* Polynomial A)).height = Order.height p :=
    PrimeSpectrum.height_eq_orderHeight p
  have e2 : P.height = Order.height p' := PrimeSpectrum.height_eq_orderHeight p'
  rw [e1, e2]
  refine Order.height_le fun l hl => ?_
  have : P.LiesOver l.last.asIdeal := ⟨by rw [hl, Ideal.under_def, Polynomial.algebraMap_eq]⟩
  obtain ⟨L, hlen, hlast, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P
  have h := Order.length_le_height_last (p := L)
  rw [hlast, hlen] at h
  exact h

private theorem plusDimension_isIntegral (M j : ℕ) (hM : 1 ≤ M) (x : D.plus) :
    letI : Algebra (D.next M j hM).algebra D.plus := (D.toPlus M j hM).toRingHom.toAlgebra
    IsIntegral (D.next M j hM).algebra x := by
  let : Algebra (D.next M j hM).algebra D.plus := (D.toPlus M j hM).toRingHom.toAlgebra
  classical
  have hmono : ∀ (v : Fin (r + 1) → ℤ) (a : R) (ha : a ∈ D.plusIdeal v),
      IsIntegral (D.next M j hM).algebra
        (⟨AddMonoidAlgebra.single v a, (D.plusStage 1 0 le_rfl).monomial_mem_algebra ha⟩ : D.plus) := by
    intro v a ha
    set m : D.plus := ⟨AddMonoidAlgebra.single v a, (D.plusStage 1 0 le_rfl).monomial_mem_algebra ha⟩
      with hm
    have hpow : ((m ^ D.nu : D.plus) : Laurent R (r + 1)) =
        AddMonoidAlgebra.single (D.nu • v) (a ^ D.nu) := by
      rw [SubmonoidClass.coe_pow]
      exact AddMonoidAlgebra.single_pow _ _ _
    have hmem : a ^ D.nu ∈ D.plusIdeal (D.nu • v) := by
      have h := (m ^ D.nu).2 (D.nu • v)
      rw [hpow, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h
      exact h
    let w : Fin (r + 1) → ℤ :=
      Fin.snoc (D.nu • Fin.init v) (v (Fin.last r) + ∑ i, (D.eps i : ℤ) * Fin.init v i)
    have hsum : ∑ i, (D.eps i : ℤ) * ((D.nu : ℤ) * Fin.init v i) =
        (D.nu : ℤ) * ∑ i, (D.eps i : ℤ) * Fin.init v i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hw : D.degreeMap w = D.nu • v := by
      ext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [w, degreeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.snoc_last,
          Fin.init_snoc, Pi.smul_apply]
        simp only [nsmul_eq_mul]
        rw [hsum]
        ring
      · simp [w, degreeMap, Fin.init]
    have hmem' : a ^ D.nu ∈ (D.next M j hM).J w := by
      show a ^ D.nu ∈ D.plusIdeal (D.degreeMap w)
      rw [hw]
      exact hmem
    refine IsIntegral.of_pow (n := D.nu) (by have := D.one_le_nu; omega) ?_
    have heq : m ^ D.nu = algebraMap (D.next M j hM).algebra D.plus
        ⟨AddMonoidAlgebra.single w (a ^ D.nu), (D.next M j hM).monomial_mem_algebra hmem'⟩ := by
      apply Subtype.ext
      rw [hpow]
      show _ = AddMonoidAlgebra.mapDomain D.degreeMap (AddMonoidAlgebra.single w (a ^ D.nu))
      rw [AddMonoidAlgebra.mapDomain_single, hw]
    rw [heq]
    exact isIntegral_algebraMap
  have hx : x = ∑ v ∈ (x : Laurent R (r + 1)).coeff.support,
      (⟨AddMonoidAlgebra.single v ((x : Laurent R (r + 1)).coeff v),
        (D.plusStage 1 0 le_rfl).monomial_mem_algebra (x.2 v)⟩ : D.plus) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (AddMonoidAlgebra.sum_coeff_single _).symm
  rw [hx]
  exact IsIntegral.sum _ fun v _ => hmono v _ (x.2 v)

private theorem plusDimension_height_le_next (M j : ℕ) (hM : 1 ≤ M) (qp : Ideal D.plus)
    [qp.IsPrime] : qp.height ≤ (qp.comap (D.toPlus M j hM)).height := by
  let : Algebra (D.next M j hM).algebra D.plus := (D.toPlus M j hM).toRingHom.toAlgebra
  have hmono : StrictMono (fun P : PrimeSpectrum D.plus =>
      (⟨P.asIdeal.comap (D.toPlus M j hM), Ideal.comap_isPrime _ _⟩ :
        PrimeSpectrum (D.next M j hM).algebra)) := by
    intro P₁ P₂ h
    have h' : P₁.asIdeal < P₂.asIdeal := h
    obtain ⟨x, hx₂, hx₁⟩ := SetLike.exists_of_lt h'
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff h'.le ⟨hx₂, hx₁⟩
      (D.plusDimension_isIntegral M j hM x)
  have h := Order.height_le_height_apply_of_strictMono _ hmono ⟨qp, inferInstance⟩
  rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h
  exact h

theorem plusDimension_ringKrullDim_le (M j : ℕ) (hM : 1 ≤ M) (qp : Ideal D.plus) [qp.IsPrime]
    (hT : D.plusT ∉ qp) :
    ringKrullDim (Localization.AtPrime (qp.comap D.includeBase)) ≤
      ringKrullDim (Localization.AtPrime (qp.comap (D.toPlus M j hM))) := by
  let : Algebra (Polynomial st.algebra) (Localization.AtPrime qp) :=
    ((algebraMap D.plus (Localization.AtPrime qp)).comp D.plusDimensionPoly).toAlgebra
  have := D.plusDimension_isLocalization qp hT
  have : (qp.comap D.plusDimensionPoly).IsPrime := Ideal.comap_isPrime _ _
  have hP : ringKrullDim (Localization.AtPrime qp) = (qp.comap D.plusDimensionPoly).height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height _ _
  have hQ : ringKrullDim (Localization.AtPrime qp) = qp.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height _ _
  have hbase : qp.comap D.includeBase =
      (qp.comap D.plusDimensionPoly).comap (Polynomial.C : st.algebra →+* Polynomial st.algebra) := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, plusDimension_poly_C]
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (qp.comap D.includeBase)
      (Localization.AtPrime (qp.comap D.includeBase)),
    IsLocalization.AtPrime.ringKrullDim_eq_height (qp.comap (D.toPlus M j hM))
      (Localization.AtPrime (qp.comap (D.toPlus M j hM)))]
  refine WithBot.coe_le_coe.2 ?_
  calc (qp.comap D.includeBase).height
      = ((qp.comap D.plusDimensionPoly).comap
          (Polynomial.C : st.algebra →+* Polynomial st.algebra)).height := by rw [hbase]
    _ ≤ (qp.comap D.plusDimensionPoly).height := plusDimension_height_comap_C_le _
    _ = qp.height := WithBot.coe_injective (hP.symm.trans hQ)
    _ ≤ (qp.comap (D.toPlus M j hM)).height := D.plusDimension_height_le_next M j hM qp

end StageFiltration

end AffineStage

end LargeCharacteristic

end
