import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowMulMonomialDecomposition

universe u

variable {K : Type u} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def intMonomial (t : ι → K) (γ : ι → ℤ) : K := ∏ i, t i ^ γ i

noncomputable def powMulMonomial (t : ι → K) (q : ℕ) (z : K × (ι → ℤ)) : K := z.1 ^ q * intMonomial t z.2

def ExponentsModEq (q : ℕ) (γ γ' : ι → ℤ) : Prop := ∀ i, (q : ℤ) ∣ γ i - γ' i

instance instDecidableExponentsModEq (q : ℕ) (γ γ' : ι → ℤ) : Decidable (ExponentsModEq q γ γ') := by
  unfold ExponentsModEq; infer_instance

theorem intMonomial_zero (t : ι → K) : intMonomial t 0 = 1 := by simp [intMonomial]

theorem intMonomial_add (t : ι → K) (ht0 : ∀ i, t i ≠ 0) (γ γ' : ι → ℤ) : intMonomial t (γ + γ') = intMonomial t γ * intMonomial t γ' := by
  unfold intMonomial; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (ht0 i)]

theorem intMonomial_nsmul (t : ι → K) (γ : ι → ℤ) (m : ℕ) : intMonomial t (m • γ) = intMonomial t γ ^ m := by
  unfold intMonomial; rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Pi.smul_apply, nsmul_eq_mul, zpow_mul', zpow_natCast]

theorem intMonomial_ne_zero (t : ι → K) (ht0 : ∀ i, t i ≠ 0) (γ : ι → ℤ) : intMonomial t γ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (ht0 i)

theorem intMonomial_eq_mul_pow_of_eq_add_mul (t : ι → K) (ht0 : ∀ i, t i ≠ 0) (q : ℕ) {γ γ₀ δ : ι → ℤ} (h : ∀ i, γ i = γ₀ i + q * δ i) :
    intMonomial t γ = intMonomial t γ₀ * intMonomial t δ ^ q := by
  have : γ = γ₀ + q • δ := funext fun i => by rw [h i]; simp
  rw [this, intMonomial_add t ht0, intMonomial_nsmul]

theorem intMonomial_single (t : ι → K) (i : ι) : intMonomial t (Pi.single i 1) = t i := by
  unfold intMonomial
  rw [Fintype.prod_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]]
  simp

theorem sum_map_eq_sum_sum_filter_eq {α : Type*} {J : Type*} [Fintype J] [DecidableEq J] (key : α → J) (g : α → K) (s : Multiset α) :
    (s.map g).sum = ∑ I, ((s.filter (fun z => key z = I)).map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have e : ∀ I, ((Multiset.filter (fun z => key z = I) (a ::ₘ s)).map g).sum =
        (if key a = I then g a else 0) + ((s.filter (fun z => key z = I)).map g).sum := by
      intro I; rw [Multiset.filter_cons]; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun I _ => e I), Finset.sum_add_distrib, Finset.sum_ite_eq, ← ih]
    simp

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem sum_map_pow_char_pow (n : ℕ) {α : Type*} (s : Multiset α) (g : α → K) :
    (s.map g).sum ^ (p ^ n) = (s.map fun z => g z ^ (p ^ n)).sum := by
  have := map_multiset_sum (iterateFrobenius K p n) (s.map g)
  rw [iterateFrobenius_def, Multiset.map_map] at this
  rw [this]; rfl

theorem neg_pow_char_pow (n : ℕ) (x : K) : (-x) ^ (p ^ n) = -(x ^ (p ^ n)) := by
  have := map_neg (iterateFrobenius K p n) x
  simpa [iterateFrobenius_def] using this

theorem ne_zero_of_isPBasis {t : ι → K} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (i : ι) : t i ≠ 0 := by
  intro h0
  have hp1 : 1 < p := hp.out.one_lt
  let I1 : ι → Fin p := fun j => if j = i then ⟨1, hp1⟩ else ⟨0, hp.out.pos⟩
  let a1 : (ι → Fin p) → K := fun I => if I = I1 then 1 else 0
  have hs1 : (0 : K) = ∑ I, (∏ j, t j ^ (I j : ℕ)) * a1 I ^ p := by
    rw [Finset.sum_eq_single I1 (fun I _ hI => by simp [a1, hI, zero_pow hp.out.ne_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [a1, if_pos rfl, one_pow, mul_one]
    symm; apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [I1, h0]
  have hs0 : (0 : K) = ∑ I : ι → Fin p, (∏ j, t j ^ (I j : ℕ)) * (fun _ => (0 : K)) I ^ p := by
    simp [zero_pow hp.out.ne_zero]
  have := congrFun ((ht 0).unique hs1 hs0) I1
  simp [a1] at this

theorem sum_filter_exponentsModEq_eq_zero_of_sum_eq_zero {t : ι → K} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (s : Multiset (K × (ι → ℤ)))
    (h : (s.map (powMulMonomial t p)).sum = 0) (γ₀ : ι → ℤ) :
    ((s.filter (fun z => ExponentsModEq p z.2 γ₀)).map (powMulMonomial t p)).sum = 0 := by
  have ht0 := ne_zero_of_isPBasis ht
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  let kk : (ι → ℤ) → ι → Fin p := fun γ i => ⟨(γ i % p).toNat, by
    have h1 := Int.emod_nonneg (γ i) hp0
    have h2 := Int.emod_lt_of_pos (γ i) hpos
    omega⟩
  let dv : (ι → ℤ) → ι → ℤ := fun γ i => γ i / p
  have hT : ∀ γ : ι → ℤ, intMonomial t γ = (∏ i, t i ^ (kk γ i : ℕ)) * intMonomial t (dv γ) ^ p := by
    intro γ
    unfold intMonomial; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 := Int.emod_nonneg (γ i) hp0
    have e1 : ((kk γ i : ℕ) : ℤ) = γ i % p := by simp [kk, Int.toNat_of_nonneg h1]
    conv_lhs => rw [← Int.emod_add_ediv_mul (γ i) p]
    rw [zpow_add₀ (ht0 i), ← e1, zpow_natCast, zpow_mul, zpow_natCast]
  have hF : ∀ z : K × (ι → ℤ), powMulMonomial t p z = (∏ i, t i ^ (kk z.2 i : ℕ)) * (z.1 * intMonomial t (dv z.2)) ^ p := by
    intro z; unfold powMulMonomial; rw [hT, mul_pow]; ring
  let a : (ι → Fin p) → K := fun I => ((s.filter (fun z => kk z.2 = I)).map fun z => z.1 * intMonomial t (dv z.2)).sum
  have hcls : ∀ I, ((s.filter (fun z => kk z.2 = I)).map (powMulMonomial t p)).sum = (∏ i, t i ^ (I i : ℕ)) * a I ^ p := by
    intro I
    have := sum_map_pow_char_pow (p := p) 1 (s.filter (fun z => kk z.2 = I)) (fun z => z.1 * intMonomial t (dv z.2))
    rw [pow_one] at this
    simp only [a]; rw [this, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun z hz => ?_
    rw [hF, (Multiset.mem_filter.1 hz).2]
  have hsum : (0 : K) = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p := by
    rw [← h, sum_map_eq_sum_sum_filter_eq (fun z : K × (ι → ℤ) => kk z.2)]
    exact Finset.sum_congr rfl fun I _ => hcls I
  have hs0 : (0 : K) = ∑ I : ι → Fin p, (∏ j, t j ^ (I j : ℕ)) * (fun _ => (0 : K)) I ^ p := by
    simp [zero_pow hp.out.ne_zero]
  have ha : a = fun _ => 0 := (ht 0).unique hsum hs0
  have hfil : s.filter (fun z => ExponentsModEq p z.2 γ₀) = s.filter (fun z => kk z.2 = kk γ₀) := by
    refine Multiset.filter_congr fun z _ => ?_
    constructor
    · intro hc; funext i
      have := Int.emod_emod_of_dvd (z.2 i - γ₀ i) (dvd_refl (p : ℤ))
      have h2 : z.2 i % p = γ₀ i % p := (Int.ModEq.symm ((Int.modEq_iff_dvd).2 (hc i)))
      exact Fin.ext (by simp [kk, h2])
    · intro hk i
      have h3 := congrArg (fun I : ι → Fin p => ((I i : ℕ) : ℤ)) hk
      simp only [kk] at h3
      have h1 := Int.emod_nonneg (z.2 i) hp0
      have h1' := Int.emod_nonneg (γ₀ i) hp0
      simp only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h1'] at h3
      have : γ₀ i ≡ z.2 i [ZMOD p] := h3.symm
      exact (Int.modEq_iff_dvd).1 this
  rw [hfil, hcls, ha]; simp [zero_pow hp.out.ne_zero]

theorem sum_filter_exponentsModEq_eq_zero {t : ι → K} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (n : ℕ) : ∀ (s : Multiset (K × (ι → ℤ))),
    (s.map (powMulMonomial t (p ^ n))).sum = 0 → ∀ γ₀ : ι → ℤ,
    ((s.filter (fun z => ExponentsModEq (p ^ n) z.2 γ₀)).map (powMulMonomial t (p ^ n))).sum = 0 := by
  have ht0 := ne_zero_of_isPBasis ht
  induction n with
  | zero =>
    intro s h γ₀
    rw [Multiset.filter_eq_self.2 fun z _ i => by simp]; exact h
  | succ n ih =>
    intro s h γ₀
    set q := p ^ n with hq
    have hq0 : (q : ℤ) ≠ 0 := by simp [hq, hp.out.ne_zero]
    have h1 := ih (s.map fun z => (z.1 ^ p, z.2)) (by
      rw [Multiset.map_map]; rw [← h]; congr 1
      refine Multiset.map_congr rfl fun z _ => ?_
      simp only [Function.comp, powMulMonomial]; rw [← pow_mul, ← pow_succ']) γ₀
    rw [Multiset.filter_map, Multiset.map_map] at h1
    set s1 := s.filter (fun z => ExponentsModEq q z.2 γ₀) with hs1
    let δ : (ι → ℤ) → ι → ℤ := fun γ i => (γ i - γ₀ i) / q
    have hδ : ∀ z ∈ s1, ∀ i, z.2 i = γ₀ i + q * δ z.2 i := by
      intro z hz i
      have := (Multiset.mem_filter.1 hz).2 i
      simp only [δ]; rw [Int.mul_ediv_cancel' this]; ring
    have h2 : intMonomial t γ₀ * ((s1.map fun z => powMulMonomial t p (z.1, δ z.2)).sum) ^ q = 0 := by
      rw [hq, sum_map_pow_char_pow, ← Multiset.sum_map_mul_left, ← h1]
      congr 1
      refine Multiset.map_congr rfl fun z hz => ?_
      simp only [Function.comp, powMulMonomial]
      rw [intMonomial_eq_mul_pow_of_eq_add_mul t ht0 q (hδ z hz), mul_pow, ← pow_mul]; ring
    have h3 : (s1.map fun z => powMulMonomial t p (z.1, δ z.2)).sum = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h (intMonomial_ne_zero t ht0 γ₀)
      · exact pow_eq_zero_iff (by simp [hq, hp.out.ne_zero]) |>.1 h
    have h4 := sum_filter_exponentsModEq_eq_zero_of_sum_eq_zero ht (s1.map fun z => (z.1, δ z.2)) (by rw [Multiset.map_map]; exact h3) 0
    rw [Multiset.filter_map, Multiset.map_map] at h4
    have hfil : s.filter (fun z => ExponentsModEq (p ^ (n + 1)) z.2 γ₀) =
        s1.filter (fun z => ExponentsModEq p (δ z.2) 0) := by
      rw [hs1, Multiset.filter_filter]
      refine Multiset.filter_congr fun z _ => ?_
      constructor
      · intro hc
        have hqd : (q : ℤ) ∣ ((p ^ (n + 1) : ℕ) : ℤ) := by
          rw [hq]; exact_mod_cast pow_dvd_pow p (Nat.le_succ n)
        have hc' : ExponentsModEq q z.2 γ₀ := fun i => hqd.trans (hc i)
        refine ⟨fun i => ?_, hc'⟩
        have e := hc i
        show (p : ℤ) ∣ (z.2 i - γ₀ i) / q - 0
        rw [sub_zero]
        rw [show ((p ^ (n + 1) : ℕ) : ℤ) = q * p by simp [hq, pow_succ]] at e
        obtain ⟨m, hm⟩ := e
        rw [hm, mul_assoc, Int.mul_ediv_cancel_left _ hq0]; exact Dvd.intro m rfl
      · rintro ⟨hd, hc'⟩ i
        have e : (p : ℤ) ∣ (z.2 i - γ₀ i) / q := by simpa [δ] using hd i
        rw [show ((p ^ (n + 1) : ℕ) : ℤ) = q * p by simp [hq, pow_succ]]
        rw [← Int.mul_ediv_cancel' (hc' i)]
        exact mul_dvd_mul_left _ e
    rw [hfil]
    have h5 : ((s1.filter (fun z => ExponentsModEq p (δ z.2) 0)).map (powMulMonomial t (p ^ (n + 1)))).sum =
        intMonomial t γ₀ * (((s1.filter (fun z => ExponentsModEq p (δ z.2) 0)).map fun z => powMulMonomial t p (z.1, δ z.2)).sum) ^ q := by
      rw [hq, sum_map_pow_char_pow, ← Multiset.sum_map_mul_left]
      congr 1
      refine Multiset.map_congr rfl fun z hz => ?_
      simp only [powMulMonomial]
      rw [intMonomial_eq_mul_pow_of_eq_add_mul t ht0 q (hδ z (Multiset.mem_of_mem_filter hz)), mul_pow, ← pow_mul, ← pow_succ']; ring
    rw [h5]
    have h4' : ((s1.filter (fun z => ExponentsModEq p (δ z.2) 0)).map fun z => powMulMonomial t p (z.1, δ z.2)).sum = 0 := by
      rw [← h4]; rfl
    rw [h4', zero_pow (by simp [hq, hp.out.ne_zero]), mul_zero]

section
variable {t : ι → K}

def IsSumOfPowMulMonomials (S : Set K) (G : AddSubmonoid (ι → ℤ)) (t : ι → K) (q : ℕ) (x : K) : Prop :=
  ∃ s : Multiset (K × (ι → ℤ)), (∀ z ∈ s, z.1 ∈ S ∧ z.2 ∈ G) ∧ x = (s.map (powMulMonomial t q)).sum

theorem isSumOfPowMulMonomials_mul (ht0 : ∀ i, t i ≠ 0) {S : Subring K} {G : AddSubmonoid (ι → ℤ)} {q : ℕ} {x y : K}
    (hx : IsSumOfPowMulMonomials S G t q x) (hy : IsSumOfPowMulMonomials S G t q y) : IsSumOfPowMulMonomials S G t q (x * y) := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨s', hs', rfl⟩ := hy
  refine ⟨s.bind fun z => s'.map fun z' => (z.1 * z'.1, z.2 + z'.2), ?_, ?_⟩
  · intro w hw
    obtain ⟨z, hz, hw⟩ := Multiset.mem_bind.1 hw
    obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hw
    exact ⟨S.mul_mem (hs z hz).1 (hs' z' hz').1, G.add_mem (hs z hz).2 (hs' z' hz').2⟩
  · rw [Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun z' _ => ?_
    simp only [Function.comp, powMulMonomial]
    rw [intMonomial_add t ht0, mul_pow]; ring

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem isSumOfPowMulMonomials_of_mem_closure (ht0 : ∀ i, t i ≠ 0) (S : Subring K) (G : AddSubmonoid (ι → ℤ)) (X : Set K)
    (hX : ∀ x ∈ X, (∃ a ∈ S, x = a ^ p) ∨ ∃ γ ∈ G, x = intMonomial t γ)
    (hgen : ∀ x ∈ S, x ∈ Subring.closure X) (n : ℕ) : ∀ x ∈ S, IsSumOfPowMulMonomials S G t (p ^ n) x := by
  induction n with
  | zero =>
    intro x hx
    exact ⟨{(x, 0)}, fun z hz => by rw [Multiset.mem_singleton] at hz; subst hz; exact ⟨hx, G.zero_mem⟩, by simp [powMulMonomial, intMonomial_zero]⟩
  | succ n ih =>
    intro x hx
    have hcl := hgen x hx
    clear hx
    induction hcl using Subring.closure_induction with
    | mem x hxX =>
      rcases hX x hxX with ⟨a, ha, rfl⟩ | ⟨γ, hγ, rfl⟩
      · obtain ⟨s, hs, rfl⟩ := ih a ha
        refine ⟨s.map fun z => (z.1, p • z.2), ?_, ?_⟩
        · intro w hw
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
          exact ⟨(hs z hz).1, G.nsmul_mem (hs z hz).2 p⟩
        · have := sum_map_pow_char_pow (p := p) 1 s (powMulMonomial t (p ^ n))
          rw [pow_one] at this
          rw [this, Multiset.map_map]
          congr 1
          refine Multiset.map_congr rfl fun z _ => ?_
          simp only [Function.comp, powMulMonomial]
          rw [intMonomial_nsmul, mul_pow, ← pow_mul, ← pow_succ]
      · exact ⟨{(1, γ)}, fun z hz => by rw [Multiset.mem_singleton] at hz; subst hz; exact ⟨S.one_mem, hγ⟩, by simp [powMulMonomial]⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | one => exact ⟨{(1, 0)}, fun z hz => by rw [Multiset.mem_singleton] at hz; subst hz; exact ⟨S.one_mem, G.zero_mem⟩, by simp [powMulMonomial, intMonomial_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨s', hs', rfl⟩ := hy
      refine ⟨s + s', fun z hz => ?_, by simp⟩
      rcases Multiset.mem_add.1 hz with h | h
      exacts [hs z h, hs' z h]
    | neg x _ hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      refine ⟨s.map fun z => (-z.1, z.2), ?_, ?_⟩
      · intro w hw
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
        exact ⟨S.neg_mem (hs z hz).1, (hs z hz).2⟩
      · rw [Multiset.map_map, ← Multiset.sum_map_neg]
        congr 1
        refine Multiset.map_congr rfl fun z _ => ?_
        simp only [Function.comp, powMulMonomial]
        rw [neg_pow_char_pow, neg_mul]
    | mul x y _ _ hx hy => exact isSumOfPowMulMonomials_mul ht0 hx hy

theorem intMonomial_eq_sum_filter_exponentsModEq {t : ι → K} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (n : ℕ) (s : Multiset (K × (ι → ℤ))) (γa : ι → ℤ)
    (h : intMonomial t γa = (s.map (powMulMonomial t (p ^ n))).sum) :
    intMonomial t γa = ((s.filter (fun z => ExponentsModEq (p ^ n) z.2 γa)).map (powMulMonomial t (p ^ n))).sum := by
  have h0 : (((-1, γa) ::ₘ s).map (powMulMonomial t (p ^ n))).sum = 0 := by
    rw [Multiset.map_cons, Multiset.sum_cons, ← h]; simp [powMulMonomial, neg_pow_char_pow]
  have := sum_filter_exponentsModEq_eq_zero ht n _ h0 γa
  rw [Multiset.filter_cons_of_pos _ (fun i => by simp), Multiset.map_cons, Multiset.sum_cons] at this
  simp only [powMulMonomial, neg_pow_char_pow, one_pow, neg_mul, one_mul] at this
  exact (neg_add_eq_zero.1 this)

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowMulMonomialDecomposition
