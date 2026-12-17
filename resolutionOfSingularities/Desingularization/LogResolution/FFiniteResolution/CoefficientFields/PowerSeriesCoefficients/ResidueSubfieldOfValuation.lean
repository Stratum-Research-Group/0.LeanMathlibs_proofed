import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickGroundChange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

section
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

def IsMonomialValue {r : ℕ} (g : Fin r → ℝ≥0) (γ : ℝ≥0) : Prop := ∃ e : Fin r → ℤ, γ = ∏ i, g i ^ e i

theorem isMonomialValue_mul {r : ℕ} {g : Fin r → ℝ≥0} (hg : ∀ i, g i ≠ 0) {a b : ℝ≥0} (ha : IsMonomialValue g a) (hb : IsMonomialValue g b) :
    IsMonomialValue g (a * b) := by
  obtain ⟨e, rfl⟩ := ha; obtain ⟨f, rfl⟩ := hb
  refine ⟨e + f, ?_⟩
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (hg i)]

theorem isMonomialValue_inv {r : ℕ} {g : Fin r → ℝ≥0} {a : ℝ≥0} (ha : IsMonomialValue g a) : IsMonomialValue g a⁻¹ := by
  obtain ⟨e, rfl⟩ := ha
  refine ⟨-e, ?_⟩
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, zpow_neg]

theorem isMonomialValue_div {r : ℕ} {g : Fin r → ℝ≥0} (hg : ∀ i, g i ≠ 0) {a b : ℝ≥0} (ha : IsMonomialValue g a) (hb : IsMonomialValue g b) :
    IsMonomialValue g (a / b) := by
  rw [div_eq_mul_inv]; exact isMonomialValue_mul hg ha (isMonomialValue_inv hb)

theorem isMonomialValue_zpow {r : ℕ} {g : Fin r → ℝ≥0} {a : ℝ≥0} (ha : IsMonomialValue g a) (n : ℤ) : IsMonomialValue g (a ^ n) := by
  obtain ⟨e, rfl⟩ := ha
  refine ⟨n • e, ?_⟩
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]

theorem isMonomialValue_pow {r : ℕ} {g : Fin r → ℝ≥0} {a : ℝ≥0} (ha : IsMonomialValue g a) (n : ℕ) : IsMonomialValue g (a ^ n) := by
  have := isMonomialValue_zpow ha n; rwa [zpow_natCast] at this

theorem exists_valuation_eval₂_eq_prod_pow (_hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {r s : ℕ} {x : Fin r → L} {W : Fin s → L}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hW : Desingularization.AlgebraicIndependentResidues k v W)
    (P : MvPolynomial (Fin r) (MvPolynomial (Fin s) k)) (hP : P ≠ 0) :
    ∃ d : Fin r →₀ ℕ, v (eval₂ (aeval W).toRingHom x P) = ∏ i, v (x i) ^ d i := by
  classical
  let T : (Fin r →₀ ℕ) → L := fun d => aeval W (P.coeff d) * ∏ i, x i ^ d i
  have hT : ∀ d ∈ P.support, v (T d) = ∏ i, v (x i) ^ d i := fun d hd => by
    simp only [T, map_mul, map_prod, map_pow, hW _ (MvPolynomial.mem_support_iff.1 hd), one_mul]
  have hne : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => v (T d)) hne
  have hsum : v (∑ d ∈ P.support, T d) = v (T d) := by
    refine v.map_sum_eq_of_lt hd ?_
    intro d' hd'
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hd'
    refine lt_of_le_of_ne (hmax d' hd'.1) fun e => hd'.2 ?_
    rw [hT _ hd'.1, hT _ hd] at e
    exact Desingularization.LogResolution.Henselization.AbhyankarIndependence.prod_pow_injective_of_multiplicativelyIndependentValues hx e
  have heq : eval₂ (aeval W).toRingHom x P = ∑ d ∈ P.support, T d := by
    rw [MvPolynomial.eval₂_eq']; rfl
  exact ⟨d, by rw [heq, hsum, hT _ hd]⟩

theorem isMonomialValue_valuation_aeval (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {r s : ℕ} {x : Fin r → L} {W : Fin s → L}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hW : Desingularization.AlgebraicIndependentResidues k v W) (Q : MvPolynomial (Fin r ⊕ Fin s) k)
    (hQ : aeval (Sum.elim x W) Q ≠ 0) : IsMonomialValue (fun i => v (x i)) (v (aeval (Sum.elim x W) Q)) := by
  rw [Desingularization.LogResolution.Henselization.AbhyankarIndependence.aeval_sum_elim_eq_eval_sumAlgEquiv] at hQ ⊢
  have hP : sumAlgEquiv k (Fin r) (Fin s) Q ≠ 0 := by
    intro h; rw [h] at hQ; simp at hQ
  obtain ⟨d, hd⟩ := exists_valuation_eval₂_eq_prod_pow hk hx hW _ hP
  exact ⟨fun i => (d i : ℤ), by rw [hd]; simp [zpow_natCast]⟩

theorem isMonomialValue_of_mem_adjoin (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {r s : ℕ} {x : Fin r → L} {W : Fin s → L}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hW : Desingularization.AlgebraicIndependentResidues k v W) {c : L}
    (hc : c ∈ IntermediateField.adjoin k (Set.range (Sum.elim x W))) (hc0 : c ≠ 0) :
    IsMonomialValue (fun i => v (x i)) (v c) := by
  have hg : ∀ i, v (x i) ≠ 0 := fun i => by simpa using hx.1 i
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_range_eq_range_aeval] at hc
  obtain ⟨a, ⟨Qa, rfl⟩, b, ⟨Qb, rfl⟩, rfl⟩ := hc
  have hb : aeval (Sum.elim x W) Qb ≠ 0 := by intro h; apply hc0; simp [h]
  have ha : aeval (Sum.elim x W) Qa ≠ 0 := by intro h; apply hc0; simp [h]
  rw [map_div₀]
  exact isMonomialValue_div hg (isMonomialValue_valuation_aeval hk hx hW Qa ha) (isMonomialValue_valuation_aeval hk hx hW Qb hb)

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues
section
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

theorem pow_sub_eq_div_of_mul_pow_eq {α β a : ℝ≥0} (ha : a ≠ 0) (hβ : β ≠ 0) {i j : ℕ} (hij : i < j)
    (h : α * a ^ i = β * a ^ j) : a ^ (j - i) = α / β := by
  have hj : a ^ j = a ^ i * a ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
  rw [hj, ← mul_assoc, mul_comm β, mul_assoc] at h
  have h2 : α = β * a ^ (j - i) := mul_left_cancel₀ (pow_ne_zero i ha) (by rw [mul_comm]; exact h)
  rw [eq_div_iff hβ, h2, mul_comm]

theorem exists_pow_isMonomialValue_le_natDegree_minpoly {r : ℕ} {g : Fin r → ℝ≥0} (hg : ∀ i, g i ≠ 0) (K0 : IntermediateField k L)
    (hK0 : ∀ c ∈ K0, c ≠ 0 → IsMonomialValue g (v c)) {b : L} (hb : b ≠ 0) (hint : IsIntegral K0 b) :
    ∃ m, 0 < m ∧ m ≤ (minpoly K0 b).natDegree ∧ IsMonomialValue g (v b ^ m) := by
  classical
  set f := minpoly K0 b with hf
  set D := f.natDegree with hD
  have hDpos : 0 < D := minpoly.natDegree_pos hint
  let T : ℕ → L := fun i => ((f.coeff i : K0) : L) * b ^ i
  have h0 : ∑ i ∈ Finset.range (D + 1), T i = 0 := by
    have := minpoly.aeval K0 b
    rw [Polynomial.aeval_eq_sum_range] at this
    simpa [T, Algebra.smul_def] using this
  have hvb : v b ≠ 0 := by simpa using hb
  have hTD : v (T D) = v b ^ D := by
    have : f.coeff D = 1 := (minpoly.monic hint).leadingCoeff
    simp [T, this]
  obtain ⟨j0, hj0, hmax⟩ := (Finset.range (D + 1)).exists_max_image (fun i => v (T i)) ⟨D, by simp⟩
  have hpos : v (T j0) ≠ 0 := by
    have := hmax D (by simp)
    rw [hTD] at this
    exact ne_of_gt (lt_of_lt_of_le (pow_pos (pos_iff_ne_zero.2 hvb) _) this)
  obtain ⟨l, hl, hlj, hvl⟩ : ∃ l ∈ Finset.range (D + 1), l ≠ j0 ∧ v (T l) = v (T j0) := by
    by_contra hcon
    push Not at hcon
    have hs : v (∑ i ∈ Finset.range (D + 1), T i) = v (T j0) := by
      refine v.map_sum_eq_of_lt hj0 ?_
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact lt_of_le_of_ne (hmax i hi.1) (hcon i hi.1 hi.2)
    rw [h0, map_zero] at hs
    exact hpos hs.symm
  have hcoef : ∀ i, v (T i) ≠ 0 → (f.coeff i : L) ≠ 0 ∧ v (T i) = v (f.coeff i : L) * v b ^ i := by
    intro i hi
    refine ⟨fun h => hi (by simp [T, h]), by simp [T]⟩
  obtain ⟨cl, hTl⟩ := hcoef l (by rw [hvl]; exact hpos)
  obtain ⟨cj, hTj⟩ := hcoef j0 hpos
  have hGl := hK0 _ (f.coeff l).2 cl
  have hGj := hK0 _ (f.coeff j0).2 cj
  have hvl0 : v (f.coeff l : L) ≠ 0 := by simpa using cl
  have hvj0 : v (f.coeff j0 : L) ≠ 0 := by simpa using cj
  have hlD : l ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  have hjD : j0 ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj0)
  rcases lt_or_gt_of_ne hlj with h | h
  · refine ⟨j0 - l, Nat.sub_pos_of_lt h, by omega, ?_⟩
    have e : v (f.coeff l : L) * v b ^ l = v (f.coeff j0 : L) * v b ^ j0 := by rw [← hTl, ← hTj, hvl]
    rw [pow_sub_eq_div_of_mul_pow_eq hvb hvj0 h e]
    exact isMonomialValue_div hg hGl hGj
  · refine ⟨l - j0, Nat.sub_pos_of_lt h, by omega, ?_⟩
    have e : v (f.coeff j0 : L) * v b ^ j0 = v (f.coeff l : L) * v b ^ l := by rw [← hTl, ← hTj, hvl]
    rw [pow_sub_eq_div_of_mul_pow_eq hvb hvl0 h e]
    exact isMonomialValue_div hg hGj hGl

theorem finiteDimensional_adjoin_of_trdeg_le [Algebra.EssFiniteType k L] {r s : ℕ} {x : Fin r → L} {W : Fin s → L}
    (hai : AlgebraicIndependent k (Sum.elim x W)) (htr : Algebra.trdeg k L ≤ ((r + s : ℕ) : Cardinal.{u})) :
    FiniteDimensional (IntermediateField.adjoin k (Set.range (Sum.elim x W))) L := by
  have hT : IsTranscendenceBasis k (Sum.elim x W) :=
    hai.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using htr)
  have := hT.isAlgebraic_field
  haveI : Algebra.EssFiniteType (IntermediateField.adjoin k (Set.range (Sum.elim x W))) L :=
    Algebra.EssFiniteType.of_comp k _ L
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem exists_pow_isMonomialValue [Algebra.EssFiniteType k L] (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {r s : ℕ} {x : Fin r → L} {W : Fin s → L} (hx : Desingularization.MultiplicativelyIndependentValues v x) (hW : Desingularization.AlgebraicIndependentResidues k v W)
    (htr : Algebra.trdeg k L ≤ ((r + s : ℕ) : Cardinal.{u})) :
    ∃ M : ℕ, 0 < M ∧ ∀ b : L, b ≠ 0 → IsMonomialValue (fun i => v (x i)) (v b ^ M) := by
  classical
  set K0 := IntermediateField.adjoin k (Set.range (Sum.elim x W))
  haveI : FiniteDimensional K0 L := finiteDimensional_adjoin_of_trdeg_le (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependent_sum_elim hx hW) htr
  have hg : ∀ i, v (x i) ≠ 0 := fun i => by simpa using hx.1 i
  refine ⟨(Module.finrank K0 L).factorial, Nat.factorial_pos _, fun b hb => ?_⟩
  obtain ⟨m, hm, hmD, hG⟩ := exists_pow_isMonomialValue_le_natDegree_minpoly hg K0 (fun c hc hc0 => isMonomialValue_of_mem_adjoin hk hx hW hc hc0) hb
    (Algebra.IsIntegral.isIntegral b)
  have hdvd : m ∣ (Module.finrank K0 L).factorial := Nat.dvd_factorial hm (hmD.trans (minpoly.natDegree_le b))
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, pow_mul]
  exact isMonomialValue_pow hG q

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues
section
variable {L : Type u} [Field L] {v : Valuation L ℝ≥0}

noncomputable def monomialValue {r : ℕ} (g : Fin r → ℝ≥0) (e : Fin r → ℤ) : ℝ≥0 := ∏ i, g i ^ e i

theorem monomialValue_add {r : ℕ} {g : Fin r → ℝ≥0} (hg : ∀ i, g i ≠ 0) (e f : Fin r → ℤ) : monomialValue g (e + f) = monomialValue g e * monomialValue g f := by
  simp only [monomialValue, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (hg i)]

theorem monomialValue_neg {r : ℕ} (g : Fin r → ℝ≥0) (e : Fin r → ℤ) : monomialValue g (-e) = (monomialValue g e)⁻¹ := by
  simp only [monomialValue, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, zpow_neg]

theorem monomialValue_smul {r : ℕ} (g : Fin r → ℝ≥0) (c : ℤ) (e : Fin r → ℤ) : monomialValue g (c • e) = monomialValue g e ^ c := by
  simp only [monomialValue, ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]

theorem monomialValue_zero {r : ℕ} (g : Fin r → ℝ≥0) : monomialValue g 0 = 1 := by simp [monomialValue]

theorem monomialValue_sum {r : ℕ} {g : Fin r → ℝ≥0} (hg : ∀ i, g i ≠ 0) {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Fin r → ℤ) :
    monomialValue g (∑ j ∈ s, f j) = ∏ j ∈ s, monomialValue g (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [monomialValue_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, monomialValue_add hg, ih]

theorem monomialValue_single {r : ℕ} (g : Fin r → ℝ≥0) (i : Fin r) : monomialValue g (Pi.single i 1) = g i := by
  classical
  simp only [monomialValue]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem pow_zpow_comm (a : ℝ≥0) (M : ℕ) (c : ℤ) : (a ^ M) ^ c = (a ^ c) ^ M := by
  rw [← zpow_natCast, ← zpow_natCast (a ^ c), ← zpow_mul, ← zpow_mul, mul_comm]

def valueExponentSubgroup {r : ℕ} {g : Fin r → ℝ≥0} (hg : ∀ i, g i ≠ 0) (v : Valuation L ℝ≥0) (M : ℕ) : AddSubgroup (Fin r → ℤ) where
  carrier := {e | ∃ b : L, b ≠ 0 ∧ v b ^ M = monomialValue g e}
  zero_mem' := ⟨1, one_ne_zero, by simp [monomialValue_zero]⟩
  add_mem' := by
    rintro e f ⟨a, ha, hae⟩ ⟨b, hb, hbf⟩
    exact ⟨a * b, mul_ne_zero ha hb, by rw [map_mul, mul_pow, hae, hbf, monomialValue_add hg]⟩
  neg_mem' := by
    rintro e ⟨a, ha, hae⟩
    exact ⟨a⁻¹, inv_ne_zero ha, by rw [map_inv₀, inv_pow, hae, monomialValue_neg]⟩

theorem exists_generators_of_pow_isMonomialValue {r M : ℕ} (hM : 0 < M) {x : Fin r → L} (hx : Desingularization.MultiplicativelyIndependentValues v x)
    (hpow : ∀ b : L, b ≠ 0 → IsMonomialValue (fun i => v (x i)) (v b ^ M)) :
    ∃ z : Fin r → L, Desingularization.MultiplicativelyIndependentValues v z ∧ ∀ b : L, b ≠ 0 → ∃ e : Fin r → ℤ, v b = ∏ i, v (z i) ^ e i := by
  classical
  set g : Fin r → ℝ≥0 := fun i => v (x i) with hgdef
  have hg : ∀ i, g i ≠ 0 := fun i => by simpa [g] using hx.1 i
  set S' := AddSubgroup.toIntSubmodule (valueExponentSubgroup hg v M) with hS'
  have memS : ∀ e, e ∈ S' ↔ ∃ b : L, b ≠ 0 ∧ v b ^ M = monomialValue g e := fun e => Iff.rfl
  obtain ⟨n, bas⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) S'
  have hn : n = r := by
    have h1 : Module.finrank ℤ S' = n := by simpa using Module.finrank_eq_card_basis bas
    have h2 : Module.finrank ℤ S' ≤ r := by simpa using Submodule.finrank_le S'
    let u : Fin r → S' := fun i => ⟨M • Pi.single i 1, (memS _).2 ⟨x i, hx.1 i, by
      rw [show (M • Pi.single i 1 : Fin r → ℤ) = (M : ℤ) • Pi.single i 1 by simp, monomialValue_smul, monomialValue_single]; simp [g]⟩⟩
    have hu : LinearIndependent ℤ u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have := congrArg (fun t : S' => (t : Fin r → ℤ) j) hc
      simp [u, Finset.sum_apply, Pi.single_apply] at this
      rcases this with h | h
      · exact h
      · omega
    have h3 := hu.fintype_card_le_finrank
    simp at h3
    omega
  subst hn
  have hz : ∀ j, ∃ b : L, b ≠ 0 ∧ v b ^ M = monomialValue g (bas j : Fin n → ℤ) := fun j => (memS _).1 (bas j).2
  choose z hz0 hzv using hz
  have hcoe : ∀ c : Fin n → ℤ, ((∑ j, c j • bas j : S') : Fin n → ℤ) = ∑ j, c j • (bas j : Fin n → ℤ) := by
    intro c; simp
  have key : ∀ c : Fin n → ℤ, monomialValue g (∑ j, c j • (bas j : Fin n → ℤ)) = (∏ j, v (z j) ^ c j) ^ M := by
    intro c
    rw [monomialValue_sum hg, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [monomialValue_smul, ← hzv, pow_zpow_comm]
  refine ⟨z, ⟨hz0, fun a ha => ?_⟩, fun b hb => ?_⟩
  · have h1 : monomialValue g (∑ j, a j • (bas j : Fin n → ℤ)) = 1 := by rw [key, ha, one_pow]
    have h2 : ∑ j, a j • (bas j : Fin n → ℤ) = 0 := hx.2 _ h1
    have h3 : ∑ j, a j • bas j = 0 := Subtype.ext (by rw [hcoe, h2]; rfl)
    funext j
    exact Fintype.linearIndependent_iff.1 bas.linearIndependent a h3 j
  · obtain ⟨e, he⟩ := hpow b hb
    have heS : e ∈ S' := (memS e).2 ⟨b, hb, he⟩
    have hrep := bas.sum_repr ⟨e, heS⟩
    have hrep' : e = ∑ j, bas.repr ⟨e, heS⟩ j • (bas j : Fin n → ℤ) := by
      rw [← hcoe, hrep]
    refine ⟨bas.repr ⟨e, heS⟩, ?_⟩
    have : v b ^ M = (∏ j, v (z j) ^ bas.repr ⟨e, heS⟩ j) ^ M := by
      rw [he, ← key, ← hrep']; rfl
    exact (pow_left_inj₀ (by positivity) (by positivity) hM.ne').1 this

theorem exists_multiplicativelyIndependentValues_le_one {r : ℕ} {z : Fin r → L} (hz : Desingularization.MultiplicativelyIndependentValues v z)
    (hgen : ∀ b : L, b ≠ 0 → ∃ e : Fin r → ℤ, v b = ∏ i, v (z i) ^ e i) :
    ∃ y : Fin r → L, Desingularization.MultiplicativelyIndependentValues v y ∧ (∀ i, v (y i) ≤ 1) ∧
      ∀ b : L, b ≠ 0 → ∃ e : Fin r → ℤ, v b = ∏ i, v (y i) ^ e i := by
  classical
  let σ : Fin r → ℤ := fun i => if v (z i) ≤ 1 then 1 else -1
  have hσ : ∀ i, σ i * σ i = 1 := fun i => by simp only [σ]; split_ifs <;> norm_num
  have hy : ∀ i (c : ℤ), v (z i ^ σ i) ^ c = v (z i) ^ (σ i * c) := fun i c => by
    rw [map_zpow₀, ← zpow_mul]
  refine ⟨fun i => z i ^ σ i, ⟨fun i => zpow_ne_zero _ (hz.1 i), fun a ha => ?_⟩, fun i => ?_, fun b hb => ?_⟩
  · have h1 := hz.2 (fun i => σ i * a i) (by rw [← ha]; exact Finset.prod_congr rfl fun i _ => (hy i (a i)).symm)
    funext i
    have := congrFun h1 i
    simp only [Pi.zero_apply] at this ⊢
    have h2 := hσ i
    rcases mul_eq_zero.1 this with h | h
    · rw [h] at h2; simp at h2
    · exact h
  · simp only [σ]
    split_ifs with h
    · simpa using h
    · rw [map_zpow₀, zpow_neg_one]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))
  · obtain ⟨e, he⟩ := hgen b hb
    refine ⟨fun i => σ i * e i, ?_⟩
    rw [he]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hy, ← mul_assoc, hσ, one_mul]

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues
section
variable {L : Type u} [Field L] {v : Valuation L ℝ≥0} {p : ℕ} [Fact p.Prime]

theorem exists_valuation_sum_eq_max_of_ne {ι : Type} [Fintype ι] [Nonempty ι] (T : ι → L)
    (hd : ∀ i j, i ≠ j → v (T i) ≠ 0 → v (T i) ≠ v (T j)) :
    ∃ i0, v (∑ i, T i) = v (T i0) ∧ ∀ i, v (T i) ≤ v (T i0) := by
  classical
  obtain ⟨i0, -, hmax⟩ := (Finset.univ : Finset ι).exists_max_image (fun i => v (T i)) Finset.univ_nonempty
  refine ⟨i0, ?_, fun i => hmax i (Finset.mem_univ _)⟩
  by_cases h0 : v (T i0) = 0
  · have : ∀ i, T i = 0 := fun i => by
      have := hmax i (Finset.mem_univ _); rw [h0] at this
      simpa using le_antisymm this (by positivity)
    simp [this]
  · refine v.map_sum_eq_of_lt (Finset.mem_univ i0) ?_
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    exact lt_of_le_of_ne (hmax i hi.1) (fun e => hd i0 i (Ne.symm hi.2) h0 e.symm)

theorem exists_valuation_sum_eq_pow_of_residue_pIndependent {N : ℕ} {u : Fin N → L} (hu : ∀ j, v (u j) = 1)
    (hres : ∀ b : (Fin N → Fin p) → L, (∀ J, v (b J) ≤ 1) →
      v (∑ J, (∏ j, u j ^ (J j : ℕ)) * b J ^ p) < 1 → ∀ J, v (b J) < 1)
    (a : (Fin N → Fin p) → L) :
    ∃ J0, v (∑ J, (∏ j, u j ^ (J j : ℕ)) * a J ^ p) = v (a J0) ^ p ∧ ∀ J, v (a J) ≤ v (a J0) := by
  classical
  have hne : (Finset.univ : Finset (Fin N → Fin p)).Nonempty := ⟨fun _ => ⟨0, (Fact.out : p.Prime).pos⟩, Finset.mem_univ _⟩
  obtain ⟨J0, -, hmax⟩ := (Finset.univ : Finset (Fin N → Fin p)).exists_max_image (fun J => v (a J)) hne
  refine ⟨J0, ?_, fun J => hmax J (Finset.mem_univ _)⟩
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  by_cases h0 : a J0 = 0
  · have : ∀ J, a J = 0 := fun J => by
      have := hmax J (Finset.mem_univ _); rw [h0, map_zero] at this
      exact v.zero_iff.1 (le_antisymm this (by positivity))
    simp [this, hp0]
  · set b : (Fin N → Fin p) → L := fun J => a J / a J0 with hbdef
    have hU : ∀ J : Fin N → Fin p, v (∏ j, u j ^ (J j : ℕ)) = 1 := fun J => by simp [map_prod, map_pow, hu]
    have hb1 : ∀ J, v (b J) ≤ 1 := by
      intro J; simp only [b, map_div₀]
      exact div_le_one_of_le₀ (hmax J (Finset.mem_univ _)) (by positivity)
    have hsum : ∑ J, (∏ j, u j ^ (J j : ℕ)) * a J ^ p = a J0 ^ p * ∑ J, (∏ j, u j ^ (J j : ℕ)) * b J ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp only [b, div_pow]
      field_simp
    have hle : v (∑ J, (∏ j, u j ^ (J j : ℕ)) * b J ^ p) ≤ 1 := by
      refine v.map_sum_le fun J _ => ?_
      rw [map_mul, hU, one_mul, map_pow]
      exact pow_le_one₀ (by positivity) (hb1 J)
    have hge : ¬ v (∑ J, (∏ j, u j ^ (J j : ℕ)) * b J ^ p) < 1 := fun h => by
      have := hres b hb1 h J0
      simp [b, div_self h0] at this
    rw [hsum, map_mul, map_pow, le_antisymm hle (not_lt.1 hge), mul_one]

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues
section
variable {L : Type u} [Field L] {v : Valuation L ℝ≥0} {p : ℕ} [Fact p.Prime]

theorem valuation_prod_pow_eq_monomialValue {r : ℕ} (y : Fin r → L) (K : Fin r → Fin p) :
    v (∏ k, y k ^ (K k : ℕ)) = monomialValue (fun k => v (y k)) (fun k => ((K k : ℕ) : ℤ)) := by
  simp [monomialValue, map_prod, map_pow, zpow_natCast]

theorem valuation_prod_pow_mul_pow_ne_of_ne {r : ℕ} {y : Fin r → L} (hy : Desingularization.MultiplicativelyIndependentValues v y)
    (hgen : ∀ b : L, b ≠ 0 → ∃ e : Fin r → ℤ, v b = ∏ i, v (y i) ^ e i)
    {K K' : Fin r → Fin p} (hK : K ≠ K') {c c' : L}
    (hc : v (∏ k, y k ^ (K k : ℕ)) * v c ^ p ≠ 0) :
    v (∏ k, y k ^ (K k : ℕ)) * v c ^ p ≠ v (∏ k, y k ^ (K' k : ℕ)) * v c' ^ p := by
  intro heq
  set g : Fin r → ℝ≥0 := fun k => v (y k) with hgdef
  have hg : ∀ i, g i ≠ 0 := fun i => by simpa [g] using hy.1 i
  have hc0 : c ≠ 0 := by rintro rfl; simp [(Fact.out : p.Prime).ne_zero] at hc
  have hc0' : c' ≠ 0 := by
    rintro rfl; rw [heq] at hc; simp [(Fact.out : p.Prime).ne_zero] at hc
  obtain ⟨e, he⟩ := hgen c hc0
  obtain ⟨e', he'⟩ := hgen c' hc0'
  have hpow : ∀ (f : Fin r → ℤ), (∏ i, v (y i) ^ f i) ^ p = monomialValue g ((p : ℤ) • f) := fun f => by
    rw [monomialValue_smul, zpow_natCast]; rfl
  rw [valuation_prod_pow_eq_monomialValue, valuation_prod_pow_eq_monomialValue, he, he', hpow, hpow, ← monomialValue_add hg, ← monomialValue_add hg] at heq
  have hdiff : monomialValue g ((fun k => ((K k : ℕ) : ℤ)) + (p : ℤ) • e - ((fun k => ((K' k : ℕ) : ℤ)) + (p : ℤ) • e')) = 1 := by
    rw [sub_eq_add_neg, monomialValue_add hg, monomialValue_neg, heq, mul_inv_cancel₀]
    simp only [monomialValue]; exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hg i)
  have h0 := hy.2 _ hdiff
  apply hK
  funext k
  have hk := congrFun h0 k
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
  have hd : (p : ℤ) ∣ ((K k : ℕ) : ℤ) - ((K' k : ℕ) : ℤ) := ⟨e' k - e k, by linarith⟩
  have h1 := (K k).2
  have h2 := (K' k).2
  have habs : |((K k : ℕ) : ℤ) - ((K' k : ℕ) : ℤ)| < p := by
    rw [abs_sub_lt_iff]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hd habs
  exact Fin.ext (by omega)

theorem exists_pos_mul_pow_le_valuation_sum_prod_monomial {N r : ℕ} {u : Fin N → L} {y : Fin r → L} (hu : ∀ j, v (u j) = 1)
    (hres : ∀ b : (Fin N → Fin p) → L, (∀ J, v (b J) ≤ 1) →
      v (∑ J, (∏ j, u j ^ (J j : ℕ)) * b J ^ p) < 1 → ∀ J, v (b J) < 1)
    (hy : Desingularization.MultiplicativelyIndependentValues v y) (hgen : ∀ b : L, b ≠ 0 → ∃ e : Fin r → ℤ, v b = ∏ i, v (y i) ^ e i) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (a : (Fin N → Fin p) → (Fin r → Fin p) → L) J K,
      C * v (a J K) ^ p ≤ v (∑ K, ∑ J, ((∏ j, u j ^ (J j : ℕ)) * ∏ k, y k ^ (K k : ℕ)) * a J K ^ p) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hne : (Finset.univ : Finset (Fin r → Fin p)).Nonempty := Finset.univ_nonempty
  set Y : (Fin r → Fin p) → L := fun K => ∏ k, y k ^ (K k : ℕ) with hYdef
  refine ⟨Finset.univ.inf' hne (fun K => v (Y K)), ?_, fun a J K => ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro K _
    simp only [Y, map_prod, map_pow]
    exact Finset.prod_pos fun k _ => pow_pos (pos_iff_ne_zero.2 (by simpa using hy.1 k)) _
  · set G : (Fin r → Fin p) → L := fun K => ∑ J, (∏ j, u j ^ (J j : ℕ)) * a J K ^ p
    have hS : ∑ K, ∑ J, ((∏ j, u j ^ (J j : ℕ)) * ∏ k, y k ^ (K k : ℕ)) * a J K ^ p = ∑ K, Y K * G K := by
      refine Finset.sum_congr rfl fun K _ => ?_
      simp only [G, Finset.mul_sum]
      exact Finset.sum_congr rfl fun J _ => by simp only [Y]; ring
    have hJ : ∀ K, ∃ J0, v (G K) = v (a J0 K) ^ p ∧ ∀ J, v (a J K) ≤ v (a J0 K) :=
      fun K => exists_valuation_sum_eq_pow_of_residue_pIndependent hu hres (fun J => a J K)
    choose J0 hJ0 hJmax using hJ
    have hT : ∀ K, v (Y K * G K) = v (Y K) * v (a (J0 K) K) ^ p := fun K => by rw [map_mul, hJ0]
    obtain ⟨K0, hK0, hK0max⟩ := exists_valuation_sum_eq_max_of_ne (fun K => Y K * G K) (fun K K' hKK' h => by
      rw [hT] at h; rw [hT, hT]
      exact valuation_prod_pow_mul_pow_ne_of_ne hy hgen hKK' h)
    rw [hS, hK0]
    calc Finset.univ.inf' hne (fun K => v (Y K)) * v (a J K) ^ p ≤ v (Y K) * v (a (J0 K) K) ^ p := by
          gcongr
          · exact Finset.inf'_le _ (Finset.mem_univ K)
          · exact hJmax K J
      _ = v (Y K * G K) := (hT K).symm
      _ ≤ v (Y K0 * G K0) := hK0max K

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues
section
variable {L : Type u} [Field L] {v : Valuation L ℝ≥0} {p : ℕ} [Fact p.Prime]

def finAddArrowEquivProd (N r : ℕ) : (Fin (N + r) → Fin p) ≃ (Fin N → Fin p) × (Fin r → Fin p) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem finAddArrowEquivProd_symm_apply_castAdd {N r : ℕ} (J : Fin N → Fin p) (K : Fin r → Fin p) (j : Fin N) :
    (finAddArrowEquivProd N r).symm (J, K) (Fin.castAdd r j) = J j := by
  simp [finAddArrowEquivProd, Equiv.arrowCongr]

theorem finAddArrowEquivProd_symm_apply_natAdd {N r : ℕ} (J : Fin N → Fin p) (K : Fin r → Fin p) (k : Fin r) :
    (finAddArrowEquivProd N r).symm (J, K) (Fin.natAdd N k) = K k := by
  simp [finAddArrowEquivProd, Equiv.arrowCongr]

theorem exists_pos_mul_pow_le_valuation_sum_append {N r : ℕ} {u : Fin N → L} {y : Fin r → L} (hu : ∀ j, v (u j) = 1)
    (hres : ∀ b : (Fin N → Fin p) → L, (∀ J, v (b J) ≤ 1) →
      v (∑ J, (∏ j, u j ^ (J j : ℕ)) * b J ^ p) < 1 → ∀ J, v (b J) < 1)
    (hy : Desingularization.MultiplicativelyIndependentValues v y) (hgen : ∀ b : L, b ≠ 0 → ∃ e : Fin r → ℤ, v b = ∏ i, v (y i) ^ e i) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (a : (Fin (N + r) → Fin p) → L) (I : Fin (N + r) → Fin p),
      C * v (a I) ^ p ≤ v (∑ I', (∏ i, Fin.append u y i ^ (I' i : ℕ)) * a I' ^ p) := by
  classical
  obtain ⟨C, hC, hb⟩ := exists_pos_mul_pow_le_valuation_sum_prod_monomial hu hres hy hgen
  refine ⟨C, hC, fun a I => ?_⟩
  have hsum : ∑ I', (∏ i, Fin.append u y i ^ (I' i : ℕ)) * a I' ^ p =
      ∑ K, ∑ J, ((∏ j, u j ^ (J j : ℕ)) * ∏ k, y k ^ (K k : ℕ)) * a ((finAddArrowEquivProd N r).symm (J, K)) ^ p := by
    rw [← Equiv.sum_comp (finAddArrowEquivProd N r).symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun J _ => ?_
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, finAddArrowEquivProd_symm_apply_castAdd, finAddArrowEquivProd_symm_apply_natAdd]
  rw [hsum]
  have := hb (fun J K => a ((finAddArrowEquivProd N r).symm (J, K))) (finAddArrowEquivProd N r I).1 (finAddArrowEquivProd N r I).2
  simpa using this

theorem isThick_of_isPBasis_append [CharP L p] {N r : ℕ} {u : Fin N → L} {y : Fin r → L} (hu : ∀ j, v (u j) = 1)
    (hres : ∀ b : (Fin N → Fin p) → L, (∀ J, v (b J) ≤ 1) →
      v (∑ J, (∏ j, u j ^ (J j : ℕ)) * b J ^ p) < 1 → ∀ J, v (b J) < 1)
    (hy : Desingularization.MultiplicativelyIndependentValues v y) (hgen : ∀ b : L, b ≠ 0 → ∃ e : Fin r → ℤ, v b = ∏ i, v (y i) ^ e i)
    (ht : ThickLocalUniformization.IsPBasis p (Fin.append u y)) : ThickLocalUniformization.IsThick p v := by
  obtain ⟨C, hC, hb⟩ := exists_pos_mul_pow_le_valuation_sum_append hu hres hy hgen
  exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.isThick_of_components p v (Fin.append u y) ht C hC hb

theorem isPIndependent_append {N r : ℕ} {u : Fin N → L} {y : Fin r → L} (hu : ∀ j, v (u j) = 1)
    (hres : ∀ b : (Fin N → Fin p) → L, (∀ J, v (b J) ≤ 1) →
      v (∑ J, (∏ j, u j ^ (J j : ℕ)) * b J ^ p) < 1 → ∀ J, v (b J) < 1)
    (hy : Desingularization.MultiplicativelyIndependentValues v y) (hgen : ∀ b : L, b ≠ 0 → ∃ e : Fin r → ℤ, v b = ∏ i, v (y i) ^ e i) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p (Fin.append u y) := by
  obtain ⟨C, hC, hb⟩ := exists_pos_mul_pow_le_valuation_sum_append hu hres hy hgen
  intro a ha I
  have h1 := hb a I
  have h2 : ∑ I', (∏ i, Fin.append u y i ^ (I' i : ℕ)) * a I' ^ p = 0 := ha
  rw [h2, map_zero] at h1
  have h3 : v (a I) ^ p = 0 := by
    rcases mul_eq_zero.1 (le_antisymm h1 (by positivity)) with h | h
    · exact absurd h hC.ne'
    · exact h
  exact v.zero_iff.1 (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 h3)

theorem isPBasis_of_isPIndependent_of_hasPDegree [CharP L p] {D : ℕ} {t : Fin D → L} (hdeg : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p L D)
    (hi : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t) : ThickLocalUniformization.IsPBasis p t := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨s, hs⟩ := hdeg
  have hfr := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p hs
  have hli := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.linearIndependent_pMonomial_of_isPIndependent p hi
  have hspan := hli.span_eq_top_of_card_eq_finrank (by rw [hfr]; simp)
  refine Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPBasis_of_forall_eq_sum_of_isPIndependent p (fun f => ?_) hi
  exact (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.mem_span_pMonomial_iff_exists_sum p f).1 (by rw [hspan]; trivial)

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

variable (p : ℕ) [Fact p.Prime]

theorem valueGroup_free_of_ratRank : ValueGroupFreeOfRatRank.{u} p := by
  intro Ω _ _ _ w _ κ L _ hV hC
  obtain ⟨hEF, hk, x0, hx00, hx01⟩ := hV
  have hTriv : Desingularization.LogResolution.Henselization.IsTrivialOn κ Ω w := fun c hc => hk c hc
  obtain ⟨x, hx⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_multiplicativelyIndependentValues_rationalRank_restrict hTriv L
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_algebraicIndependentResidues_residueTrdeg_restrict hTriv L
  have htr : Algebra.trdeg κ L ≤
      ((Desingularization.rationalRank (Desingularization.restrict w L) + Desingularization.residueTrdeg κ (Desingularization.restrict w L) : ℕ) : Cardinal.{u}) := by
    unfold Desingularization.LogResolution.LocalMonomialization.HasPosCorank at hC; exact not_lt.1 hC
  obtain ⟨M, hM, hpow⟩ := exists_pow_isMonomialValue hk hx hW htr
  obtain ⟨z, hz, hgen⟩ := exists_generators_of_pow_isMonomialValue hM hx hpow
  obtain ⟨y, hy, hy1, hgen'⟩ := exists_multiplicativelyIndependentValues_le_one hz hgen
  refine ⟨Desingularization.rationalRank (Desingularization.restrict w L), fun i => (y i : Ω), ?_, (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff y).1 hy, rfl,
    fun i => ⟨(y i).2, hy1 i⟩, fun b hb hb0 => ?_⟩
  · rcases Nat.eq_zero_or_pos (Desingularization.rationalRank (Desingularization.restrict w L)) with h | h
    · exfalso
      obtain ⟨e, he⟩ := hgen' x0 (by intro h0; apply hx00; simp [h0])
      haveI : IsEmpty (Fin (Desingularization.rationalRank (Desingularization.restrict w L))) := by rw [h]; infer_instance
      simp at he
      exact hx01 he
    · exact h
  · obtain ⟨e, he⟩ := hgen' ⟨b, hb⟩ (fun h => hb0 (congrArg Subtype.val h))
    exact ⟨e, he⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

variable (p : ℕ) [Fact p.Prime]

def ExistsResiduePIndependentUnitsOfCorankZero : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
      ¬ Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L → ∀ e : ℕ, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p κ e →
      ∃ u : Fin (e + Desingularization.residueTrdeg κ (Desingularization.restrict w L)) → L, (∀ j, Desingularization.restrict w L (u j) = 1) ∧
        ∀ b : (Fin (e + Desingularization.residueTrdeg κ (Desingularization.restrict w L)) → Fin p) → L, (∀ J, Desingularization.restrict w L (b J) ≤ 1) →
          Desingularization.restrict w L (∑ J, (∏ j, u j ^ (J j : ℕ)) * b J ^ p) < 1 → ∀ J, Desingularization.restrict w L (b J) < 1

theorem thickOfCorankZero_of_existsResiduePIndependentUnits (h : ExistsResiduePIndependentUnitsOfCorankZero.{u} p) : ThickOfCorankZero.{u} p := by
  intro Ω _ _ _ w hcw κ L hF hV hC
  obtain ⟨hEF, hk, x0, hx00, hx01⟩ := hV
  have hTriv : Desingularization.LogResolution.Henselization.IsTrivialOn κ Ω w := fun c hc => hk c hc
  obtain ⟨x, hx⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_multiplicativelyIndependentValues_rationalRank_restrict hTriv L
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_algebraicIndependentResidues_residueTrdeg_restrict hTriv L
  have htr : Algebra.trdeg κ L ≤
      ((Desingularization.rationalRank (Desingularization.restrict w L) + Desingularization.residueTrdeg κ (Desingularization.restrict w L) : ℕ) : Cardinal.{u}) := by
    unfold Desingularization.LogResolution.LocalMonomialization.HasPosCorank at hC; exact not_lt.1 hC
  obtain ⟨M, hM, hpow⟩ := exists_pow_isMonomialValue hk hx hW htr
  obtain ⟨z, hz, hgen⟩ := exists_generators_of_pow_isMonomialValue hM hx hpow
  obtain ⟨e, he⟩ := ((Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p) κ hF).1
  obtain ⟨n, hn⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat L
  have hle := Desingularization.LogResolution.Henselization.AbhyankarIndependence.add_le_trdeg hn hx hW
  have htr' : Algebra.trdeg κ L = ((Desingularization.rationalRank (Desingularization.restrict w L) + Desingularization.residueTrdeg κ (Desingularization.restrict w L) : ℕ) : Cardinal.{u}) :=
    le_antisymm htr (by rw [hn]; exact_mod_cast hle)
  have hL := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p κ L e _ he htr'
  obtain ⟨u, hu, hres⟩ := h Ω w hcw κ L hF ⟨hEF, hk, x0, hx00, hx01⟩ hC e he
  have hdeg : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p L (e + Desingularization.residueTrdeg κ (Desingularization.restrict w L) + Desingularization.rationalRank (Desingularization.restrict w L)) := by
    rw [show e + Desingularization.residueTrdeg κ (Desingularization.restrict w L) + Desingularization.rationalRank (Desingularization.restrict w L) =
      e + (Desingularization.rationalRank (Desingularization.restrict w L) + Desingularization.residueTrdeg κ (Desingularization.restrict w L)) by omega]
    exact hL
  exact isThick_of_isPBasis_append hu hres hz hgen (isPBasis_of_isPIndependent_of_hasPDegree hdeg (isPIndependent_append hu hres hz hgen))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

noncomputable abbrev valuationSubring (v : Valuation L ℝ≥0) : ValuationSubring L := v.valuationSubring
noncomputable abbrev ResidueField (v : Valuation L ℝ≥0) := IsLocalRing.ResidueField (valuationSubring v)

theorem mem_valuationSubring_iff {a : L} : a ∈ valuationSubring v ↔ v a ≤ 1 := Valuation.mem_valuationSubring_iff v a

noncomputable def algebraMapValuationSubring (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) : k →+* valuationSubring v :=
  (algebraMap k L).codRestrict (valuationSubring v) fun c => by
    by_cases h : c = 0
    · simp [h]
    · exact mem_valuationSubring_iff.2 (hk c h).le

theorem isUnit_iff_valuation_eq_one {a : valuationSubring v} : IsUnit a ↔ v (a : L) = 1 := by
  constructor
  · rintro ⟨b, rfl⟩
    have h1 : v ((b : valuationSubring v) : L) * v (((b⁻¹ : (valuationSubring v)ˣ) : valuationSubring v) : L) = 1 := by
      rw [← map_mul]; norm_cast; simp
    have ha := mem_valuationSubring_iff.1 (b : valuationSubring v).2
    have hb := mem_valuationSubring_iff.1 ((b⁻¹ : (valuationSubring v)ˣ) : valuationSubring v).2
    by_contra hne
    have hlt : v ((b : valuationSubring v) : L) < 1 := lt_of_le_of_ne ha hne
    have : v ((b : valuationSubring v) : L) * v (((b⁻¹ : (valuationSubring v)ˣ) : valuationSubring v) : L) < 1 :=
      lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hb (zero_le' (a := v ((b : valuationSubring v) : L)))) hlt
    rw [h1] at this; exact lt_irrefl _ this
  · intro h
    have ha0 : (a : L) ≠ 0 := fun h0 => by simp [h0] at h
    refine isUnit_iff_exists_inv.2 ⟨⟨(a : L)⁻¹, mem_valuationSubring_iff.2 (by rw [map_inv₀, h, inv_one])⟩, ?_⟩
    ext; simp [ha0]

theorem isLocalRing_residue_eq_zero_iff {a : valuationSubring v} : IsLocalRing.residue (valuationSubring v) a = 0 ↔ v (a : L) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_valuation_eq_one]
  exact ⟨fun h => lt_of_le_of_ne (mem_valuationSubring_iff.1 a.2) h, fun h => ne_of_lt h⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

noncomputable def algebraMapResidueField (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) : k →+* ResidueField v :=
  (IsLocalRing.residue (valuationSubring v)).comp (algebraMapValuationSubring hk)

def toValuationSubring (a : L) (h : v a ≤ 1) : valuationSubring v := ⟨a, mem_valuationSubring_iff.2 h⟩

noncomputable def residue (a : L) (h : v a ≤ 1) : ResidueField v := IsLocalRing.residue (valuationSubring v) (toValuationSubring a h)

theorem residue_eq_zero_iff {a : L} (h : v a ≤ 1) : residue a h = 0 ↔ v a < 1 := isLocalRing_residue_eq_zero_iff

theorem coe_eval₂_eq_aeval (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {s : ℕ} (Wo : Fin s → valuationSubring v)
    (P : MvPolynomial (Fin s) k) :
    ((eval₂ (algebraMapValuationSubring hk) Wo P : valuationSubring v) : L) = aeval (fun i => (Wo i : L)) P := by
  have := MvPolynomial.eval₂_comp_left (valuationSubring v).subtype (algebraMapValuationSubring hk) Wo P
  exact this.trans (by rw [aeval_def]; rfl)

theorem eval₂_residue_eq_residue_eval₂ (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {s : ℕ} (Wo : Fin s → valuationSubring v)
    (P : MvPolynomial (Fin s) k) :
    eval₂ (algebraMapResidueField hk) (fun i => IsLocalRing.residue (valuationSubring v) (Wo i)) P =
      IsLocalRing.residue (valuationSubring v) (eval₂ (algebraMapValuationSubring hk) Wo P) := by
  rw [MvPolynomial.eval₂_comp_left]; rfl

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

theorem residue_eq_of_valuation_sub_lt_one {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a - b) < 1) : residue a ha = residue b hb := by
  rw [← sub_eq_zero]
  have : residue a ha - residue b hb = residue (a - b) ((v.map_sub a b).trans (max_le ha hb)) := by
    simp only [residue, ← map_sub]; rfl
  rw [this, residue_eq_zero_iff]; exact h

theorem residue_mul {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    residue (a * b) (by rw [map_mul]; exact mul_le_one' ha hb) = residue a ha * residue b hb := by
  simp only [residue, ← map_mul]; rfl

theorem residue_ne_zero {a : L} (ha : v a = 1) : residue a ha.le ≠ 0 := by
  rw [Ne, residue_eq_zero_iff, ha]; exact lt_irrefl _

noncomputable def residueSubfield (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {s : ℕ} (Wb : Fin s → ResidueField v) : Subfield (ResidueField v) :=
  Subfield.closure (Set.range (algebraMapResidueField hk) ∪ Set.range Wb)

theorem eval₂_mem_residueSubfield (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {s : ℕ} (Wb : Fin s → ResidueField v)
    (P : MvPolynomial (Fin s) k) : eval₂ (algebraMapResidueField hk) Wb P ∈ residueSubfield hk Wb := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | mul_X p n hp => rw [eval₂_mul, eval₂_X]; exact mul_mem hp (Subfield.subset_closure (Or.inr ⟨n, rfl⟩))

theorem residue_aeval_mem_residueSubfield (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {s : ℕ} {W : Fin s → L}
    (hW1 : ∀ i, v (W i) ≤ 1) (P : MvPolynomial (Fin s) k) (hP : v (aeval W P) ≤ 1) :
    residue (aeval W P) hP ∈ residueSubfield hk (fun i => residue (W i) (hW1 i)) := by
  have h1 := eval₂_residue_eq_residue_eval₂ hk (fun i => toValuationSubring (W i) (hW1 i)) P
  have h2 := coe_eval₂_eq_aeval hk (fun i => toValuationSubring (W i) (hW1 i)) P
  have : residue (aeval W P) hP = IsLocalRing.residue (valuationSubring v) (eval₂ (algebraMapValuationSubring hk) (fun i => toValuationSubring (W i) (hW1 i)) P) := by
    simp only [residue]; congr 1; exact Subtype.ext h2.symm
  rw [this, ← h1]
  exact eval₂_mem_residueSubfield hk _ P

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

theorem exists_dominant_monomial_residue_mem_residueSubfield (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {r s : ℕ} {x : Fin r → L} {W : Fin s → L}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hW : Desingularization.AlgebraicIndependentResidues k v W) (hW1 : ∀ i, v (W i) ≤ 1)
    (P : MvPolynomial (Fin r) (MvPolynomial (Fin s) k)) (hP : P ≠ 0) :
    ∃ (d : Fin r →₀ ℕ) (hq : v (eval₂ (aeval W).toRingHom x P / ∏ i, x i ^ d i) = 1),
      v (eval₂ (aeval W).toRingHom x P) = ∏ i, v (x i) ^ d i ∧
      residue _ hq.le ∈ residueSubfield hk (fun i => residue (W i) (hW1 i)) := by
  classical
  let X : (Fin r →₀ ℕ) → L := fun d => ∏ i, x i ^ d i
  let T : (Fin r →₀ ℕ) → L := fun d => aeval W (P.coeff d) * X d
  have hvX : ∀ d, v (X d) = ∏ i, v (x i) ^ d i := fun d => by simp [X, map_prod, map_pow]
  have hX0 : ∀ d, X d ≠ 0 := fun d => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx.1 i)
  have hT : ∀ d ∈ P.support, v (T d) = ∏ i, v (x i) ^ d i := fun d hd => by
    simp only [T, map_mul, hW _ (MvPolynomial.mem_support_iff.1 hd), one_mul, hvX]
  have hne : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => v (T d)) hne
  have hlt : ∀ d' ∈ P.support.erase d, v (T d') < v (T d) := by
    intro d' hd'
    rw [Finset.mem_erase] at hd'
    refine lt_of_le_of_ne (hmax d' hd'.2) fun e => hd'.1 ?_
    rw [hT _ hd'.2, hT _ hd] at e
    exact Desingularization.LogResolution.Henselization.AbhyankarIndependence.prod_pow_injective_of_multiplicativelyIndependentValues hx e
  have heq : eval₂ (aeval W).toRingHom x P = ∑ d ∈ P.support, T d := by
    rw [MvPolynomial.eval₂_eq']; rfl
  set A := aeval W (P.coeff d) with hA
  set B := ∑ d' ∈ P.support.erase d, T d' / X d with hB
  have hAB : eval₂ (aeval W).toRingHom x P / X d = A + B := by
    rw [heq, Finset.sum_div, ← Finset.add_sum_erase _ _ hd]
    simp only [T, A]; rw [mul_div_cancel_right₀ _ (hX0 d)]
  have hvA : v A = 1 := hW _ (MvPolynomial.mem_support_iff.1 hd)
  have hvXd : v (X d) = v (T d) := by rw [hvX, hT _ hd]
  have hvB : v B < 1 := by
    refine v.map_sum_lt one_ne_zero fun d' hd' => ?_
    rw [map_div₀, hvXd]
    have hpos : 0 < v (T d) := by rw [← hvXd]; exact pos_iff_ne_zero.2 (by simpa using hX0 d)
    exact (div_lt_one hpos).2 (hlt d' hd')
  have hq : v (eval₂ (aeval W).toRingHom x P / X d) = 1 := by
    rw [hAB, v.map_add_eq_of_lt_left (by rw [hvA]; exact hvB), hvA]
  refine ⟨d, hq, ?_, ?_⟩
  · have h2 := hq
    rw [map_div₀, div_eq_one_iff_eq (by simpa using hX0 d)] at h2
    rw [h2, hvX]
  · have e1 : residue _ hq.le = residue A hvA.le := residue_eq_of_valuation_sub_lt_one hq.le hvA.le (by rw [hAB, add_sub_cancel_left]; exact hvB)
    rw [e1]
    exact residue_aeval_mem_residueSubfield hk hW1 _ hvA.le

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

theorem residue_congr {a a' : L} (e : a = a') (h : v a ≤ 1) (h' : v a' ≤ 1) : residue a h = residue a' h' := by subst e; rfl

theorem residue_div_mem {K : Subfield (ResidueField v)} {a b : L} (ha : v a = 1) (hb : v b = 1) (hma : residue a ha.le ∈ K)
    (hmb : residue b hb.le ∈ K) (hab : v (a / b) ≤ 1) : residue (a / b) hab ∈ K := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have e : residue (a / b) hab * residue b hb.le = residue a ha.le := by
    rw [← residue_mul]; exact residue_congr (div_mul_cancel₀ a hb0) _ _
  rw [← eq_div_iff (residue_ne_zero hb)] at e
  rw [e]; exact div_mem hma hmb

theorem residue_mem_residueSubfield_of_mem_adjoin (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {r s : ℕ} {x : Fin r → L} {W : Fin s → L}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hW : Desingularization.AlgebraicIndependentResidues k v W) (hW1 : ∀ i, v (W i) ≤ 1) {c : L}
    (hc : c ∈ IntermediateField.adjoin k (Set.range (Sum.elim x W))) (hc1 : v c ≤ 1) :
    residue c hc1 ∈ residueSubfield hk (fun i => residue (W i) (hW1 i)) := by
  classical
  by_cases hlt : v c < 1
  · rw [(residue_eq_zero_iff hc1).2 hlt]; exact zero_mem _
  have hc1' : v c = 1 := le_antisymm hc1 (not_lt.1 hlt)
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_range_eq_range_aeval] at hc
  obtain ⟨a, ⟨Qa, rfl⟩, b, ⟨Qb, rfl⟩, hcab⟩ := hc
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc1'
  replace hcab : c = eval₂ (aeval W).toRingHom x (sumAlgEquiv k (Fin r) (Fin s) Qa) /
      eval₂ (aeval W).toRingHom x (sumAlgEquiv k (Fin r) (Fin s) Qb) := by
    rw [hcab, ← Desingularization.LogResolution.Henselization.AbhyankarIndependence.aeval_sum_elim_eq_eval_sumAlgEquiv, ← Desingularization.LogResolution.Henselization.AbhyankarIndependence.aeval_sum_elim_eq_eval_sumAlgEquiv]; rfl
  have hb : eval₂ (aeval W).toRingHom x (sumAlgEquiv k (Fin r) (Fin s) Qb) ≠ 0 := by
    intro h; apply hc0; rw [hcab, h, div_zero]
  have ha : eval₂ (aeval W).toRingHom x (sumAlgEquiv k (Fin r) (Fin s) Qa) ≠ 0 := by
    intro h; apply hc0; rw [hcab, h, zero_div]
  have hPa : sumAlgEquiv k (Fin r) (Fin s) Qa ≠ 0 := by intro h; rw [h] at ha; simp at ha
  have hPb : sumAlgEquiv k (Fin r) (Fin s) Qb ≠ 0 := by intro h; rw [h] at hb; simp at hb
  obtain ⟨da, hqa, hva, hma⟩ := exists_dominant_monomial_residue_mem_residueSubfield hk hx hW hW1 _ hPa
  obtain ⟨db, hqb, hvb, hmb⟩ := exists_dominant_monomial_residue_mem_residueSubfield hk hx hW hW1 _ hPb
  have hvc : v c = v (eval₂ (aeval W).toRingHom x (sumAlgEquiv k (Fin r) (Fin s) Qa)) /
      v (eval₂ (aeval W).toRingHom x (sumAlgEquiv k (Fin r) (Fin s) Qb)) := by
    rw [hcab, map_div₀]
  rw [hc1', hva, hvb, eq_comm, div_eq_one_iff_eq] at hvc
  · have hd : da = db := Desingularization.LogResolution.Henselization.AbhyankarIndependence.prod_pow_injective_of_multiplicativelyIndependentValues hx hvc
    subst hd
    have hX0 : (∏ i, x i ^ da i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx.1 i)
    have hceq : c = (eval₂ (aeval W).toRingHom x (sumAlgEquiv k (Fin r) (Fin s) Qa) / ∏ i, x i ^ da i) /
        (eval₂ (aeval W).toRingHom x (sumAlgEquiv k (Fin r) (Fin s) Qb) / ∏ i, x i ^ da i) := by
      rw [hcab]; field_simp
    have hq1 : v ((eval₂ (aeval W).toRingHom x (sumAlgEquiv k (Fin r) (Fin s) Qa) / ∏ i, x i ^ da i) /
        (eval₂ (aeval W).toRingHom x (sumAlgEquiv k (Fin r) (Fin s) Qb) / ∏ i, x i ^ da i)) ≤ 1 := by
      rw [← hceq]; exact hc1
    rw [residue_congr hceq hc1 hq1]
    exact residue_div_mem hqa hqb hma hmb hq1
  · exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (by simpa using hx.1 i)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

theorem residue_one : residue (1 : L) (by simp) = (1 : ResidueField v) := by simp only [residue]; rw [← map_one (IsLocalRing.residue (valuationSubring v))]; rfl

theorem card_le_finrank_of_linearIndependent (K0 : IntermediateField k L) [FiniteDimensional K0 L] {F : Type u} [Field F] [Algebra F (ResidueField v)]
    (hK : ∀ c ∈ K0, ∀ h : v c ≤ 1, ∃ f : F, algebraMap F (ResidueField v) f = residue c h)
    {ι : Type*} [Fintype ι] (ab : ι → ResidueField v) (hli : LinearIndependent F ab) :
    Fintype.card ι ≤ Module.finrank K0 L := by
  classical
  have hs : ∀ i, ∃ o : valuationSubring v, IsLocalRing.residue (valuationSubring v) o = ab i := fun i => IsLocalRing.residue_surjective (ab i)
  choose o ho using hs
  let a : ι → L := fun i => (o i : L)
  have ha1 : ∀ i, v (a i) ≤ 1 := fun i => mem_valuationSubring_iff.1 (o i).2
  have hra : ∀ i, residue (a i) (ha1 i) = ab i := fun i => by rw [← ho i]; rfl
  suffices hl : LinearIndependent K0 a from hl.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨j, hj⟩ := hne
  obtain ⟨i0, -, hmax⟩ := (Finset.univ : Finset ι).exists_max_image (fun i => v (g i : L)) ⟨j, Finset.mem_univ _⟩
  have hg0 : (g i0 : L) ≠ 0 := by
    intro h
    have := hmax j (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact hj (by have := le_antisymm this (by positivity); simpa using this)
  let g' : ι → L := fun i => (g i : L) / (g i0 : L)
  have hg'1 : ∀ i, v (g' i) ≤ 1 := fun i => by
    simp only [g', map_div₀]
    exact div_le_one_of_le₀ (hmax i (Finset.mem_univ _)) (by positivity)
  have hg'K : ∀ i, g' i ∈ K0 := fun i => div_mem (g i).2 (g i0).2
  have hsum : ∑ i, g' i * a i = 0 := by
    have : ∑ i, (g i : L) * a i = 0 := by
      have := congrArg (fun t : L => t) hg
      simpa [Algebra.smul_def] using this
    simp only [g', div_mul_eq_mul_div, ← Finset.sum_div, this, zero_div]
  choose f hf using fun i => hK (g' i) (hg'K i) (hg'1 i)
  have hres : ∑ i, f i • ab i = 0 := by
    simp only [Algebra.smul_def, hf, ← hra]
    have e : ∑ i, residue (g' i) (hg'1 i) * residue (a i) (ha1 i) =
        IsLocalRing.residue (valuationSubring v) (∑ i, toValuationSubring (g' i) (hg'1 i) * toValuationSubring (a i) (ha1 i)) := by
      simp only [map_sum, map_mul]; rfl
    rw [e]
    have e2 : ∑ i, toValuationSubring (g' i) (hg'1 i) * toValuationSubring (a i) (ha1 i) = 0 := by
      apply Subtype.ext
      simp only [toValuationSubring]
      push_cast
      exact hsum
    rw [e2, map_zero]
  have h0 := Fintype.linearIndependent_iff.1 hli f hres i0
  have h1 : residue (g' i0) (hg'1 i0) = 1 := by
    rw [← residue_one]; exact residue_congr (div_self hg0) _ _
  rw [← hf, h0, map_zero] at h1
  exact zero_ne_one h1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialValues

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

theorem exists_valuation_one_residue_pIndependent (p : ℕ) [Fact p.Prime] [CharP k p] (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    [Algebra.EssFiniteType k L] {r s : ℕ} {x : Fin r → L} {W : Fin s → L} (hx : Desingularization.MultiplicativelyIndependentValues v x) (hW : Desingularization.AlgebraicIndependentResidues k v W)
    (htr : Algebra.trdeg k L ≤ ((r + s : ℕ) : Cardinal.{u})) (e : ℕ) (he : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p k e) :
    ∃ u : Fin (e + s) → L, (∀ j, v (u j) = 1) ∧
      ∀ b : (Fin (e + s) → Fin p) → L, (∀ J, v (b J) ≤ 1) →
        v (∑ J, (∏ j, u j ^ (J j : ℕ)) * b J ^ p) < 1 → ∀ J, v (b J) < 1 := by
  classical
  have hW1' : ∀ i, v (W i) = 1 := fun i => by
    have := hW (MvPolynomial.X i) (MvPolynomial.X_ne_zero i); simpa using this
  have hW1 : ∀ i, v (W i) ≤ 1 := fun i => (hW1' i).le
  set Wb : Fin s → ResidueField v := fun i => residue (W i) (hW1 i) with hWb
  let _ : Algebra k (ResidueField v) := (algebraMapResidueField hk).toAlgebra
  haveI : CharP (ResidueField v) p := charP_of_injective_algebraMap (algebraMapResidueField hk).injective p
  set K0 := IntermediateField.adjoin k (Set.range (Sum.elim x W))
  haveI : FiniteDimensional K0 L := finiteDimensional_adjoin_of_trdeg_le (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependent_sum_elim hx hW) htr
  set E := IntermediateField.adjoin k (Set.range Wb) with hE
  have hK : ∀ c ∈ K0, ∀ h : v c ≤ 1, ∃ f : E, algebraMap E (ResidueField v) f = residue c h := fun c hc h =>
    ⟨⟨residue c h, residue_mem_residueSubfield_of_mem_adjoin hk hx hW hW1 hc h⟩, rfl⟩
  have hrank : Module.rank E (ResidueField v) ≤ Module.finrank K0 L := by
    refine rank_le fun t ht => ?_
    have := card_le_finrank_of_linearIndependent K0 hK (fun i : t => (i : ResidueField v)) ht
    simpa using this
  haveI : Module.Finite E (ResidueField v) :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0 (n := _)))
  haveI : Algebra.EssFiniteType k E :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
  haveI : Algebra.EssFiniteType k (ResidueField v) := Algebra.EssFiniteType.comp k E (ResidueField v)
  have hai : AlgebraicIndependent k Wb := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hne
    have h1 := eval₂_residue_eq_residue_eval₂ hk (fun i => toValuationSubring (W i) (hW1 i)) P
    have h2 := coe_eval₂_eq_aeval hk (fun i => toValuationSubring (W i) (hW1 i)) P
    have hv : v (aeval W P) = 1 := hW P hne
    have : (aeval Wb) P = residue (aeval W P) hv.le := by
      rw [aeval_def]
      have e1 : residue (aeval W P) hv.le = IsLocalRing.residue (valuationSubring v) (eval₂ (algebraMapValuationSubring hk) (fun i => toValuationSubring (W i) (hW1 i)) P) := by
        simp only [residue]; congr 1; exact Subtype.ext h2.symm
      rw [e1, ← h1]; rfl
    rw [this] at hP
    exact residue_ne_zero hv hP
  have hIsTrBasis : IsTranscendenceBasis k Wb := by
    rw [hai.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have htrKV : Algebra.trdeg k (ResidueField v) = s := by
    have := hIsTrBasis.lift_cardinalMk_eq_trdeg
    simpa using this.symm
  obtain ⟨sb, hsb⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p k (ResidueField v) e s he htrKV
  have hind := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPIndependent_of_isPBasis p hsb
  have hsb0 : ∀ j, sb j ≠ 0 := by
    intro j hj
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    let I : Fin (e + s) → Fin p := fun i => if i = j then ⟨1, hp1⟩ else ⟨0, (Fact.out : p.Prime).pos⟩
    have := hind (fun J => if J = I then 1 else 0) (by
      rw [Finset.sum_eq_single I (fun J _ hJ => by simp [hJ, (Fact.out : p.Prime).ne_zero]) (by simp)]
      simp only [if_true, one_pow, mul_one, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [I, hj])]) I
    simp at this
  have hs : ∀ j, ∃ o : valuationSubring v, IsLocalRing.residue (valuationSubring v) o = sb j := fun j => IsLocalRing.residue_surjective (sb j)
  choose uo huo using hs
  refine ⟨fun j => (uo j : L), fun j => ?_, fun b hb hlt J => ?_⟩
  · have : IsUnit (uo j) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, huo]; exact hsb0 j
    exact isUnit_iff_valuation_eq_one.1 this
  · let bo : (Fin (e + s) → Fin p) → valuationSubring v := fun J => toValuationSubring (b J) (hb J)
    let S : valuationSubring v := ∑ J, (∏ j, uo j ^ (J j : ℕ)) * bo J ^ p
    have hS : (S : L) = ∑ J, (∏ j, (uo j : L) ^ (J j : ℕ)) * b J ^ p := by
      simp only [S, bo, toValuationSubring]; push_cast; rfl
    have hS0 : IsLocalRing.residue (valuationSubring v) S = 0 := by
      rw [isLocalRing_residue_eq_zero_iff, hS]; exact hlt
    have hS1 : IsLocalRing.residue (valuationSubring v) S =
        ∑ J, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p sb J * (IsLocalRing.residue (valuationSubring v) (bo J)) ^ p := by
      simp only [S, map_sum, map_mul, map_prod, map_pow, huo, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
    rw [hS1] at hS0
    have := hind _ hS0 J
    exact (isLocalRing_residue_eq_zero_iff (a := bo J)).1 this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueSubfield

variable (p : ℕ) [Fact p.Prime]

theorem exists_residuePIndependentUnits_of_corankZero : ExistsResiduePIndependentUnitsOfCorankZero.{u} p := by
  intro Ω _ _ _ w _ κ L _ hV hC e he
  obtain ⟨hEF, hk, -⟩ := hV
  have hTriv : Desingularization.LogResolution.Henselization.IsTrivialOn κ Ω w := fun c hc => hk c hc
  obtain ⟨x, hx⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_multiplicativelyIndependentValues_rationalRank_restrict hTriv L
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_algebraicIndependentResidues_residueTrdeg_restrict hTriv L
  have htr : Algebra.trdeg κ L ≤
      ((Desingularization.rationalRank (Desingularization.restrict w L) + Desingularization.residueTrdeg κ (Desingularization.restrict w L) : ℕ) : Cardinal.{u}) := by
    unfold Desingularization.LogResolution.LocalMonomialization.HasPosCorank at hC; exact not_lt.1 hC
  exact exists_valuation_one_residue_pIndependent p hk hx hW htr e he

theorem thick_of_corankZero : ThickOfCorankZero.{u} p := thickOfCorankZero_of_existsResiduePIndependentUnits p (exists_residuePIndependentUnits_of_corankZero p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
