import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.OrthonormalPBasis.UnipotentCoordinateTower
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.GenericUnitriangular

noncomputable def revLex (m : ℕ) : MonomialOrder (Fin m) :=
  (MonomialOrder.lex : MonomialOrder (Fin m)ᵒᵈ)

theorem isVariableOrderMonotone_revLex (m : ℕ) : IsVariableOrderMonotone (revLex m) := by
  intro l a hla
  show toLex (Finsupp.single (OrderDual.toDual l) 1) < toLex (Finsupp.single (OrderDual.toDual a) 1)
  refine ⟨OrderDual.toDual a, fun k hk => ?_, ?_⟩
  · have hk' : a < OrderDual.ofDual k := hk
    have h1 : OrderDual.ofDual k ≠ l := fun h => by subst h; exact absurd (hla.trans hk') (lt_irrefl _)
    have h2 : OrderDual.ofDual k ≠ a := fun h => by rw [h] at hk'; exact lt_irrefl _ hk'
    simp only [ofLex_toLex]
    rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne]
    · exact fun h => h2 (congrArg OrderDual.ofDual h)
    · exact fun h => h1 (congrArg OrderDual.ofDual h)
  · simp only [ofLex_toLex]
    rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_same]
    · exact Nat.zero_lt_one
    · exact fun h => (ne_of_lt hla) (congrArg OrderDual.ofDual h).symm

section
variable {m : ℕ} (mo : MonomialOrder (Fin m)) {R : Type u} [Field R]

def IsBelowDegree (h : MvPolynomial (Fin m) R) (δ : Fin m →₀ ℕ) : Prop :=
  ∀ d ∈ h.support, mo.toSyn d < mo.toSyn δ

variable {mo}

theorem degree_lt_of_isBelowDegree {h : MvPolynomial (Fin m) R} {δ : Fin m →₀ ℕ} (hl : IsBelowDegree mo h δ)
    (h0 : h ≠ 0) : mo.toSyn (mo.degree h) < mo.toSyn δ :=
  hl _ ((mo.degree_mem_support_iff h).mpr h0)

theorem degree_add_and_leadingCoeff_add_of_isBelowDegree {f h : MvPolynomial (Fin m) R} (hl : IsBelowDegree mo h (mo.degree f)) :
    mo.degree (f + h) = mo.degree f ∧ mo.leadingCoeff (f + h) = mo.leadingCoeff f := by
  by_cases h0 : h = 0
  · simp [h0]
  have := degree_lt_of_isBelowDegree hl h0
  exact ⟨mo.degree_add_of_lt this, mo.leadingCoeff_add_of_lt this⟩

theorem isBelowDegree_sum {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin m) R) (δ : Fin m →₀ ℕ)
    (hF : ∀ i ∈ s, IsBelowDegree mo (F i) δ) : IsBelowDegree mo (∑ i ∈ s, F i) δ := by
  classical
  intro d hd
  obtain ⟨i, hi, hd'⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact hF i hi d hd'

theorem isBelowDegree_smul {h : MvPolynomial (Fin m) R} {δ : Fin m →₀ ℕ} (c : R) (hl : IsBelowDegree mo h δ) :
    IsBelowDegree mo (c • h) δ := fun d hd => hl d (support_smul hd)

theorem isBelowDegree_mono {h : MvPolynomial (Fin m) R} {δ δ' : Fin m →₀ ℕ} (hl : IsBelowDegree mo h δ)
    (hδ : mo.toSyn δ ≤ mo.toSyn δ') : IsBelowDegree mo h δ' := fun d hd => (hl d hd).trans_le hδ

variable (g : Matrix (Fin m) (Fin m) R)

theorem isBelowDegree_linearSubst_X_sub (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (a : Fin m) :
    IsBelowDegree mo (linearSubst g (X a) - X a) (Finsupp.single a 1) := by
  classical
  have e : linearSubst g (X a) - X a =
      ∑ l, monomial (Finsupp.single l 1) (g a l - if l = a then 1 else 0) := by
    simp only [map_sub, Finset.sum_sub_distrib, linearSubst, aeval_X]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by rw [C_mul_X_eq_monomial]
    · rw [Finset.sum_eq_single a]
      · simp [X]
      · intro b _ hb; simp [hb]
      · simp
  rw [e]
  intro d hd
  classical
  obtain ⟨l, -, hd'⟩ := Finset.mem_biUnion.mp (support_sum hd)
  rw [support_monomial] at hd'
  by_cases hc : (g a l - if l = a then 1 else 0) = 0
  · rw [if_pos hc] at hd'; simp at hd'
  rw [if_neg hc, Finset.mem_singleton] at hd'
  subst hd'
  rcases lt_trichotomy l a with h | h | h
  · exact hmo l a h
  · subst h; exact absurd (by simp [hg.1]) hc
  · exfalso; apply hc; rw [hg.2 a l h, if_neg (ne_of_gt h)]; simp

variable (mo) in
def PreservesLeading (f : MvPolynomial (Fin m) R) : Prop :=
  mo.degree (linearSubst g f) = mo.degree f ∧ mo.leadingCoeff (linearSubst g f) = mo.leadingCoeff f

variable {g}

theorem linearSubst_ne_zero_of_preservesLeading {f : MvPolynomial (Fin m) R} (hf : f ≠ 0) (k : PreservesLeading mo g f) : linearSubst g f ≠ 0 := by
  intro h
  have := k.2
  rw [h, MonomialOrder.leadingCoeff_zero] at this
  exact (mo.leadingCoeff_ne_zero_iff.mpr hf) this.symm

theorem preservesLeading_mul {f q : MvPolynomial (Fin m) R} (hf : f ≠ 0) (hq : q ≠ 0) (kf : PreservesLeading mo g f)
    (kq : PreservesLeading mo g q) : PreservesLeading mo g (f * q) := by
  have hf' := linearSubst_ne_zero_of_preservesLeading hf kf
  have hq' := linearSubst_ne_zero_of_preservesLeading hq kq
  unfold PreservesLeading
  rw [map_mul, mo.degree_mul hf' hq', mo.degree_mul hf hq, MonomialOrder.leadingCoeff_mul,
    MonomialOrder.leadingCoeff_mul, kf.1, kq.1, kf.2, kq.2]
  exact ⟨rfl, rfl⟩

theorem preservesLeading_X (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (a : Fin m) : PreservesLeading mo g (X a) := by
  have h := isBelowDegree_linearSubst_X_sub g hmo hg a
  have hX : mo.degree (X a : MvPolynomial (Fin m) R) = Finsupp.single a 1 := mo.degree_X
  rw [← hX] at h
  have := degree_add_and_leadingCoeff_add_of_isBelowDegree h
  have e : X a + (linearSubst g (X a) - X a) = linearSubst g (X a) := by abel
  rwa [e] at this

theorem preservesLeading_one : PreservesLeading mo g (1 : MvPolynomial (Fin m) R) := by
  unfold PreservesLeading; rw [map_one]; exact ⟨rfl, rfl⟩

theorem preservesLeading_X_pow (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (a : Fin m) (k : ℕ) :
    PreservesLeading mo g (X a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact preservesLeading_one
  | succ k ih =>
    rw [pow_succ]
    exact preservesLeading_mul (pow_ne_zero _ (X_ne_zero _)) (X_ne_zero _) ih (preservesLeading_X hmo hg a)

theorem preservesLeading_monomial (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (β : Fin m →₀ ℕ) :
    PreservesLeading mo g (monomial β (1 : R)) := by
  induction β using Finsupp.induction with
  | zero => rw [show monomial (0 : Fin m →₀ ℕ) (1 : R) = 1 by simp]; exact preservesLeading_one
  | single_add a b f _ _ ih =>
    have e : monomial (Finsupp.single a b + f) (1 : R) = X a ^ b * monomial f 1 := by
      rw [X_pow_eq_monomial, monomial_mul, mul_one]
    rw [e]
    exact preservesLeading_mul (pow_ne_zero _ (X_ne_zero _)) (by simp) (preservesLeading_X_pow hmo hg a b) ih

theorem isBelowDegree_linearSubst_monomial_sub (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (β : Fin m →₀ ℕ) :
    IsBelowDegree mo (linearSubst g (monomial β 1) - monomial β 1) β := by
  classical
  have k := preservesLeading_monomial hmo hg β
  have hdeg : mo.degree (monomial β (1 : R)) = β := by simp [mo.degree_monomial]
  have hlc : mo.leadingCoeff (monomial β (1 : R)) = 1 := mo.leadingCoeff_monomial 1
  intro d hd
  rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_monomial] at hd
  by_cases hdb : d = β
  · subst hdb
    exfalso; apply hd
    have h2 := k.2
    rw [hlc] at h2
    unfold MonomialOrder.leadingCoeff at h2
    rw [k.1, hdeg] at h2
    simp [h2]
  · rw [if_neg (Ne.symm hdb), sub_zero] at hd
    have := mo.le_degree (mem_support_iff.mpr hd)
    rw [k.1, hdeg] at this
    exact lt_of_le_of_ne this (fun h => hdb (mo.toSyn.injective h))

theorem isBelowDegree_linearSubst_sub (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (f : MvPolynomial (Fin m) R) :
    IsBelowDegree mo (linearSubst g f - f) (mo.degree f) := by
  have e : linearSubst g f - f = ∑ β ∈ f.support, coeff β f • (linearSubst g (monomial β 1) - monomial β 1) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [smul_sub, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  exact isBelowDegree_sum _ _ _ fun β hβ => isBelowDegree_smul _ (isBelowDegree_mono (isBelowDegree_linearSubst_monomial_sub hmo hg β) (mo.le_degree hβ))

theorem preservesLeading_of_isLowerUnitriangular (hmo : IsVariableOrderMonotone mo) (hg : IsLowerUnitriangular g) (f : MvPolynomial (Fin m) R) : PreservesLeading mo g f := by
  have := degree_add_and_leadingCoeff_add_of_isBelowDegree (isBelowDegree_linearSubst_sub hmo hg f)
  have e : f + (linearSubst g f - f) = linearSubst g f := by abel
  rwa [e] at this

end

section
variable {m : ℕ} {R : Type u} [Field R]

def polyWithCoeffsIn (O : Subring R) : Subring (MvPolynomial (Fin m) R) where
  carrier := {f | ∀ β, f.coeff β ∈ O}
  mul_mem' {f q} hf hq β := by
    classical
    rw [coeff_mul]; exact O.sum_mem fun x _ => O.mul_mem (hf _) (hq _)
  one_mem' β := by
    classical
    rw [coeff_one]; split_ifs
    · exact O.one_mem
    · exact O.zero_mem
  add_mem' hf hq β := by rw [MvPolynomial.coeff_add_apply]; exact O.add_mem (hf β) (hq β)
  zero_mem' β := by rw [MvPolynomial.coeff_zero_apply]; exact O.zero_mem
  neg_mem' hf β := by rw [MvPolynomial.coeff_neg]; exact O.neg_mem (hf β)

theorem mem_polyWithCoeffsIn_iff {O : Subring R} {f : MvPolynomial (Fin m) R} : f ∈ polyWithCoeffsIn O ↔ ∀ β, f.coeff β ∈ O :=
  Iff.rfl

theorem C_mem_polyWithCoeffsIn {O : Subring R} {c : R} (hc : c ∈ O) :
    (C c : MvPolynomial (Fin m) R) ∈ polyWithCoeffsIn O := by
  rw [mem_polyWithCoeffsIn_iff]; intro β; classical
  rw [coeff_C]; split_ifs
  · exact hc
  · exact O.zero_mem

theorem X_mem_polyWithCoeffsIn (O : Subring R) (a : Fin m) : (X a : MvPolynomial (Fin m) R) ∈ polyWithCoeffsIn O := by
  rw [mem_polyWithCoeffsIn_iff]; intro β; classical
  rw [coeff_X']; split_ifs
  · exact O.one_mem
  · exact O.zero_mem

theorem linearSubst_mem_polyWithCoeffsIn {O : Subring R} {g : Matrix (Fin m) (Fin m) R} (hgO : ∀ a l, g a l ∈ O)
    {f : MvPolynomial (Fin m) R} (hf : f ∈ polyWithCoeffsIn O) : linearSubst g f ∈ polyWithCoeffsIn O := by
  rw [f.as_sum, map_sum]
  refine Subring.sum_mem _ fun β _ => ?_
  rw [linearSubst, aeval_monomial]
  refine Subring.mul_mem _ ?_ ?_
  · rw [algebraMap_eq]; exact C_mem_polyWithCoeffsIn (hf β)
  · unfold Finsupp.prod
    refine Subring.prod_mem _ fun a _ => Subring.pow_mem _ ?_ _
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (C_mem_polyWithCoeffsIn (hgO a l)) (X_mem_polyWithCoeffsIn O l)

theorem hasIntegralMonicTriangularBasis_map_linearSubst {mo : MonomialOrder (Fin m)} (hmo : IsVariableOrderMonotone mo) (O : Subring R)
    (V : Submodule R (MvPolynomial (Fin m) R)) (g : Matrix (Fin m) (Fin m) R) (hg : IsLowerUnitriangular g)
    (hgO : ∀ a l, g a l ∈ O) (h : HasIntegralMonicTriangularBasis mo O V) : HasIntegralMonicTriangularBasis mo O (V.map (linearSubst g).toLinearMap) := by
  obtain ⟨r, G, hspan, hO, hmon, hinj⟩ := h
  refine ⟨r, fun s => linearSubst g (G s), ?_, ?_, ?_, ?_⟩
  · rw [← hspan, Submodule.map_span, ← Set.range_comp]; rfl
  · intro s β; exact (linearSubst_mem_polyWithCoeffsIn hgO (mem_polyWithCoeffsIn_iff.mpr fun β => hO s β)) β
  · intro s
    have k := preservesLeading_of_isLowerUnitriangular hmo hg (G s)
    unfold MonomialOrder.Monic; rw [k.2]; exact hmon s
  · intro s t hst
    apply hinj
    simp only at hst ⊢
    rwa [(preservesLeading_of_isLowerUnitriangular hmo hg (G s)).1, (preservesLeading_of_isLowerUnitriangular hmo hg (G t)).1] at hst

end

end Desingularization.LogResolution.AdditivePolynomials.GenericUnitriangular
