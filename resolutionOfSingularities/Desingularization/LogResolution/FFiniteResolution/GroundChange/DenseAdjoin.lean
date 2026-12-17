import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairAgreement
import Desingularization.WeightedSupNorm.NewtonIteration
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LinearSubstitutionUnitNorm
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {m : ℕ}

theorem linearSubst_X {R : Type u} [CommRing R] (g : Matrix (Fin m) (Fin m) R) (a : Fin m) :
    linearSubst g (X a) = ∑ l, C (g a l) * X l := by
  simp [linearSubst]

theorem linearSubst_comp_linearSubst {R : Type u} [CommRing R] (g h : Matrix (Fin m) (Fin m) R) :
    (linearSubst g).comp (linearSubst h) = linearSubst (h * g) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp only [AlgHom.comp_apply, linearSubst_X, map_sum, map_mul, MvPolynomial.algHom_C, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, algebraMap_eq]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem linearSubst_linearSubst {R : Type u} [CommRing R] (g h : Matrix (Fin m) (Fin m) R) (F : MvPolynomial (Fin m) R) :
    linearSubst g (linearSubst h F) = linearSubst (h * g) F := by
  rw [← linearSubst_comp_linearSubst g h]; rfl

theorem linearSubst_one {R : Type u} [CommRing R] (F : MvPolynomial (Fin m) R) :
    linearSubst (1 : Matrix (Fin m) (Fin m) R) F = F := by
  have : linearSubst (1 : Matrix (Fin m) (Fin m) R) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [linearSubst_X, Matrix.one_apply]
  rw [this]; rfl

theorem map_linearSubst {κ R : Type u} [CommRing κ] [CommRing R] (φ : κ →+* R) (g : Matrix (Fin m) (Fin m) κ)
    (G : MvPolynomial (Fin m) κ) : map φ (linearSubst g G) = linearSubst (g.map φ) (map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algHom_C]
  | add f g' hf hg => simp only [map_add, hf, hg]
  | mul_X f a hf => simp [map_mul, hf, linearSubst_X, map_sum]

theorem spanMap_le_comap_spanMap_image_linearSubst {κ R : Type u} [CommRing κ] [CommRing R] (φ : κ →+* R) (g : Matrix (Fin m) (Fin m) κ)
    (J : Set (MvPolynomial (Fin m) κ)) :
    Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap φ J ≤ (Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap φ (linearSubst g '' J)).comap (linearSubst (g.map φ)).toLinearMap := by
  unfold Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap
  rw [Submodule.span_le]
  rintro _ ⟨G, hG, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, ← map_linearSubst]
  exact Submodule.subset_span ⟨linearSubst g G, ⟨G, hG, rfl⟩, rfl⟩

theorem linearSubst_diagonal_inv_image_image {κ : Type u} [Field κ] (d : Fin m → κ) (hd : ∀ a, d a ≠ 0) (J : Set (MvPolynomial (Fin m) κ)) :
    linearSubst (Matrix.diagonal d⁻¹) '' (linearSubst (Matrix.diagonal d) '' J) = J := by
  rw [Set.image_image]
  have : ∀ G, linearSubst (Matrix.diagonal d⁻¹) (linearSubst (Matrix.diagonal d) G) = G := by
    intro G
    rw [linearSubst_linearSubst, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i => d i * d⁻¹ i) = fun _ => (1 : κ) := by
      funext i; simp [hd i]
    rw [h1, Matrix.diagonal_one]
    exact linearSubst_one G
  simp [this]

theorem diagonal_mul_mul_diagonal_apply {R : Type u} [CommRing R] (x y : Fin m → R) (M : Matrix (Fin m) (Fin m) R) (a l : Fin m) :
    (Matrix.diagonal x * M * Matrix.diagonal y) a l = x a * M a l * y l := by
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem isWound_image_linearSubst_diagonal {κ : Type u} [Field κ] (d : Fin m → κ) (hd : ∀ a, d a ≠ 0)
    (J : Set (MvPolynomial (Fin m) κ)) : IsWound J → IsWound (linearSubst (Matrix.diagonal d) '' J) := by
  intro hW γ hS h0
  set φ : κ →+* Polynomial (SeparableClosure κ) := Polynomial.C.comp (algebraMap κ (SeparableClosure κ)) with hφ
  have hφi : Function.Injective φ := (Polynomial.C_injective).comp (algebraMap κ (SeparableClosure κ)).injective
  have hφ0 : ∀ z : κ, z ≠ 0 → φ z ≠ 0 := fun z hz h => hz (hφi (h.trans (map_zero φ).symm))
  have hDm : ∀ e : Fin m → κ, (Matrix.diagonal e).map φ = Matrix.diagonal (fun a => φ (e a)) :=
    fun e => Matrix.diagonal_map (map_zero φ)
  set γ' := Matrix.diagonal (fun a => φ (d a)) * γ * Matrix.diagonal (fun a => φ (d⁻¹ a)) with hγ'
  have hent : ∀ a l, γ' a l = φ (d a) * γ a l * φ (d⁻¹ l) := by
    intro a l; rw [hγ', diagonal_mul_mul_diagonal_apply]
  have hinv : ∀ a, φ (d a) * φ (d⁻¹ a) = 1 := by
    intro a; rw [← map_mul, Pi.inv_apply, mul_inv_cancel₀ (hd a), map_one]
  have hStab : MemUnitriangularStabilizer φ J γ' := by
    refine ⟨⟨fun a => ?_, fun a l hal => ?_⟩, fun G hG => ?_⟩
    · rw [hent, hS.1.1 a, mul_one, hinv]
    · rw [hent, hS.1.2 a l hal, mul_zero, zero_mul]
    · have h1 : linearSubst ((Matrix.diagonal d).map φ) G ∈ Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap φ (linearSubst (Matrix.diagonal d) '' J) :=
        spanMap_le_comap_spanMap_image_linearSubst φ (Matrix.diagonal d) J hG
      have h2 := hS.2 _ h1
      have h3 := spanMap_le_comap_spanMap_image_linearSubst φ (Matrix.diagonal d⁻¹) _ h2
      rw [linearSubst_diagonal_inv_image_image d hd J] at h3
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, linearSubst_linearSubst, linearSubst_linearSubst, hDm, hDm] at h3
      rwa [hγ', Matrix.mul_assoc]
  have h0' : (γ'.map fun f => f.coeff 0) = 1 := by
    refine Matrix.ext fun a l => ?_
    have := congrFun (congrFun h0 a) l
    simp only [Matrix.map_apply] at this ⊢
    rw [hent, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, this]
    rw [Matrix.one_apply]
    split_ifs with hal
    · subst hal; rw [mul_one, ← Polynomial.mul_coeff_zero, hinv, Polynomial.coeff_one_zero]
    · rw [mul_zero, zero_mul]
  have h1 := hW γ' hStab h0'
  refine Matrix.ext fun a l => ?_
  have := congrFun (congrFun h1 a) l
  rw [hent, Matrix.one_apply] at this
  rw [Matrix.one_apply]
  split_ifs with hal
  · subst hal; exact hS.1.1 a
  · rw [if_neg hal] at this
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' (hφ0 _ (hd a))
      · exact h'
    · exact absurd h (hφ0 _ (inv_ne_zero (hd l)))

theorem isWoundLinearSubstDiagonalIff : IsWoundLinearSubstDiagonalIff := by
  intro κ _ m d hd J
  refine ⟨isWound_image_linearSubst_diagonal d hd J, fun h => ?_⟩
  have := isWound_image_linearSubst_diagonal (d⁻¹) (fun a => inv_ne_zero (hd a)) _ h
  rwa [linearSubst_diagonal_inv_image_image d hd J] at this

section
variable {P : Type u} [NormedField P] (P₀ : Subfield P)

private noncomputable def additiveUnitNorm (a : Additive P₀ˣ) : ℝ := ‖(((Additive.toMul a : P₀ˣ) : P₀) : P)‖

private lemma unitNorm_add (a b : Additive P₀ˣ) : additiveUnitNorm P₀ (a + b) = additiveUnitNorm P₀ a * additiveUnitNorm P₀ b := by
  simp [additiveUnitNorm, toMul_add, norm_mul]

private lemma unitNorm_zero : additiveUnitNorm P₀ 0 = 1 := by simp [additiveUnitNorm]

private lemma unitNorm_neg (a : Additive P₀ˣ) : additiveUnitNorm P₀ (-a) = (additiveUnitNorm P₀ a)⁻¹ := by
  have h := unitNorm_add P₀ (-a) a
  rw [neg_add_cancel, unitNorm_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

private def normOneUnits : AddSubgroup (Additive P₀ˣ) where
  carrier := {a | additiveUnitNorm P₀ a = 1}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [unitNorm_add, ha, hb, one_mul]
  zero_mem' := unitNorm_zero P₀
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at *; rw [unitNorm_neg, ha, inv_one]

private lemma mem_iff_unitNorm_eq_one (a : Additive P₀ˣ) : a ∈ normOneUnits P₀ ↔ additiveUnitNorm P₀ a = 1 := Iff.rfl

private lemma exists_nsmul_eq_of_isAlgClosed [IsAlgClosed P₀] (n : ℕ) (hn : n ≠ 0) (u : normOneUnits P₀) : ∃ v : normOneUnits P₀, n • v = u := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul (u : Additive P₀ˣ) : P₀ˣ) : P₀)
    (Nat.pos_of_ne_zero hn)
  have hz0 : z ≠ 0 := by
    rintro rfl; rw [zero_pow hn] at hz; exact (Units.ne_zero _) hz.symm
  have hv : additiveUnitNorm P₀ (Additive.ofMul (Units.mk0 z hz0)) = 1 := by
    have h1 : additiveUnitNorm P₀ (Additive.ofMul (Units.mk0 z hz0)) ^ n = 1 := by
      have hu := (mem_iff_unitNorm_eq_one P₀ _).1 u.2
      rw [← hu]; simp only [additiveUnitNorm, toMul_ofMul, Units.val_mk0, ← norm_pow, ← hz]; rfl
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 h1
  refine ⟨⟨_, hv⟩, ?_⟩
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Units.ext
  simp [hz]

@[instance_reducible] private noncomputable def normOneUnitsDivisibleBy [IsAlgClosed P₀] : DivisibleBy (normOneUnits P₀) ℕ :=
  divisibleByOfSMulRightSurj _ _ fun {n} hn u => exists_nsmul_eq_of_isAlgClosed P₀ n hn u

end

theorem existsSectionOfIsAlgClosed : ExistsSectionOfIsAlgClosed := by
  intro P _ _ P₀ hac hon
  have hx : ∀ y : ℝ, ∃ x : Additive P₀ˣ, additiveUnitNorm P₀ x = Real.exp y := by
    intro y
    obtain ⟨x, hx, hxn⟩ := hon _ (Real.exp_pos y).le
    have h0 : (⟨x, hx⟩ : P₀) ≠ 0 := by
      intro h
      have h' : x = 0 := congrArg Subtype.val h
      rw [h', norm_zero] at hxn; exact (Real.exp_pos y).ne' hxn.symm
    exact ⟨Additive.ofMul (Units.mk0 _ h0), by simp [additiveUnitNorm, hxn]⟩
  choose xf hxf using hx
  let _ : DivisibleBy (normOneUnits P₀) ℕ := normOneUnitsDivisibleBy P₀
  let _ : DivisibleBy (normOneUnits P₀) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible (normOneUnits P₀)).extension_property_addMonoidHom
    (normOneUnits P₀).subtype Subtype.val_injective (AddMonoidHom.id _)
  have hrU : ∀ a (ha : a ∈ normOneUnits P₀), r a = ⟨a, ha⟩ := fun a ha => DFunLike.congr_fun hr ⟨a, ha⟩
  set t : Additive P₀ˣ →+ Additive P₀ˣ := AddMonoidHom.id _ - (normOneUnits P₀).subtype.comp r with ht
  have ht_U : ∀ a ∈ normOneUnits P₀, t a = 0 := by
    intro a ha
    simp [ht, hrU a ha]
  have ht_n : ∀ a, additiveUnitNorm P₀ (t a) = additiveUnitNorm P₀ a := by
    intro a
    have h1 : additiveUnitNorm P₀ ((r a : Additive P₀ˣ)) = 1 := (r a).2
    have e : t a = a + -((r a : Additive P₀ˣ)) := by
      rw [ht, AddMonoidHom.sub_apply, sub_eq_add_neg]; rfl
    rw [e, unitNorm_add, unitNorm_neg, h1, inv_one, mul_one]
  let s : ℝ →+ Additive P₀ˣ := AddMonoidHom.mk' (fun y => t (xf y)) (by
    intro y₁ y₂
    have hm : xf (y₁ + y₂) - xf y₁ - xf y₂ ∈ normOneUnits P₀ := by
      rw [mem_iff_unitNorm_eq_one, sub_eq_add_neg, sub_eq_add_neg, unitNorm_add, unitNorm_add, unitNorm_neg, unitNorm_neg, hxf, hxf, hxf,
        Real.exp_add]
      field_simp
    have h := ht_U _ hm
    rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h
    exact h)
  refine ⟨(Units.map (P₀.subtype : P₀ →* P)).comp (AddMonoidHom.toMultiplicativeLeft s), fun a => ⟨?_, ?_⟩⟩
  · simp
  · have := ht_n (xf (Multiplicative.toAdd a))
    rw [hxf] at this
    rw [← this]
    rfl

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LinearSubstitutionUnitNorm

open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm

variable {N : Type u} [NormedField N] [IsUltrametricDist N]

def HasGaussNorm (K' : Subfield N) (T : N) : Prop :=
  ∀ (n : ℕ) (a : Fin n → K'), ‖∑ i, (a i : N) * T ^ (i : ℕ)‖ = ⨆ i, ‖(a i : N)‖ * ‖T‖ ^ (i : ℕ)

def IsDenseAdjoin (K' : Subfield N) (T : N) : Prop :=
  ∀ y : N, ∀ ε > 0, ∃ z ∈ Subfield.closure ((K' : Set N) ∪ {T}), ‖y - z‖ < ε

def IsTriviallyNormed (C : Subfield N) : Prop := ∀ x ∈ C, x ≠ 0 → ‖x‖ = 1

section
variable {C : Subfield N} {T : N}

private lemma norm_sub_le_max (a b : N) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; simpa using IsUltrametricDist.norm_add_le_max a (-b)

private lemma norm_sub_eq_max_of_norm_ne (a b : N) (h : ‖a‖ ≠ ‖b‖) : ‖a - b‖ = max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rwa [norm_neg]), norm_neg]

private lemma norm_eq_one_of_mem (hC : IsTriviallyNormed C) {c : N} (hc : c ∈ C) (hc0 : c ≠ 0) : ‖c‖ = 1 := hC c hc hc0

private def HasLeadingTerm (C : Subfield N) (T x : N) (k : ℤ) (c : N) : Prop :=
  c ∈ C ∧ c ≠ 0 ∧ ‖x - c * T ^ k‖ < ‖T‖ ^ k

private lemma norm_eq_norm_zpow_of_hasLeadingTerm (hC : IsTriviallyNormed C) (hT0 : 0 < ‖T‖) {x : N} {k : ℤ} {c : N} (h : HasLeadingTerm C T x k c) :
    ‖x‖ = ‖T‖ ^ k := by
  have h1 : ‖c * T ^ k‖ = ‖T‖ ^ k := by rw [norm_mul, norm_eq_one_of_mem hC h.1 h.2.1, one_mul, norm_zpow]
  have e : x = (x - c * T ^ k) + c * T ^ k := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact h.2.2.ne), h1]
  exact max_eq_right h.2.2.le

private lemma hasLeadingTerm_aeval_trailingCoeff (hC : IsTriviallyNormed C) (hT0 : 0 < ‖T‖) (hT1 : ‖T‖ < 1) (Q : C[X]) (hQ : Q ≠ 0) :
    HasLeadingTerm C T (aeval T Q) (Q.natTrailingDegree : ℤ) (Q.trailingCoeff : N) := by
  refine ⟨Q.trailingCoeff.2, ?_, ?_⟩
  · intro h; exact hQ (Polynomial.trailingCoeff_eq_zero.1 (Subtype.ext h))
  set i0 := Q.natTrailingDegree
  rw [zpow_natCast, zpow_natCast, aeval_eq_sum_range]
  have hi0 : i0 ∈ Finset.range (Q.natDegree + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le Q.natTrailingDegree_le_natDegree)
  rw [← Finset.add_sum_erase _ _ hi0]
  have e1 : Q.coeff i0 • T ^ i0 = (Q.trailingCoeff : N) * T ^ i0 := by
    rw [Algebra.smul_def]; rfl
  rw [e1, add_sub_cancel_left]
  have hb : ‖T‖ ^ (i0 + 1) < ‖T‖ ^ i0 := pow_lt_pow_right_of_lt_one₀ hT0 hT1 (Nat.lt_succ_self _)
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_) hb
  intro i hi
  have hne := Finset.ne_of_mem_erase hi
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_smul, norm_zero]; positivity
  · rw [Algebra.smul_def, norm_mul, norm_pow]
    have hc : ‖(algebraMap C N) (Q.coeff i)‖ ≤ 1 := by
      by_cases h0 : Q.coeff i = 0
      · rw [h0, map_zero, norm_zero]; exact zero_le_one
      · exact (norm_eq_one_of_mem hC (Q.coeff i).2 (fun h => h0 (Subtype.ext h))).le
    calc ‖(algebraMap C N) (Q.coeff i)‖ * ‖T‖ ^ i ≤ 1 * ‖T‖ ^ (i0 + 1) :=
          mul_le_mul hc (pow_le_pow_of_le_one hT0.le hT1.le hgt) (by positivity) zero_le_one
      _ = _ := one_mul _

private lemma hasLeadingTerm_div (hC : IsTriviallyNormed C) (hT0 : 0 < ‖T‖) {y z : N} {i j : ℤ} {c1 c2 : N}
    (hy : HasLeadingTerm C T y i c1) (hz : HasLeadingTerm C T z j c2) : HasLeadingTerm C T (y / z) (i - j) (c1 / c2) := by
  have hT : T ≠ 0 := norm_pos_iff.1 hT0
  have hz0 : ‖z‖ = ‖T‖ ^ j := norm_eq_norm_zpow_of_hasLeadingTerm hC hT0 hz
  have hzne : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz0; exact (zpow_pos hT0 j).ne' hz0.symm
  refine ⟨C.div_mem hy.1 hz.1, div_ne_zero hy.2.1 hz.2.1, ?_⟩
  set d1 := y - c1 * T ^ i
  set d2 := z - c2 * T ^ j
  have hc2 : c2 ≠ 0 := hz.2.1
  have key : y / z - c1 / c2 * T ^ (i - j) = (d1 - c1 / c2 * T ^ (i - j) * d2) / z := by
    rw [eq_div_iff hzne]
    simp only [d1, d2]
    rw [zpow_sub₀ hT]
    field_simp
    ring
  rw [key, norm_div, hz0, zpow_sub₀ hT0.ne']
  rw [div_lt_div_iff_of_pos_right (zpow_pos hT0 j)]
  have hA : ‖c1 / c2 * T ^ (i - j) * d2‖ < ‖T‖ ^ i := by
    rw [norm_mul, norm_mul, norm_div, norm_eq_one_of_mem hC hy.1 hy.2.1, norm_eq_one_of_mem hC hz.1 hc2, div_one, one_mul, norm_zpow,
      zpow_sub₀ hT0.ne']
    calc ‖T‖ ^ i / ‖T‖ ^ j * ‖d2‖ < ‖T‖ ^ i / ‖T‖ ^ j * ‖T‖ ^ j :=
          mul_lt_mul_of_pos_left hz.2.2 (div_pos (zpow_pos hT0 i) (zpow_pos hT0 j))
      _ = ‖T‖ ^ i := div_mul_cancel₀ _ (zpow_pos hT0 j).ne'
  calc ‖d1 - c1 / c2 * T ^ (i - j) * d2‖ ≤ max ‖d1‖ ‖c1 / c2 * T ^ (i - j) * d2‖ :=
        norm_sub_le_max _ _
    _ < ‖T‖ ^ i := max_lt hy.2.2 hA

private lemma closure_union_singleton_le_range_aeval (T : N) :
    Subring.closure ((C : Set N) ∪ {T}) ≤ (Polynomial.aeval (R := C) T).range.toSubring := by
  rw [Subring.closure_le]
  rintro x (hx | hx)
  · exact ⟨Polynomial.C ⟨x, hx⟩, by show aeval T (Polynomial.C _) = x; rw [aeval_C]; rfl⟩
  · rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨Polynomial.X, by simp⟩

private lemma exists_mem_norm_sub_mul_zpow_lt_norm (hC : IsTriviallyNormed C) (hT0 : 0 < ‖T‖) {e z : N} {k : ℤ} {c : N} (hL : HasLeadingTerm C T z k c)
    (hz : ‖e - z‖ < ‖e‖) (hzn : ‖z‖ = ‖e‖) : ∃ k : ℤ, ∃ c ∈ C, c ≠ 0 ∧ ‖e - c * T ^ k‖ < ‖e‖ := by
  refine ⟨k, c, hL.1, hL.2.1, ?_⟩
  have hzL := norm_eq_norm_zpow_of_hasLeadingTerm hC hT0 hL
  calc ‖e - c * T ^ k‖ = ‖(e - z) + (z - c * T ^ k)‖ := by ring_nf
    _ ≤ max ‖e - z‖ ‖z - c * T ^ k‖ := IsUltrametricDist.norm_add_le_max _ _
    _ < ‖e‖ := max_lt hz (by rw [← hzn, hzL]; exact hL.2.2)

theorem exists_leadingTerm_norm_sub_lt {C E : Subfield N} {T : N} (hC : IsTriviallyNormed C) (hT0 : 0 < ‖T‖) (hT1 : ‖T‖ < 1)
    (hE : (E : Set N) = closure (Subfield.closure ((C : Set N) ∪ {T}) : Set N)) {e : N} (he : e ∈ E)
    (he0 : e ≠ 0) : ∃ k : ℤ, ∃ c ∈ C, c ≠ 0 ∧ ‖e - c * T ^ k‖ < ‖e‖ := by
  have hepos : 0 < ‖e‖ := norm_pos_iff.2 he0
  have he' : e ∈ closure (Subfield.closure ((C : Set N) ∪ {T}) : Set N) := by
    rw [← hE]; exact he
  obtain ⟨z, hzS, hz⟩ := Metric.mem_closure_iff.1 he' _ hepos
  rw [dist_eq_norm] at hz
  have hzn : ‖z‖ = ‖e‖ := by
    have e2 : z = e - (e - z) := by ring
    rw [e2, norm_sub_eq_max_of_norm_ne _ _ (ne_of_gt hz)]
    exact max_eq_left hz.le
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; exact hepos.ne hzn
  obtain ⟨y1, hy1, z1, hz1, hyz⟩ := Subfield.mem_closure_iff.1 hzS
  obtain ⟨P, hP⟩ := closure_union_singleton_le_range_aeval T hy1
  obtain ⟨Q, hQ⟩ := closure_union_singleton_le_range_aeval T hz1
  have hz1ne : z1 ≠ 0 := by intro h; rw [h, div_zero] at hyz; exact hz0 hyz.symm
  have hy1ne : y1 ≠ 0 := by intro h; rw [h, zero_div] at hyz; exact hz0 hyz.symm
  have hP0 : P ≠ 0 := by intro h; apply hy1ne; rw [← hP, h]; simp
  have hQ0 : Q ≠ 0 := by intro h; apply hz1ne; rw [← hQ, h]; simp
  have hL := hasLeadingTerm_div hC hT0 (hasLeadingTerm_aeval_trailingCoeff hC hT0 hT1 P hP0) (hasLeadingTerm_aeval_trailingCoeff hC hT0 hT1 Q hQ0)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hP hQ
  rw [show aeval T P = y1 from hP, show aeval T Q = z1 from hQ, hyz] at hL
  exact exists_mem_norm_sub_mul_zpow_lt_norm hC hT0 hL hz hzn

theorem exists_norm_eq_zpow {C E : Subfield N} {T : N} (hC : IsTriviallyNormed C) (hT0 : 0 < ‖T‖) (hT1 : ‖T‖ < 1)
    (hE : (E : Set N) = closure (Subfield.closure ((C : Set N) ∪ {T}) : Set N)) {e : N} (he : e ∈ E)
    (he0 : e ≠ 0) : ∃ k : ℤ, ‖e‖ = ‖T‖ ^ k := by
  obtain ⟨k, c, hc, hc0, h⟩ := exists_leadingTerm_norm_sub_lt hC hT0 hT1 hE he he0
  refine ⟨k, ?_⟩
  have h1 : ‖c * T ^ k‖ = ‖T‖ ^ k := by rw [norm_mul, norm_eq_one_of_mem hC hc hc0, one_mul, norm_zpow]
  have e2 : c * T ^ k = e - (e - c * T ^ k) := by ring
  rw [e2, norm_sub_eq_max_of_norm_ne _ _ (ne_of_gt h), max_eq_left h.le] at h1
  exact h1

theorem exists_norm_sub_mul_zpow_lt_of_norm_le_zpow {C E : Subfield N} {T : N} (hC : IsTriviallyNormed C) (hT0 : 0 < ‖T‖) (hT1 : ‖T‖ < 1)
    (hE : (E : Set N) = closure (Subfield.closure ((C : Set N) ∪ {T}) : Set N)) {e : N} (he : e ∈ E)
    (k : ℤ) (hk : ‖e‖ ≤ ‖T‖ ^ k) : ∃ c ∈ C, ‖e - c * T ^ k‖ < ‖T‖ ^ k := by
  rcases hk.lt_or_eq with hlt | heq
  · exact ⟨0, C.zero_mem, by simpa using hlt⟩
  · have he0 : e ≠ 0 := by
      intro h; rw [h, norm_zero] at heq; exact (zpow_pos hT0 k).ne' heq.symm
    obtain ⟨k', c, hc, hc0, h⟩ := exists_leadingTerm_norm_sub_lt hC hT0 hT1 hE he he0
    have hn : ‖e‖ = ‖T‖ ^ k' := by
      have h1 : ‖c * T ^ k'‖ = ‖T‖ ^ k' := by rw [norm_mul, norm_eq_one_of_mem hC hc hc0, one_mul, norm_zpow]
      have e2 : c * T ^ k' = e - (e - c * T ^ k') := by ring
      rw [e2, norm_sub_eq_max_of_norm_ne _ _ (ne_of_gt h), max_eq_left h.le] at h1
      exact h1
    have hkk : k' = k := by
      have := hn.symm.trans heq
      exact zpow_right_injective₀ hT0 hT1.ne this
    subst hkk
    exact ⟨c, hc, by rw [← hn]; exact h⟩

end

theorem exists_nontrivial_relation_of_finrank_lt {E : Subfield N} (K1 : IntermediateField E N) [FiniteDimensional E K1] (m : ℕ)
    (hm : Module.finrank E K1 < m) (v : Fin m → N) (hv : ∀ i, v i ∈ K1) :
    ∃ e : Fin m → N, (∀ i, e i ∈ E) ∧ (∃ i, e i ≠ 0) ∧ ∑ i, e i * v i = 0 := by
  let w : Fin m → K1 := fun i => ⟨v i, hv i⟩
  have hni : ¬ LinearIndependent E w := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨g, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hni
  refine ⟨fun i => (g i : N), fun i => (g i).2, ⟨i, fun h => hi (Subtype.ext h)⟩, ?_⟩
  have h2 := congrArg (fun z : K1 => (z : N)) hsum
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, IntermediateField.coe_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def]; rfl

theorem norm_le_one_of_monic_of_eval_eq_zero (f : N[X]) (hm : f.Monic) (hc : ∀ i, ‖f.coeff i‖ ≤ 1) {u : N}
    (hu : f.eval u = 0) : ‖u‖ ≤ 1 := by
  by_contra h
  push Not at h
  set d := f.natDegree with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm h0
    rw [this, eval_one] at hu; exact one_ne_zero hu
  rw [eval_eq_sum_range, Finset.sum_range_succ, ← hd, hm.coeff_natDegree, one_mul] at hu
  have hlt : ‖∑ i ∈ Finset.range d, f.coeff i * u ^ i‖ < ‖u ^ d‖ := by
    have hb : ‖∑ i ∈ Finset.range d, f.coeff i * u ^ i‖ ≤ ‖u‖ ^ (d - 1) := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
      rw [norm_mul, norm_pow]
      have hi' : i ≤ d - 1 := by rw [Finset.mem_range] at hi; omega
      calc ‖f.coeff i‖ * ‖u‖ ^ i ≤ 1 * ‖u‖ ^ i := by gcongr; exact hc i
        _ ≤ ‖u‖ ^ (d - 1) := by rw [one_mul]; exact pow_le_pow_right₀ h.le hi'
    refine hb.trans_lt ?_
    rw [norm_pow]
    exact pow_lt_pow_right₀ h (by omega)
  have : u ^ d = -∑ i ∈ Finset.range d, f.coeff i * u ^ i := by
    linear_combination hu
  rw [this, norm_neg] at hlt
  exact lt_irrefl _ hlt

theorem norm_eq_one_of_mem_finiteDimensional {C : Subfield N} (hC : IsTriviallyNormed C) (F : IntermediateField C N) [FiniteDimensional C F]
    {u : N} (hu : u ∈ F) (hu0 : u ≠ 0) : ‖u‖ = 1 := by
  have key : ∀ z : N, z ∈ F → ‖z‖ ≤ 1 := by
    intro z hz
    have hint : IsIntegral C z :=
      (IntermediateField.isIntegral_iff (S := F) (x := ⟨z, hz⟩)).1 (Algebra.IsIntegral.isIntegral _)
    refine norm_le_one_of_monic_of_eval_eq_zero ((minpoly C z).map (algebraMap C N)) ((minpoly.monic hint).map _)
      (fun i => ?_) (by rw [eval_map, ← aeval_def, minpoly.aeval])
    rw [coeff_map]
    by_cases h0 : (minpoly C z).coeff i = 0
    · rw [h0, map_zero, norm_zero]; exact zero_le_one
    · exact (hC _ ((minpoly C z).coeff i).2 (fun h => h0 (Subtype.ext h))).le
  have h1 := key u hu
  have h2 := key u⁻¹ (F.inv_mem hu)
  rw [norm_inv] at h2
  have hp : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have : 1 ≤ ‖u‖ := by
    by_contra hc; push Not at hc
    have := (one_lt_inv₀ hp).2 hc
    linarith
  linarith

theorem sum_ne_zero_of_norm_ne {m : ℕ} (f : Fin m → N) (hne : ∃ i, f i ≠ 0)
    (hd : ∀ i j, i ≠ j → f i ≠ 0 → f j ≠ 0 → ‖f i‖ ≠ ‖f j‖) : ∑ i, f i ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖f j‖) ⟨i₀, Finset.mem_univ _⟩
  have hfi : f i ≠ 0 := by
    intro h
    have := hi i₀ (Finset.mem_univ _)
    rw [h, norm_zero] at this
    exact hi₀ (norm_le_zero_iff.1 this)
  have hpos : 0 < ‖f i‖ := norm_pos_iff.2 hfi
  have hrest : ‖∑ j ∈ Finset.univ.erase i, f j‖ < ‖f i‖ := by
    rcases (Finset.univ.erase i).eq_empty_or_nonempty with he | he
    · rw [he, Finset.sum_empty, norm_zero]; exact hpos
    obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty he f
    refine hle.trans_lt ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    by_cases hfj : f j = 0
    · rw [hfj, norm_zero]; exact hpos
    · exact lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hd j i hji hfj hfi)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  intro h0
  have : ‖f i + ∑ j ∈ Finset.univ.erase i, f j‖ = ‖f i‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest.ne', max_eq_left hrest.le]
  rw [h0, norm_zero] at this
  exact hpos.ne this

private lemma norm_coeff_map_subtype_le_one {C : Subfield N} (hC : IsTriviallyNormed C) (h : C[X]) (i : ℕ) :
    ‖(h.map C.subtype).coeff i‖ ≤ 1 := by
  rw [coeff_map]
  by_cases h0 : (C.subtype (h.coeff i)) = 0
  · rw [h0, norm_zero]; exact zero_le_one
  · exact (hC _ (h.coeff i).2 h0).le

private lemma coeff_map_subtype_mem {C K' : Subfield N} (hCK : (C : Set N) ⊆ K') (h : C[X]) (i : ℕ) :
    (h.map C.subtype).coeff i ∈ K' := by
  rw [coeff_map]; exact hCK (h.coeff i).2

theorem exists_simpleRoot_mem_norm_sub_lt_one (p : ℕ) [Fact p.Prime] [CompleteSpace N] [CharP N p] {K' C S : Subfield N} {es : ℕ}
    {tC : Fin es → C} {tK : Fin es → K'} (hK'c : IsClosed (K' : Set N)) (hSc : IsClosed (S : Set N))
    (hCK : (C : Set N) ⊆ K') (hCS : (C : Set N) ⊆ S) (hC : IsTriviallyNormed C) (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tC)
    (htK : ∀ i, (tK i : N) = tC i) (hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p tK) {y a : N} (hyS : y ∈ S) (hy : ‖y‖ ≤ 1)
    (haK : a ∈ K') (hya : ‖y - a‖ < 1) (g : C[X]) (hg0 : g ≠ 0) (hga : ‖(g.map C.subtype).eval a‖ < 1) :
    ∃ c ∈ S, c ∈ K' ∧ ‖y - c‖ < 1 ∧ ∃ h : C[X], (h.map C.subtype).eval c = 0 ∧
      (h.map C.subtype).derivative.eval c ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  set ι := C.subtype with hι
  have ha1 : ‖a‖ ≤ 1 := by
    have e : a = y + (a - y) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy (by rw [norm_sub_rev]; exact hya.le))
  have hex : ∃ d, ∃ h : C[X], h ≠ 0 ∧ h.natDegree = d ∧ ‖(h.map ι).eval a‖ < 1 := ⟨_, g, hg0, rfl, hga⟩
  classical
  set d0 := Nat.find hex with hd0
  have hspec := Nat.find_spec hex
  rw [← hd0] at hspec
  obtain ⟨h0, hh0, hdeg, hsmall⟩ := hspec
  have hmin : ∀ h : C[X], h ≠ 0 → h.natDegree < d0 → 1 ≤ ‖(h.map ι).eval a‖ := by
    intro h hh hlt
    by_contra hc
    push Not at hc
    exact Nat.find_min hex hlt ⟨h, hh, rfl, hc⟩
  have hdpos : h0.natDegree ≠ 0 := by
    intro hz
    rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.map_C, eval_C] at hsmall
    have hc0 : h0.coeff 0 ≠ 0 := by
      intro hc; apply hh0; rw [Polynomial.eq_C_of_natDegree_eq_zero hz, hc, map_zero]
    have : ι (h0.coeff 0) ≠ 0 := by simpa [hι] using hc0
    have h1 : ‖ι (h0.coeff 0)‖ = 1 := hC _ (h0.coeff 0).2 this
    rw [h1] at hsmall
    exact lt_irrefl _ hsmall
  have hder : derivative h0 ≠ 0 := by
    intro hd
    have hq : expand C p (contract p h0) = h0 := expand_contract p hd hp.ne_zero
    set q := contract p h0 with hqdef
    have hq0 : q ≠ 0 := by
      intro h; apply hh0; rw [← hq, h, map_zero]
    have hqd : h0.natDegree = q.natDegree * p := by rw [← hq, natDegree_expand]
    have hqdeg : q.natDegree < d0 := by
      rw [← hdeg, hqd]
      have : q.natDegree ≠ 0 := by
        intro h; apply hdpos; rw [hqd, h, zero_mul]
      exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero this) hp.one_lt
    choose γ hγ using fun j => (hpb (q.coeff j)).exists
    set n := q.natDegree + 1 with hn
    let s : (Fin es → Fin p) → N := fun I => ∑ j ∈ Finset.range n, (γ j I : N) * a ^ j
    have hsK : ∀ I, s I ∈ K' := fun I =>
      sum_mem fun j _ => mul_mem (hCK (γ j I).2) (pow_mem haK j)
    have hid : (h0.map ι).eval a = ∑ I, (∏ i, (tC i : N) ^ (I i : ℕ)) * s I ^ p := by
      rw [← hq, map_expand, expand_eval,
        eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _))]
      simp only [coeff_map, hγ, map_sum, map_mul, map_prod, map_pow, s, sum_pow_char, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [hι, Subfield.coe_subtype, mul_pow, ← pow_mul]
      ring
    have hsmallJ : ∀ J, ‖s J‖ < 1 := by
      intro J
      have ho := (hopb.2 (fun I => ⟨s I, hsK I⟩) J).1
      have hco : ((∑ I, (∏ m, tK m ^ (I m : ℕ)) * (⟨s I, hsK I⟩ : K') ^ p : K') : N) =
          ∑ I, (∏ i, (tC i : N) ^ (I i : ℕ)) * s I ^ p := by
        push_cast [htK]; rfl
      have e1 : ‖(⟨s J, hsK J⟩ : K')‖ = ‖s J‖ := rfl
      have e2 : ‖(∑ I, (∏ m, tK m ^ (I m : ℕ)) * (⟨s I, hsK I⟩ : K') ^ p : K')‖ =
          ‖((∑ I, (∏ m, tK m ^ (I m : ℕ)) * (⟨s I, hsK I⟩ : K') ^ p : K') : N)‖ := rfl
      rw [e1, e2, hco, ← hid] at ho
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 (ho.trans_lt hsmall)
    have hlc : q.coeff q.natDegree ≠ 0 := by
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.2 hq0
    obtain ⟨J, hJ⟩ : ∃ J, γ q.natDegree J ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hlc
      rw [hγ]
      simp [hc, zero_pow hp.ne_zero]
    let hJp : C[X] := ∑ j ∈ Finset.range n, Polynomial.monomial j (γ j J)
    have hcoef : ∀ m, hJp.coeff m = if m < n then γ m J else 0 := by
      intro m
      simp only [hJp, finsetSum_coeff, coeff_monomial]
      split_ifs with hm
      · rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_range.2 hm) h
      · refine Finset.sum_eq_zero fun b hb => ?_
        have : b ≠ m := fun h => hm (h ▸ Finset.mem_range.1 hb)
        simp [this]
    have hJ0 : hJp ≠ 0 := by
      intro h
      have := hcoef q.natDegree
      rw [h, coeff_zero, if_pos (Nat.lt_succ_self _)] at this
      exact hJ this.symm
    have hJdeg : hJp.natDegree ≤ q.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [hcoef, if_neg]
      have : q.natDegree < m := by exact_mod_cast hm
      omega
    have hJe : (hJp.map ι).eval a = s J := by
      simp only [hJp, Polynomial.map_sum, map_monomial, eval_finsetSum, eval_monomial, s, hι,
        Subfield.coe_subtype]
    have := hmin hJp hJ0 (lt_of_le_of_lt hJdeg hqdeg)
    rw [hJe] at this
    exact absurd (hsmallJ J) (not_lt.2 this)
  have hdm : ‖((derivative h0).map ι).eval a‖ = 1 := by
    refine le_antisymm ?_ (hmin _ hder (hdeg ▸ natDegree_derivative_lt hdpos))
    rw [← derivative_map]; exact Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.norm_eval_derivative_le_one _ (norm_coeff_map_subtype_le_one hC h0) ha1
  rw [← derivative_map] at hdm
  set f := h0.map ι with hf
  have hfc := norm_coeff_map_subtype_le_one hC h0
  obtain ⟨c, hcK, hc0, hca, hcd, hc1⟩ := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.exists_root_of_norm_eval_lt_sq K' hK'c f hfc (coeff_map_subtype_mem hCK h0) a ha1 haK
    (by rw [hdm, one_pow]; exact hsmall)
  rw [hdm] at hca hcd
  have hfy : ‖f.eval y‖ < 1 := by
    have e : f.eval y = (f.eval y - f.eval a) + f.eval a := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt ((Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.norm_eval_sub_eval_le f hfc hy ha1).trans_lt hya) hsmall)
  have hdy : ‖f.derivative.eval y‖ = 1 := by
    rw [← hdm]
    exact Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.norm_eq_of_norm_sub_lt
      ((Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.norm_eval_derivative_sub_le f hfc hy ha1).trans_lt (hdm ▸ hya))
  obtain ⟨c', hc'S, hc'0, hc'y, -, -⟩ := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.exists_root_of_norm_eval_lt_sq S hSc f hfc
    (fun i => by rw [hf, coeff_map]; exact hCS (h0.coeff i).2) y hy hyS (by rw [hdy, one_pow]; exact hfy)
  rw [hdy] at hc'y
  have hcy : ‖c - y‖ < 1 := by
    have e : c - y = (c - a) + (a - y) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hca ?_)
    rw [norm_sub_rev]; exact hya
  have heq : c = c' := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.eq_of_roots_near_of_norm_eval_derivative f hfc hy hc0 hc'0 (by rw [hdy]; exact hcy)
    (by rw [hdy]; exact hc'y)
  refine ⟨c, heq ▸ hc'S, hcK, by rw [norm_sub_rev]; exact hcy, h0, hc0, ?_⟩
  intro hz
  rw [hz, norm_zero] at hcd
  exact zero_ne_one hcd

namespace GaussValuationSubring

noncomputable abbrev valuationSubring (N : Type u) [NormedField N] [IsUltrametricDist N] : ValuationSubring N := (NormedField.valuation (K := N)).valuationSubring

private lemma mem_valuationSubring_iff {x : N} : x ∈ valuationSubring N ↔ ‖x‖ ≤ 1 := by
  show x ∈ (NormedField.valuation (K := N)).valuationSubring ↔ _
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

private lemma isUnit_iff_norm_eq_one (a : valuationSubring N) : IsUnit a ↔ ‖(a : N)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 := mem_valuationSubring_iff.1 w.val.2
    have h2 := mem_valuationSubring_iff.1 w.inv.2
    have h3 : (w.val : N) * (w.inv : N) = 1 := congrArg Subtype.val w.val_inv
    have h4 : ‖(w.val : N)‖ * ‖(w.inv : N)‖ = 1 := by rw [← norm_mul, h3, norm_one]
    nlinarith [norm_nonneg (w.val : N), norm_nonneg (w.inv : N)]
  · intro h
    have ha0 : (a : N) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    let b : valuationSubring N := ⟨(a : N)⁻¹, mem_valuationSubring_iff.2 (by rw [norm_inv, h, inv_one])⟩
    have hab : a * b = 1 := Subtype.ext (by
      change (a : N) * (a : N)⁻¹ = 1
      exact mul_inv_cancel₀ ha0)
    exact IsUnit.of_mul_eq_one (a := a) b hab

private lemma residue_eq_zero_iff (a : valuationSubring N) : IsLocalRing.residue (valuationSubring N) a = 0 ↔ ‖(a : N)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_norm_eq_one]
  have := mem_valuationSubring_iff.1 a.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h; exact h.ne

def CoeffsMem (K' : Subfield N) (A : (valuationSubring N)[X]) : Prop := ∀ i, ((A.coeff i : valuationSubring N) : N) ∈ K'

noncomputable def eval (x : N) (A : (valuationSubring N)[X]) : N := A.eval₂ (algebraMap (valuationSubring N) N) x

lemma eval_mul (x : N) (A B : (valuationSubring N)[X]) : eval x (A * B) = eval x A * eval x B := eval₂_mul _ _
lemma eval_sub (x : N) (A B : (valuationSubring N)[X]) : eval x (A - B) = eval x A - eval x B := by
  simp [eval, eval₂_sub]
lemma eval_pow (x : N) (A : (valuationSubring N)[X]) (n : ℕ) : eval x (A ^ n) = eval x A ^ n := eval₂_pow _ _ _
lemma eval_C (x : N) (a : valuationSubring N) : eval x (C a) = a := eval₂_C _ _
lemma eval_sum (x : N) {ι : Type*} (s : Finset ι) (f : ι → (valuationSubring N)[X]) : eval x (∑ i ∈ s, f i) = ∑ i ∈ s, eval x (f i) := by
  simp [eval, eval₂_finsetSum]
lemma eval_X (x : N) : eval x (X : (valuationSubring N)[X]) = x := eval₂_X _ _

section
variable {K' : Subfield N}
lemma coeffsMem_add {A B : (valuationSubring N)[X]} (hA : CoeffsMem K' A) (hB : CoeffsMem K' B) : CoeffsMem K' (A + B) := fun i => by
  simp only [coeff_add]; push_cast; exact K'.add_mem (hA i) (hB i)
lemma coeffsMem_neg {A : (valuationSubring N)[X]} (hA : CoeffsMem K' A) : CoeffsMem K' (-A) := fun i => by
  simp only [coeff_neg]; push_cast; exact K'.neg_mem (hA i)
lemma coeffsMem_sub {A B : (valuationSubring N)[X]} (hA : CoeffsMem K' A) (hB : CoeffsMem K' B) : CoeffsMem K' (A - B) := by
  rw [sub_eq_add_neg]; exact coeffsMem_add hA (coeffsMem_neg hB)
lemma coeffsMem_C {a : valuationSubring N} (ha : (a : N) ∈ K') : CoeffsMem K' (C a) := fun i => by
  rw [coeff_C]; split_ifs
  · exact ha
  · simp [K'.zero_mem]
lemma coeffsMem_X : CoeffsMem K' (X : (valuationSubring N)[X]) := fun i => by
  rw [coeff_X]; split_ifs
  · simp [K'.one_mem]
  · simp [K'.zero_mem]
lemma coeffsMem_mul {A B : (valuationSubring N)[X]} (hA : CoeffsMem K' A) (hB : CoeffsMem K' B) : CoeffsMem K' (A * B) := fun i => by
  rw [coeff_mul]; push_cast
  exact K'.sum_mem fun x _ => K'.mul_mem (hA _) (hB _)
lemma coeffsMem_one : CoeffsMem K' (1 : (valuationSubring N)[X]) := by simpa using coeffsMem_C (a := 1) K'.one_mem
lemma coeffsMem_pow {A : (valuationSubring N)[X]} (hA : CoeffsMem K' A) (n : ℕ) : CoeffsMem K' (A ^ n) := by
  induction n with
  | zero => simpa using coeffsMem_one
  | succ n ih => rw [pow_succ]; exact coeffsMem_mul ih hA
lemma coeffsMem_sum {ι : Type*} (s : Finset ι) {f : ι → (valuationSubring N)[X]} (hf : ∀ i ∈ s, CoeffsMem K' (f i)) : CoeffsMem K' (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i; simp [K'.zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact coeffsMem_add (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
end

section
variable {K' : Subfield N} {T π : N}

lemma norm_sum_mul_div_pow_eq_iSup (hG : HasGaussNorm K' T) (hπ : π ∈ K') (hπn : ‖π‖ = ‖T‖) (hT0 : 0 < ‖T‖) (n : ℕ) (b : Fin n → N)
    (hb : ∀ i, b i ∈ K') : ‖∑ i, b i * (T / π) ^ (i : ℕ)‖ = ⨆ i, ‖b i‖ := by
  have := hG n (fun i => ⟨b i * π⁻¹ ^ (i : ℕ), K'.mul_mem (hb i) (K'.pow_mem (K'.inv_mem hπ) _)⟩)
  simp only at this
  have e1 : ∀ i : Fin n, b i * π⁻¹ ^ (i : ℕ) * T ^ (i : ℕ) = b i * (T / π) ^ (i : ℕ) := by
    intro i; rw [div_pow, inv_pow]; ring
  have e2 : ∀ i : Fin n, ‖b i * π⁻¹ ^ (i : ℕ)‖ * ‖T‖ ^ (i : ℕ) = ‖b i‖ := by
    intro i
    rw [norm_mul, norm_pow, norm_inv, hπn, mul_assoc, ← mul_pow, inv_mul_cancel₀ hT0.ne', one_pow, mul_one]
  simp only [e1, e2] at this
  exact this

lemma norm_eval_div_eq_iSup (hG : HasGaussNorm K' T) (hπ : π ∈ K') (hπn : ‖π‖ = ‖T‖) (hT0 : 0 < ‖T‖) (A : (valuationSubring N)[X])
    (hA : CoeffsMem K' A) : ‖eval (T / π) A‖ = ⨆ i : Fin (A.natDegree + 1), ‖((A.coeff i : valuationSubring N) : N)‖ := by
  rw [eval, eval₂_eq_sum_range, Finset.sum_range]
  exact norm_sum_mul_div_pow_eq_iSup hG hπ hπn hT0 _ (fun i => ((A.coeff i : valuationSubring N) : N)) (fun i => hA i)

lemma norm_coeff_le_one (A : (valuationSubring N)[X]) (i : ℕ) : ‖((A.coeff i : valuationSubring N) : N)‖ ≤ 1 := mem_valuationSubring_iff.1 (A.coeff i).2

lemma norm_eval_div_le_one (hG : HasGaussNorm K' T) (hπ : π ∈ K') (hπn : ‖π‖ = ‖T‖) (hT0 : 0 < ‖T‖) (A : (valuationSubring N)[X])
    (hA : CoeffsMem K' A) : ‖eval (T / π) A‖ ≤ 1 := by
  rw [norm_eval_div_eq_iSup hG hπ hπn hT0 A hA]
  exact ciSup_le fun i => norm_coeff_le_one A i

lemma norm_eval_div_lt_one_iff (hG : HasGaussNorm K' T) (hπ : π ∈ K') (hπn : ‖π‖ = ‖T‖) (hT0 : 0 < ‖T‖) (A : (valuationSubring N)[X])
    (hA : CoeffsMem K' A) : ‖eval (T / π) A‖ < 1 ↔ A.map (IsLocalRing.residue (valuationSubring N)) = 0 := by
  rw [norm_eval_div_eq_iSup hG hπ hπn hT0 A hA]
  constructor
  · intro h
    ext i
    rw [coeff_map, coeff_zero, residue_eq_zero_iff]
    by_cases hi : i ≤ A.natDegree
    · exact lt_of_le_of_lt (le_ciSup (f := fun j : Fin (A.natDegree + 1) => ‖((A.coeff j : valuationSubring N) : N)‖)
        (Set.finite_range _).bddAbove ⟨i, Nat.lt_succ_of_le hi⟩) h
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]; simp
  · intro h
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin (A.natDegree + 1) => ‖((A.coeff j : valuationSubring N) : N)‖)
    rw [← hj]
    have := congrArg (fun P => P.coeff j) h
    simp only [coeff_map, coeff_zero] at this
    exact (residue_eq_zero_iff _).1 this

lemma norm_eval_div_eq_one (hG : HasGaussNorm K' T) (hπ : π ∈ K') (hπn : ‖π‖ = ‖T‖) (hT0 : 0 < ‖T‖) (A : (valuationSubring N)[X])
    (hA : CoeffsMem K' A) (h : A.map (IsLocalRing.residue (valuationSubring N)) ≠ 0) : ‖eval (T / π) A‖ = 1 :=
  le_antisymm (norm_eval_div_le_one hG hπ hπn hT0 A hA) (not_lt.1 fun h' => h ((norm_eval_div_lt_one_iff hG hπ hπn hT0 A hA).1 h'))

lemma exists_map_eq_of_norm_coeff_le_one (Q : N[X]) (hQ : ∀ i, ‖Q.coeff i‖ ≤ 1) : ∃ A : (valuationSubring N)[X], A.map (algebraMap (valuationSubring N) N) = Q := by
  have : Q ∈ Polynomial.lifts (algebraMap (valuationSubring N) N) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, mem_valuationSubring_iff.2 (hQ n)⟩, rfl⟩
  rw [Polynomial.lifts_iff_set_range] at this
  exact this

lemma eval_eq_eval_map (x : N) (A : (valuationSubring N)[X]) : eval x A = (A.map (algebraMap (valuationSubring N) N)).eval x := by
  rw [eval, eval_map]

lemma exists_eval₂_eq_mul_eval (x : N) (Q : (↥K')[X]) (hQ : Q ≠ 0) : ∃ β ∈ K', β ≠ 0 ∧ ∃ A : (valuationSubring N)[X], CoeffsMem K' A ∧
    A.map (IsLocalRing.residue (valuationSubring N)) ≠ 0 ∧ Q.eval₂ K'.subtype x = β * eval x A := by
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range (Q.natDegree + 1))
    (fun i => ‖((Q.coeff i : K') : N)‖) ⟨Q.natDegree, Finset.self_mem_range_succ _⟩
  set β : N := ((Q.coeff j : K') : N) with hβ
  have hβ0 : β ≠ 0 := by
    intro h0
    have h1 := hjmax Q.natDegree (Finset.self_mem_range_succ _)
    rw [h0, norm_zero] at h1
    have h2 : ((Q.leadingCoeff : K') : N) = 0 := norm_le_zero_iff.1 h1
    exact hQ (leadingCoeff_eq_zero.1 (Subtype.ext h2))
  set Q2 : N[X] := Q.map K'.subtype * C β⁻¹ with hQ2
  have hc : ∀ i, Q2.coeff i = ((Q.coeff i : K') : N) * β⁻¹ := by
    intro i; rw [hQ2, coeff_mul_C, coeff_map]; rfl
  have hle : ∀ i, ‖Q2.coeff i‖ ≤ 1 := by
    intro i
    rw [hc, norm_mul, norm_inv]
    by_cases hi : i ≤ Q.natDegree
    · have := hjmax i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      rw [mul_inv_le_iff₀ (norm_pos_iff.2 hβ0), one_mul]; exact this
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]; simp
  obtain ⟨A, hA⟩ := exists_map_eq_of_norm_coeff_le_one Q2 hle
  have hAc : ∀ i, ((A.coeff i : valuationSubring N) : N) = Q2.coeff i := by
    intro i; rw [← hA, coeff_map]; rfl
  refine ⟨β, (Q.coeff j).2, hβ0, A, fun i => ?_, ?_, ?_⟩
  · rw [hAc, hc]; exact K'.mul_mem (Q.coeff i).2 (K'.inv_mem (Q.coeff j).2)
  · intro h0
    have := congrArg (fun P => P.coeff j) h0
    simp only [coeff_map, coeff_zero] at this
    rw [residue_eq_zero_iff, hAc, hc, mul_inv_cancel₀ hβ0, norm_one] at this
    exact lt_irrefl _ this
  · rw [eval_eq_eval_map, hA, hQ2, Polynomial.eval_mul, Polynomial.eval_C, eval_map]
    field_simp

lemma exists_norm_sub_eval_div_lt_one (hG : HasGaussNorm K' T) (hD : IsDenseAdjoin K' T) (hT0 : 0 < ‖T‖) (hπ : π ∈ K') (hπn : ‖π‖ = ‖T‖)
    (y : N) (hy : ‖y‖ = 1) : ∃ A B : (valuationSubring N)[X], CoeffsMem K' A ∧ CoeffsMem K' B ∧
      B.map (IsLocalRing.residue (valuationSubring N)) ≠ 0 ∧ ‖y - eval (T / π) A / eval (T / π) B‖ < 1 := by
  have hπ0 : π ≠ 0 := by intro h; rw [h, norm_zero] at hπn; exact hT0.ne hπn
  obtain ⟨z, hz, hyz⟩ := hD y 1 one_pos
  have hz1 : ‖z‖ = 1 := by
    rw [← hy]; apply Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.norm_eq_of_norm_sub_lt; rw [norm_sub_rev, hy]; exact hyz
  set φ : (↥K')[X] →+* N := Polynomial.eval₂RingHom K'.subtype (T / π) with hφ
  have hcl : Subring.closure ((K' : Set N) ∪ {T}) ≤ φ.range := by
    rw [Subring.closure_le]
    rintro s (hs | hs)
    · exact ⟨C ⟨s, hs⟩, by simp [hφ]⟩
    · rw [Set.mem_singleton_iff] at hs
      refine ⟨C ⟨π, hπ⟩ * X, ?_⟩
      simp [hφ, hs]; field_simp
  obtain ⟨u, hu, w, hw, huw⟩ := Subfield.mem_closure_iff.1 hz
  obtain ⟨Qu, rfl⟩ := hcl hu
  obtain ⟨Qw, rfl⟩ := hcl hw
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
  have hw0 : φ Qw ≠ 0 := by intro h; rw [h, div_zero] at huw; exact hz0 huw.symm
  have hu0 : φ Qu ≠ 0 := by intro h; rw [h, zero_div] at huw; exact hz0 huw.symm
  have hQu : Qu ≠ 0 := by intro h; rw [h, map_zero] at hu0; exact hu0 rfl
  have hQw : Qw ≠ 0 := by intro h; rw [h, map_zero] at hw0; exact hw0 rfl
  obtain ⟨βu, hβuK, hβu0, Au, hAuK, hAu0, hAu⟩ := exists_eval₂_eq_mul_eval (T / π) Qu hQu
  obtain ⟨βw, hβwK, hβw0, Bw, hBwK, hBw0, hBw⟩ := exists_eval₂_eq_mul_eval (T / π) Qw hQw
  have e1 : ‖eval (T / π) Au‖ = 1 := norm_eval_div_eq_one hG hπ hπn hT0 Au hAuK hAu0
  have e2 : ‖eval (T / π) Bw‖ = 1 := norm_eval_div_eq_one hG hπ hπn hT0 Bw hBwK hBw0
  have hBe0 : eval (T / π) Bw ≠ 0 := by intro h; rw [h, norm_zero] at e2; exact zero_ne_one e2
  have hzf : z = βu / βw * (eval (T / π) Au / eval (T / π) Bw) := by
    rw [← huw]; simp only [hφ, coe_eval₂RingHom]; rw [hAu, hBw]; field_simp
  have hγ1 : ‖βu / βw‖ = 1 := by
    have := congrArg norm hzf
    simp only [norm_mul, norm_div, e1, e2, div_one, mul_one] at this
    rw [norm_div, ← this, hz1]
  refine ⟨C ⟨βu / βw, mem_valuationSubring_iff.2 hγ1.le⟩ * Au, Bw, coeffsMem_mul (coeffsMem_C (K'.div_mem hβuK hβwK)) hAuK, hBwK, hBw0, ?_⟩
  rw [eval_mul, eval_C, mul_div_assoc, ← hzf]
  exact hyz
end

section
variable {k : Type*} [Field k]

lemma natTrailingDegree_pow {P : k[X]} (hP : P ≠ 0) (n : ℕ) : (P ^ n).natTrailingDegree = n * P.natTrailingDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, natTrailingDegree_mul (pow_ne_zero _ hP) hP, ih]; ring

lemma exists_eq_C_mul_of_homogenized_sum_eq_zero (g : k[X]) (hg : g ≠ 0) (d : ℕ) (hd : g.natDegree ≤ d) (A B : k[X]) (hB : B ≠ 0)
    (h : ∑ i ∈ Finset.range (d + 1), C (g.coeff i) * A ^ i * B ^ (d - i) = 0) : ∃ α : k, A = C α * B := by
  set ι := algebraMap k[X] (RatFunc k) with hι
  have hinj : Function.Injective ι := IsFractionRing.injective k[X] (RatFunc k)
  have hB' : ι B ≠ 0 := fun h0 => hB (hinj (h0.trans (map_zero ι).symm))
  set u := ι A / ι B with hu
  have hCι : ∀ c : k, ι (C c) = algebraMap k (RatFunc k) c := by
    intro c; rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k), Polynomial.algebraMap_apply]; rfl
  have hg0 : aeval u g = 0 := by
    have hs := congrArg ι h
    rw [map_sum, map_zero] at hs
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    have : ι B ^ d * ∑ i ∈ Finset.range (d + 1), g.coeff i • u ^ i = 0 := by
      rw [← hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [map_mul, map_mul, map_pow, map_pow, hCι, Algebra.smul_def, hu, div_pow]
      have e : ι B ^ d = ι B ^ i * ι B ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hid]
      rw [e]; field_simp
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hB')
  have hint : IsIntegral k[X] u := IsIntegral.tower_top (IsAlgebraic.isIntegral ⟨g, hg, hg0⟩)
  obtain ⟨q, hq⟩ := (IsIntegrallyClosed.isIntegral_iff (R := k[X]) (K := RatFunc k)).1 hint
  have hq0 : g.comp q = 0 := by
    rw [comp_eq_aeval]
    apply hinj
    rw [← aeval_algebraMap_apply, map_zero, hq]; exact hg0
  rcases comp_eq_zero_iff.1 hq0 with h1 | ⟨-, h2⟩
  · exact absurd h1 hg
  · refine ⟨q.coeff 0, hinj ?_⟩
    rw [map_mul, ← h2, hq, hu, div_mul_cancel₀ _ hB']
end

end GaussValuationSubring

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring in
theorem exists_mem_norm_sub_lt_one_of_norm_eval_lt_one {K' : Subfield N} {T : N} (hG : HasGaussNorm K' T) (hD : IsDenseAdjoin K' T) (hT0 : 0 < ‖T‖) (hT1 : ‖T‖ < 1)
    {π : N} (hπ : π ∈ K') (hπn : ‖π‖ = ‖T‖) {y : N} (hy : ‖y‖ ≤ 1) (g : N[X])
    (hg : ∀ i, g.coeff i ∈ K' ∧ ‖g.coeff i‖ ≤ 1) (hg1 : ∃ i, ‖g.coeff i‖ = 1) (hgy : ‖g.eval y‖ < 1) :
    ∃ a ∈ K', ‖y - a‖ < 1 := by
  rcases lt_or_eq_of_le hy with hy1 | hy1
  · exact ⟨0, K'.zero_mem, by simpa using hy1⟩
  set x := T / π with hx
  obtain ⟨A, B, hAK, hBK, hB0, hyz⟩ := exists_norm_sub_eval_div_lt_one hG hD hT0 hπ hπn y hy1
  set res := IsLocalRing.residue (valuationSubring N) with hres
  have eB : ‖Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B‖ = 1 := norm_eval_div_eq_one hG hπ hπn hT0 B hBK hB0
  have hBe0 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ≠ 0 := by intro h; rw [h, norm_zero] at eB; exact zero_ne_one eB
  have eA : ‖Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A‖ ≤ 1 := norm_eval_div_le_one hG hπ hπn hT0 A hAK
  set z := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B with hz
  have hz1 : ‖z‖ ≤ 1 := by rw [hz, norm_div, eB, div_one]; exact eA
  have hgz : ‖g.eval z‖ < 1 := by
    have h1 := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.norm_eval_sub_eval_le g (fun i => (hg i).2) hz1 hy
    have e : g.eval z = (g.eval z - g.eval y) + g.eval y := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h1.trans_lt ?_) hgy)
    rw [norm_sub_rev]; exact hyz
  obtain ⟨G, hGg⟩ := exists_map_eq_of_norm_coeff_le_one g (fun i => (hg i).2)
  have hGc : ∀ i, ((G.coeff i : valuationSubring N) : N) = g.coeff i := by
    intro i; rw [← hGg, coeff_map]; rfl
  set d := G.natDegree with hd
  set H : (valuationSubring N)[X] := ∑ i ∈ Finset.range (d + 1), C (G.coeff i) * A ^ i * B ^ (d - i) with hH
  have hHK : CoeffsMem K' H := coeffsMem_sum _ fun i _ =>
    coeffsMem_mul (coeffsMem_mul (coeffsMem_C (by rw [hGc]; exact (hg i).1)) (coeffsMem_pow hAK _)) (coeffsMem_pow hBK _)
  have hevH : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x H = Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ d * g.eval z := by
    have hgd : g.natDegree < d + 1 := by
      rw [← hGg]; exact Nat.lt_succ_of_le (natDegree_map_le)
    rw [eval_eq_sum_range' hgd, Finset.mul_sum, hH]
    rw [Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_mul, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_mul, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_C, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_pow, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_pow, hGc, hz, div_pow]
    have e : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ d = Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ i * Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hid]
    rw [e]; field_simp
  have hHlt : ‖Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x H‖ < 1 := by
    rw [hevH, norm_mul, norm_pow, eB, one_pow, one_mul]; exact hgz
  have hH0 := (norm_eval_div_lt_one_iff hG hπ hπn hT0 H hHK).1 hHlt
  have hgbar : G.map res ≠ 0 := by
    obtain ⟨i, hi⟩ := hg1
    intro h0
    have := congrArg (fun P => P.coeff i) h0
    simp only [coeff_map, coeff_zero] at this
    rw [hres, residue_eq_zero_iff, hGc, hi] at this
    exact lt_irrefl _ this
  have hsum : ∑ i ∈ Finset.range (d + 1), C ((G.map res).coeff i) * (A.map res) ^ i * (B.map res) ^ (d - i) = 0 := by
    rw [← hH0, hH, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, map_C, coeff_map]
  obtain ⟨α, hα⟩ := exists_eq_C_mul_of_homogenized_sum_eq_zero (G.map res) hgbar d (natDegree_map_le) (A.map res) (B.map res) hB0 hsum
  set j := (B.map res).natDegree with hj
  have hBj : (B.map res).coeff j ≠ 0 := by
    rw [hj]; exact leadingCoeff_ne_zero.2 hB0
  have hBj1 : ‖((B.coeff j : valuationSubring N) : N)‖ = 1 := by
    refine le_antisymm (norm_coeff_le_one B j) (not_lt.1 fun h => hBj ?_)
    rw [coeff_map, hres, residue_eq_zero_iff]; exact h
  have hBj0 : ((B.coeff j : valuationSubring N) : N) ≠ 0 := by intro h; rw [h, norm_zero] at hBj1; exact zero_ne_one hBj1
  set a : N := ((A.coeff j : valuationSubring N) : N) / ((B.coeff j : valuationSubring N) : N) with ha
  have haK : a ∈ K' := K'.div_mem (hAK j) (hBK j)
  have ha1 : ‖a‖ ≤ 1 := by rw [ha, norm_div, hBj1, div_one]; exact norm_coeff_le_one A j
  set a' : valuationSubring N := ⟨a, mem_valuationSubring_iff.2 ha1⟩ with ha'
  have haB : a' * B.coeff j = A.coeff j := Subtype.ext (by
    change a * ((B.coeff j : valuationSubring N) : N) = ((A.coeff j : valuationSubring N) : N)
    rw [ha]; field_simp)
  have hra : res a' = α := by
    have h1 := congrArg (fun P => P.coeff j) hα
    simp only [coeff_map, coeff_C_mul] at h1
    rw [← haB, map_mul] at h1
    exact mul_right_cancel₀ (by rw [← coeff_map]; exact hBj) h1
  have hD0 : (A - C a' * B).map res = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, map_C, hra, hα, sub_self]
  have hDK : CoeffsMem K' (A - C a' * B) := coeffsMem_sub hAK (coeffsMem_mul (coeffsMem_C haK) hBK)
  have hDlt := (norm_eval_div_lt_one_iff hG hπ hπn hT0 _ hDK).2 hD0
  rw [Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_sub, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_mul, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_C, show ((a' : valuationSubring N) : N) = a from rfl] at hDlt
  have hza : ‖z - a‖ < 1 := by
    have e : z - a = (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A - a * Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B) / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B := by rw [hz]; field_simp
    rw [e, norm_div, eB, div_one]; exact hDlt
  refine ⟨a, haK, ?_⟩
  have e : y - a = (y - z) + (z - a) := by ring
  rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hyz hza)

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring in
theorem one_le_norm_pow_sub_mul_zpow_of_not_dvd {K' : Subfield N} {T : N} (hG : HasGaussNorm K' T) (hD : IsDenseAdjoin K' T) (hT0 : 0 < ‖T‖) (hT1 : ‖T‖ < 1)
    {π : N} (hπ : π ∈ K') (hπn : ‖π‖ = ‖T‖) {w : N} (hw : ‖w‖ ≤ 1) (e : ℕ) (k : ℤ) {a : N} (ha : a ∈ K')
    (ha1 : ‖a‖ = 1) (hek : ¬ (e : ℤ) ∣ k) : 1 ≤ ‖w ^ e - a * (T / π) ^ k‖ := by
  by_contra hlt
  push Not at hlt
  have hπ0 : π ≠ 0 := by intro h; rw [h, norm_zero] at hπn; exact hT0.ne hπn
  set x := T / π with hx
  have hx1 : ‖x‖ = 1 := by rw [hx, norm_div, hπn, div_self hT0.ne']
  have hxk : ‖a * x ^ k‖ = 1 := by rw [norm_mul, norm_zpow, hx1, one_zpow, ha1, one_mul]
  set res := IsLocalRing.residue (valuationSubring N) with hres
  obtain ⟨A, B, hAK, hBK, hB0, hA0, hclose⟩ : ∃ A B : (valuationSubring N)[X], CoeffsMem K' A ∧ CoeffsMem K' B ∧
      B.map res ≠ 0 ∧ A.map res ≠ 0 ∧ ‖w ^ e - (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B) ^ e‖ < 1 := by
    by_cases he : e = 0
    · refine ⟨1, 1, coeffsMem_one, coeffsMem_one, ?_, ?_, ?_⟩
      · rw [Polynomial.map_one]; exact one_ne_zero
      · rw [Polynomial.map_one]; exact one_ne_zero
      · simp [he]
    · have hwe : ‖w ^ e‖ = 1 := by
        have := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.norm_eq_of_norm_sub_lt (a := w ^ e) (b := a * x ^ k) (by rw [hxk]; exact hlt)
        rw [this, hxk]
      have hw1 : ‖w‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) he).1 (by rw [← norm_pow, hwe])
      obtain ⟨A, B, hAK, hBK, hB0, hwz⟩ := exists_norm_sub_eval_div_lt_one hG hD hT0 hπ hπn w hw1
      have eB : ‖Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B‖ = 1 := norm_eval_div_eq_one hG hπ hπn hT0 B hBK hB0
      have hz1 : ‖Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B‖ = 1 := by
        rw [← hw1]; apply Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.norm_eq_of_norm_sub_lt; rw [norm_sub_rev, hw1]; exact hwz
      refine ⟨A, B, hAK, hBK, hB0, fun h0 => ?_, ?_⟩
      · have := (norm_eval_div_lt_one_iff hG hπ hπn hT0 A hAK).2 h0
        rw [norm_div, eB, div_one] at hz1
        rw [hz1] at this; exact lt_irrefl _ this
      · rw [← geom_sum₂_mul, norm_mul]
        have hs : ‖∑ i ∈ Finset.range e, w ^ i * (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B) ^ (e - 1 - i)‖ ≤ 1 := by
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
          rw [norm_mul, norm_pow, norm_pow, hw1, hz1, one_pow, one_pow, one_mul]
        calc _ ≤ 1 * ‖w - Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B‖ := by gcongr
          _ < 1 := by rw [one_mul]; exact hwz
  have eB : ‖Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B‖ = 1 := norm_eval_div_eq_one hG hπ hπn hT0 B hBK hB0
  have hBe0 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ≠ 0 := by intro h; rw [h, norm_zero] at eB; exact zero_ne_one eB
  have hzk : ‖(Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B) ^ e - a * x ^ k‖ < 1 := by
    have e1 : (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B) ^ e - a * x ^ k = -(w ^ e - (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B) ^ e) + (w ^ e - a * x ^ k) := by ring
    rw [e1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rw [norm_neg]; exact hclose) hlt)
  set a' : valuationSubring N := ⟨a, mem_valuationSubring_iff.2 ha1.le⟩ with ha'
  have ha0 : res a' ≠ 0 := by
    rw [hres, Ne, residue_eq_zero_iff]; change ¬ ‖a‖ < 1; rw [ha1]; exact lt_irrefl _
  have hAe : (A.map res) ^ e ≠ 0 := pow_ne_zero _ hA0
  have hBe : (B.map res) ^ e ≠ 0 := pow_ne_zero _ hB0
  have hCa : C (res a') ≠ 0 := by rw [Ne, C_eq_zero]; exact ha0
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · set H : (valuationSubring N)[X] := A ^ e - C a' * X ^ m * B ^ e with hH
    have hHK : CoeffsMem K' H := coeffsMem_sub (coeffsMem_pow hAK e) (coeffsMem_mul (coeffsMem_mul (coeffsMem_C ha) (coeffsMem_pow coeffsMem_X m)) (coeffsMem_pow hBK e))
    have hevH : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x H = Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ e * ((Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B) ^ e - a * x ^ (m : ℤ)) := by
      have hb : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ e * (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A ^ e / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ e) = Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A ^ e := mul_div_cancel₀ _ (pow_ne_zero _ hBe0)
      rw [hH, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_sub, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_mul, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_mul, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_pow, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_pow, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_pow, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_C, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_X, zpow_natCast, div_pow (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A) (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B) e,
        show ((a' : valuationSubring N) : N) = a from rfl, mul_sub, hb]
      ring
    have hlt1 : ‖Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x H‖ < 1 := by rw [hevH, norm_mul, norm_pow, eB, one_pow, one_mul]; exact hzk
    have h0 := (norm_eval_div_lt_one_iff hG hπ hπn hT0 H hHK).1 hlt1
    rw [hH, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
      Polynomial.map_pow, map_C, Polynomial.map_X, sub_eq_zero] at h0
    have ht := congrArg natTrailingDegree h0
    rw [natTrailingDegree_pow hA0, natTrailingDegree_mul (mul_ne_zero hCa (pow_ne_zero _ X_ne_zero)) hBe,
      natTrailingDegree_mul hCa (pow_ne_zero _ X_ne_zero), natTrailingDegree_C, natTrailingDegree_X_pow,
      natTrailingDegree_pow hB0] at ht
    refine hek ⟨((A.map res).natTrailingDegree : ℤ) - (B.map res).natTrailingDegree, ?_⟩
    have h' := congrArg (Nat.cast : ℕ → ℤ) ht
    push_cast at h'
    linear_combination -h'
  · set H : (valuationSubring N)[X] := X ^ m * A ^ e - C a' * B ^ e with hH
    have hHK : CoeffsMem K' H := coeffsMem_sub (coeffsMem_mul (coeffsMem_pow coeffsMem_X m) (coeffsMem_pow hAK e)) (coeffsMem_mul (coeffsMem_C ha) (coeffsMem_pow hBK e))
    have hxm : x ^ m ≠ 0 := pow_ne_zero _ (by intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1)
    have hevH : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x H = x ^ m * Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ e * ((Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B) ^ e - a * x ^ (-(m : ℤ))) := by
      have hb : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ e * (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A ^ e / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ e) = Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A ^ e := mul_div_cancel₀ _ (pow_ne_zero _ hBe0)
      have hc : x ^ m * (x ^ m)⁻¹ = 1 := mul_inv_cancel₀ hxm
      rw [hH, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_sub, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_mul, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_mul, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_pow, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_pow, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_pow, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_C, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval_X, zpow_neg, zpow_natCast, div_pow (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A) (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B) e,
        show ((a' : valuationSubring N) : N) = a from rfl, mul_sub]
      calc x ^ m * Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A ^ e - a * Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ e
          = x ^ m * (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ e * (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x A ^ e / Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ e)) - (x ^ m * (x ^ m)⁻¹) * a * Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x B ^ e := by
            rw [hb, hc]; ring
        _ = _ := by ring
    have hlt1 : ‖Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm.GaussValuationSubring.eval x H‖ < 1 := by
      rw [hevH, norm_mul, norm_mul, norm_pow, norm_pow, eB, hx1, one_pow, one_pow, one_mul, one_mul]; exact hzk
    have h0 := (norm_eval_div_lt_one_iff hG hπ hπn hT0 H hHK).1 hlt1
    rw [hH, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
      Polynomial.map_pow, map_C, Polynomial.map_X, sub_eq_zero] at h0
    have ht := congrArg natTrailingDegree h0
    rw [natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) hAe, natTrailingDegree_X_pow, natTrailingDegree_pow hA0,
      natTrailingDegree_mul hCa hBe, natTrailingDegree_C, natTrailingDegree_pow hB0] at ht
    refine hek ⟨((A.map res).natTrailingDegree : ℤ) - (B.map res).natTrailingDegree, ?_⟩
    have h' := congrArg (Nat.cast : ℕ → ℤ) ht
    push_cast at h'
    linear_combination -h'

structure DenseGaussHypotheses (p : ℕ) (K' C : Subfield N) (T : N) {es : ℕ} (tC : Fin es → C) (tK : Fin es → K')
    (E : Subfield N) (K1 : IntermediateField E N) : Prop where
  K'c : IsClosed (K' : Set N)
  val : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r
  CK : (C : Set N) ⊆ K'
  triv : IsTriviallyNormed C
  pb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tC
  htK : ∀ i, (tK i : N) = tC i
  opb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p tK
  T0 : 0 < ‖T‖
  T1 : ‖T‖ < 1
  gauss : HasGaussNorm K' T
  dense : IsDenseAdjoin K' T
  hE : (E : Set N) = closure (Subfield.closure ((C : Set N) ∪ {T}) : Set N)
  K1c : IsClosed (K1 : Set N)

section
variable {p : ℕ} {K' C : Subfield N} {T : N} {es : ℕ} {tC : Fin es → C} {tK : Fin es → K'}
  {E : Subfield N} {K1 : IntermediateField E N}

theorem DenseGaussHypotheses.mem_completedAdjoin_of_mem_constants (H : DenseGaussHypotheses p K' C T tC tK E K1) {x : N} (hx : x ∈ C) : x ∈ E := by
  have : x ∈ (E : Set N) := by
    rw [H.hE]; exact subset_closure (Subfield.subset_closure (Or.inl hx))
  exact this

theorem DenseGaussHypotheses.generator_mem_completedAdjoin (H : DenseGaussHypotheses p K' C T tC tK E K1) : T ∈ E := by
  have : T ∈ (E : Set N) := by
    rw [H.hE]; exact subset_closure (Subfield.subset_closure (Or.inr rfl))
  exact this

theorem mem_extension_of_mem_completedAdjoin {x : N} (hx : x ∈ E) : x ∈ K1 := K1.algebraMap_mem ⟨x, hx⟩

theorem DenseGaussHypotheses.mem_extension_of_mem_constants (H : DenseGaussHypotheses p K' C T tC tK E K1) {x : N} (hx : x ∈ C) : x ∈ K1 := mem_extension_of_mem_completedAdjoin (H.mem_completedAdjoin_of_mem_constants hx)
theorem DenseGaussHypotheses.generator_mem_extension (H : DenseGaussHypotheses p K' C T tC tK E K1) : T ∈ K1 := mem_extension_of_mem_completedAdjoin H.generator_mem_completedAdjoin

theorem DenseGaussHypotheses.norm_le_one_of_mem (H : DenseGaussHypotheses p K' C T tC tK E K1) {x : N} (hx : x ∈ C) : ‖x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  · exact (H.triv x hx h).le

theorem DenseGaussHypotheses.exists_constants_norm_sum_lt_one_of_sum_eq_zero (H : DenseGaussHypotheses p K' C T tC tK E K1) {m : ℕ} (v : Fin m → N) (hv : ∀ i, ‖v i‖ ≤ 1)
    (e : Fin m → N) (heE : ∀ i, e i ∈ E) (he0 : ∃ i, e i ≠ 0) (hs : ∑ i, e i * v i = 0) :
    ∃ c : Fin m → N, (∀ i, c i ∈ C) ∧ (∃ i, c i ≠ 0) ∧ ‖∑ i, c i * v i‖ < 1 := by
  obtain ⟨i0, hi0⟩ := he0
  have : Nonempty (Fin m) := ⟨i0⟩
  obtain ⟨im, him⟩ := Finite.exists_max (fun i => ‖e i‖)
  have hem : e im ≠ 0 := by
    intro h; have := him i0; rw [h, norm_zero] at this; exact hi0 (norm_le_zero_iff.1 this)
  obtain ⟨k, hk⟩ := exists_norm_eq_zpow H.triv H.T0 H.T1 H.hE (heE im) hem
  have hle : ∀ i, ‖e i‖ ≤ ‖T‖ ^ k := fun i => hk ▸ him i
  choose c hcC hc using fun i => exists_norm_sub_mul_zpow_lt_of_norm_le_zpow H.triv H.T0 H.T1 H.hE (heE i) k (hle i)
  refine ⟨c, hcC, ⟨im, fun h => ?_⟩, ?_⟩
  · have := hc im; rw [h, zero_mul, sub_zero, ← hk] at this; exact lt_irrefl _ this
  · have hTk : 0 < ‖T‖ ^ k := zpow_pos H.T0 k
    have hT : T ^ k * ∑ i, c i * v i = -∑ i, (e i - c i * T ^ k) * v i := by
      have : ∑ i, (e i - c i * T ^ k) * v i = ∑ i, e i * v i - T ^ k * ∑ i, c i * v i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
      rw [this, hs]; ring
    have hlt : ‖∑ i, (e i - c i * T ^ k) * v i‖ < ‖T‖ ^ k := by
      obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
        (Finset.univ_nonempty (α := Fin m)) (fun i => (e i - c i * T ^ k) * v i)
      refine lt_of_le_of_lt hi ?_
      rw [norm_mul]
      calc ‖e i - c i * T ^ k‖ * ‖v i‖ ≤ ‖e i - c i * T ^ k‖ * 1 := by
            gcongr; exact hv i
        _ < ‖T‖ ^ k := by rw [mul_one]; exact hc i
    have h2 : ‖T ^ k * ∑ i, c i * v i‖ < ‖T‖ ^ k := by rw [hT, norm_neg]; exact hlt
    rw [norm_mul, norm_zpow] at h2
    exact (mul_lt_iff_lt_one_right hTk).1 h2

noncomputable def polyOfCoeffs (C : Subfield N) {m : ℕ} (c : Fin m → N) (hc : ∀ i, c i ∈ C) : C[X] :=
  ∑ i : Fin m, Polynomial.monomial (i : ℕ) (⟨c i, hc i⟩ : C)

theorem polyOfCoeffs_coeff (C : Subfield N) {m : ℕ} (c : Fin m → N) (hc : ∀ i, c i ∈ C) (i : Fin m) :
    ((polyOfCoeffs C c hc).coeff i : N) = c i := by
  simp only [polyOfCoeffs, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [if_neg (fun h => hj (Fin.ext h))]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem polyOfCoeffs_eval (C : Subfield N) {m : ℕ} (c : Fin m → N) (hc : ∀ i, c i ∈ C) (y : N) :
    ((polyOfCoeffs C c hc).map C.subtype).eval y = ∑ i, c i * y ^ (i : ℕ) := by
  simp [polyOfCoeffs, Polynomial.eval_finsetSum, Polynomial.map_sum]

theorem polyOfCoeffs_ne_zero (C : Subfield N) {m : ℕ} (c : Fin m → N) (hc : ∀ i, c i ∈ C) (h : ∃ i, c i ≠ 0) :
    polyOfCoeffs C c hc ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  intro h0
  have := polyOfCoeffs_coeff C c hc i
  rw [h0, Polynomial.coeff_zero] at this
  exact hi (by rw [← this]; rfl)

theorem isSeparable_of_eval_eq_zero_of_derivative_ne_zero (C : Subfield N) {c : N} (h : C[X]) (h0 : (h.map C.subtype).eval c = 0)
    (h1 : (h.map C.subtype).derivative.eval c ≠ 0) : IsSeparable C c := by
  have ev : ∀ q : C[X], aeval c q = (q.map C.subtype).eval c := fun q => by
    rw [aeval_def, eval_map]; rfl
  have hne : h ≠ 0 := by rintro rfl; simp at h1
  have hint : IsIntegral C c := IsAlgebraic.isIntegral ⟨h, hne, by rw [ev]; exact h0⟩
  obtain ⟨H, hH⟩ := minpoly.dvd C c (p := h) (by rw [ev]; exact h0)
  rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro hd
  apply h1
  rw [derivative_map, ← ev, hH, derivative_mul, hd, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

end

section
variable {p : ℕ} [Fact p.Prime] [CompleteSpace N] [CharP N p] {K' C : Subfield N} {T : N} {es : ℕ}
  {tC : Fin es → C} {tK : Fin es → K'} {E : Subfield N} {K1 : IntermediateField E N}

theorem DenseGaussHypotheses.exists_mem_norm_eq_norm_generator (H : DenseGaussHypotheses p K' C T tC tK E K1) : ∃ π ∈ K', ‖π‖ = ‖T‖ := H.val _ (norm_nonneg _)

theorem DenseGaussHypotheses.exists_isSeparable_mem_norm_sub_lt_one (H : DenseGaussHypotheses p K' C T tC tK E K1) [FiniteDimensional E K1] {y : N} (hy : y ∈ K1)
    (hy1 : ‖y‖ = 1) : ∃ c ∈ K1, c ∈ K' ∧ ‖y - c‖ < 1 ∧ IsSeparable C c := by
  obtain ⟨e, heE, he0, hs⟩ := exists_nontrivial_relation_of_finrank_lt K1 (Module.finrank E K1 + 1) (Nat.lt_succ_self _) (fun i => y ^ (i : ℕ))
    (fun i => pow_mem hy _)
  obtain ⟨c, hcC, hc0, hcs⟩ := H.exists_constants_norm_sum_lt_one_of_sum_eq_zero (fun i => y ^ (i : ℕ)) (fun i => by rw [norm_pow, hy1, one_pow]) e heE he0 hs
  set g := polyOfCoeffs C c hcC with hg
  have hgev : (g.map C.subtype).eval y = ∑ i, c i * y ^ (i : ℕ) := polyOfCoeffs_eval C c hcC y
  have hg0 : g ≠ 0 := polyOfCoeffs_ne_zero C c hcC hc0
  have hgc : ∀ i, (g.map C.subtype).coeff i ∈ K' ∧ ‖(g.map C.subtype).coeff i‖ ≤ 1 := fun i => by
    rw [coeff_map]; exact ⟨H.CK (g.coeff i).2, H.norm_le_one_of_mem (g.coeff i).2⟩
  have hg1 : ∃ i, ‖(g.map C.subtype).coeff i‖ = 1 := by
    obtain ⟨i, hi⟩ := hc0
    refine ⟨i, ?_⟩
    rw [coeff_map]
    have := polyOfCoeffs_coeff C c hcC i
    rw [← hg] at this
    show ‖((g.coeff i : C) : N)‖ = 1
    rw [this]; exact H.triv _ (hcC i) hi
  obtain ⟨π, hπ, hπn⟩ := H.exists_mem_norm_eq_norm_generator
  obtain ⟨a, haK, hya⟩ := exists_mem_norm_sub_lt_one_of_norm_eval_lt_one H.gauss H.dense H.T0 H.T1 hπ hπn hy1.le (g.map C.subtype) hgc hg1
    (by rw [hgev]; exact hcs)
  have ha1 : ‖a‖ ≤ 1 := by
    have e4 : a = y + -(y - a) := by ring
    rw [e4]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1.le (by rw [norm_neg]; exact hya.le))
  have hga : ‖(g.map C.subtype).eval a‖ < 1 := by
    have h1 := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.norm_eval_sub_eval_le (g.map C.subtype) (fun i => (hgc i).2) ha1 hy1.le
    have e4 : (g.map C.subtype).eval a = ((g.map C.subtype).eval a - (g.map C.subtype).eval y) +
      (g.map C.subtype).eval y := by ring
    rw [e4]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (by rw [hgev]; exact hcs))
    rw [norm_sub_rev] at hya
    exact h1.trans_lt hya
  obtain ⟨c', hc'S, hc'K, hyc', h, hh0, hh1⟩ := exists_simpleRoot_mem_norm_sub_lt_one p (S := K1.toSubfield) H.K'c H.K1c H.CK
    (fun x hx => H.mem_extension_of_mem_constants hx) H.triv H.pb H.htK H.opb hy hy1.le haK hya g hg0 hga
  exact ⟨c', hc'S, hc'K, hyc', isSeparable_of_eval_eq_zero_of_derivative_ne_zero C h hh0 hh1⟩

end

section
variable {p : ℕ} [Fact p.Prime] [CompleteSpace N] [CharP N p] {K' C : Subfield N} {T : N} {es : ℕ}
  {tC : Fin es → C} {tK : Fin es → K'} {E : Subfield N} {K1 : IntermediateField E N}

theorem DenseGaussHypotheses.finrank_le_of_forall_mem_extension (H : DenseGaussHypotheses p K' C T tC tK E K1) [FiniteDimensional E K1] (F : IntermediateField C N)
    [FiniteDimensional C F] (hF : ∀ x ∈ F, x ∈ K1) : Module.finrank C F ≤ Module.finrank E K1 := by
  by_contra hlt
  push_neg at hlt
  letI : Module.Free C F := Module.Free.of_divisionRing C F
  let b := Module.finBasis C F
  obtain ⟨e, heE, he0, hs⟩ := exists_nontrivial_relation_of_finrank_lt K1 (Module.finrank C F) hlt (fun i => ((b i : F) : N)) (fun i => hF _ (b i).2)
  have hb1 : ∀ i, ‖((b i : F) : N)‖ ≤ 1 := fun i => by
    by_cases h0 : ((b i : F) : N) = 0
    · rw [h0, norm_zero]; exact zero_le_one
    · exact (norm_eq_one_of_mem_finiteDimensional H.triv F (b i).2 h0).le
  obtain ⟨c, hcC, ⟨i0, hi0⟩, hcs⟩ := H.exists_constants_norm_sum_lt_one_of_sum_eq_zero (fun i => ((b i : F) : N)) hb1 e heE ⟨_, he0.choose_spec⟩ hs
  set u : F := ∑ i, (⟨c i, hcC i⟩ : C) • b i with hu
  have huN : (u : N) = ∑ i, c i * ((b i : F) : N) := by
    rw [hu]; simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, Algebra.smul_def]
    exact Finset.sum_congr rfl fun i _ => rfl
  have hu0 : u ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => (⟨c i, hcC i⟩ : C)) h0 i0
    exact hi0 (congrArg Subtype.val this)
  have hu0' : (u : N) ≠ 0 := fun h => hu0 (Subtype.ext h)
  have := norm_eq_one_of_mem_finiteDimensional H.triv F u.2 hu0'
  rw [huN] at this
  rw [this] at hcs
  exact lt_irrefl _ hcs

theorem DenseGaussHypotheses.exists_norm_eq_norm_zpow_of_mem (H : DenseGaussHypotheses p K' C T tC tK E K1) [FiniteDimensional E K1] {x : N} (hx : x ∈ K1) (hx0 : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ = ‖T‖ ^ k := by
  set n := Module.finrank E K1
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hex : ∃ j, 1 ≤ j ∧ ∃ k : ℤ, ‖x‖ ^ j = ‖T‖ ^ k := by
    by_contra hne
    push_neg at hne
    obtain ⟨e, heE, he0, hs⟩ := exists_nontrivial_relation_of_finrank_lt K1 (n + 1) (Nat.lt_succ_self _) (fun i => x ^ (i : ℕ)) (fun i => pow_mem hx _)
    refine sum_ne_zero_of_norm_ne (fun i => e i * x ^ (i : ℕ)) ?_ ?_ hs
    · obtain ⟨i, hi⟩ := he0; exact ⟨i, mul_ne_zero hi (pow_ne_zero _ hx0)⟩
    · intro i j hij hi hj heq
      have hei : e i ≠ 0 := left_ne_zero_of_mul hi
      have hej : e j ≠ 0 := left_ne_zero_of_mul hj
      obtain ⟨ki, hki⟩ := exists_norm_eq_zpow H.triv H.T0 H.T1 H.hE (heE i) hei
      obtain ⟨kj, hkj⟩ := exists_norm_eq_zpow H.triv H.T0 H.T1 H.hE (heE j) hej
      simp only [norm_mul, norm_pow, hki, hkj] at heq
      have hT : 0 < ‖T‖ := H.T0
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hl | hl
      · apply hne ((j : ℕ) - i) (by omega) (ki - kj)
        have hsplit : ‖x‖ ^ (j : ℕ) = ‖x‖ ^ (i : ℕ) * ‖x‖ ^ ((j : ℕ) - i) := by rw [← pow_add]; congr 1; omega
        rw [hsplit] at heq
        have hA : ‖x‖ ^ (i : ℕ) ≠ 0 := by positivity
        have hB : ‖T‖ ^ kj ≠ 0 := by positivity
        rw [zpow_sub₀ hT.ne', eq_div_iff hB]
        apply mul_left_cancel₀ hA
        linear_combination heq.symm
      · apply hne ((i : ℕ) - j) (by omega) (kj - ki)
        have hsplit : ‖x‖ ^ (i : ℕ) = ‖x‖ ^ (j : ℕ) * ‖x‖ ^ ((i : ℕ) - j) := by rw [← pow_add]; congr 1; omega
        rw [hsplit] at heq
        have hA : ‖x‖ ^ (j : ℕ) ≠ 0 := by positivity
        have hB : ‖T‖ ^ ki ≠ 0 := by positivity
        rw [zpow_sub₀ hT.ne', eq_div_iff hB]
        apply mul_left_cancel₀ hA
        linear_combination heq
  classical
  let j0 := Nat.find hex
  have hj0 : 1 ≤ j0 ∧ ∃ k : ℤ, ‖x‖ ^ j0 = ‖T‖ ^ k := Nat.find_spec hex
  obtain ⟨k0, hk0⟩ := hj0.2
  by_cases h1 : j0 = 1
  · exact ⟨k0, by rw [h1, pow_one] at hk0; exact hk0⟩
  exfalso
  have hj2 : 2 ≤ j0 := by omega
  have hndvd : ¬ (j0 : ℤ) ∣ k0 := by
    rintro ⟨q, hq⟩
    have h2 : ‖x‖ ^ j0 = (‖T‖ ^ q) ^ j0 := by rw [hk0, hq, mul_comm, zpow_mul, zpow_natCast]
    have h3 : ‖x‖ = ‖T‖ ^ q := (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _) (by omega)).1 h2
    have hmin : Nat.find hex ≤ 1 := Nat.find_min' hex ⟨le_rfl, q, by rw [pow_one]; exact h3⟩
    have : j0 ≤ 1 := hmin
    omega
  set z := x ^ j0 * (T ^ k0)⁻¹ with hz
  have hT0' : T ≠ 0 := norm_pos_iff.1 H.T0
  have hzK : z ∈ K1 := mul_mem (pow_mem hx _) (inv_mem (zpow_mem H.generator_mem_extension _))
  have hz1 : ‖z‖ = 1 := by
    rw [hz, norm_mul, norm_inv, norm_pow, norm_zpow, hk0]; exact mul_inv_cancel₀ (by positivity)
  obtain ⟨c, -, hcK, hzc, -⟩ := H.exists_isSeparable_mem_norm_sub_lt_one hzK hz1
  have hc1 : ‖c‖ = 1 := by
    have e4 : c = z + -(z - c) := by ring
    rw [e4, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, hz1]; exact hzc.ne'),
      hz1, norm_neg]
    exact max_eq_left hzc.le
  obtain ⟨β, hβ, hβn⟩ := H.val ‖x‖ (norm_nonneg _)
  have hβ0 : β ≠ 0 := by rintro rfl; rw [norm_zero] at hβn; exact hxpos.ne hβn
  obtain ⟨π, hπ, hπn⟩ := H.exists_mem_norm_eq_norm_generator
  have hπ0 : π ≠ 0 := by rintro rfl; rw [norm_zero] at hπn; exact H.T0.ne hπn
  set w := x / β
  have hw : ‖w‖ ≤ 1 := by simp [w, norm_div, hβn, hxpos.ne']
  set a' := c * π ^ k0 / β ^ j0
  have ha'K : a' ∈ K' := div_mem (mul_mem hcK (zpow_mem hπ _)) (pow_mem hβ _)
  have ha'1 : ‖a'‖ = 1 := by
    simp only [a', norm_div, norm_mul, norm_zpow, norm_pow, hc1, hπn, hβn, one_mul, ← hk0]
    exact div_self (by positivity)
  have hL2 := one_le_norm_pow_sub_mul_zpow_of_not_dvd H.gauss H.dense H.T0 H.T1 hπ hπn hw j0 k0 ha'K ha'1 hndvd
  have heq : w ^ j0 - a' * (T / π) ^ k0 = (z - c) * (T ^ k0 / β ^ j0) := by
    simp only [w, a', hz, div_zpow, div_pow]
    field_simp
  rw [heq, norm_mul, norm_div, norm_zpow, norm_pow, hβn, ← hk0, div_self (by positivity), mul_one] at hL2
  exact absurd hzc (not_lt.2 hL2)

end

section
open scoped IntermediateField
variable {p : ℕ} [Fact p.Prime] [CompleteSpace N] [CharP N p] {K' C : Subfield N} {T : N} {es : ℕ}
  {tC : Fin es → C} {tK : Fin es → K'} {E : Subfield N} {K1 : IntermediateField E N}

def IsFiniteSeparableInBoth (K' C : Subfield N) (K1 : IntermediateField E N) (F : IntermediateField C N) : Prop :=
  (∀ x ∈ F, x ∈ K1 ∧ x ∈ K') ∧ FiniteDimensional C F ∧ Algebra.IsSeparable C F

theorem DenseGaussHypotheses.exists_isFiniteSeparableInBoth_forall_separable_mem (H : DenseGaussHypotheses p K' C T tC tK E K1) [FiniteDimensional E K1] :
    ∃ F : IntermediateField C N, IsFiniteSeparableInBoth K' C K1 F ∧ ∀ c ∈ K1, c ∈ K' → IsSeparable C c → c ∈ F := by
  classical
  set D : Set ℕ := {d | ∃ F : IntermediateField C N, IsFiniteSeparableInBoth K' C K1 F ∧ Module.finrank C F = d} with hD
  have hne : D.Nonempty := by
    refine ⟨_, ⊥, ⟨fun x hx => ?_, inferInstance, inferInstance⟩, rfl⟩
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact ⟨H.mem_extension_of_mem_constants c.2, H.CK c.2⟩
  have hbdd : BddAbove D := by
    refine ⟨Module.finrank E K1, fun d hd => ?_⟩
    obtain ⟨F, hF, rfl⟩ := hd
    haveI := hF.2.1
    exact H.finrank_le_of_forall_mem_extension F (fun x hx => (hF.1 x hx).1)
  obtain ⟨F, hF, hd⟩ := Nat.sSup_mem hne hbdd
  refine ⟨F, hF, fun c hcK1 hcK' hsep => ?_⟩
  haveI := hF.2.1
  haveI := hF.2.2
  haveI : FiniteDimensional C C⟮c⟯ := IntermediateField.adjoin.finiteDimensional hsep.isIntegral
  haveI : Algebra.IsSeparable C C⟮c⟯ := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable C N).2 hsep
  haveI : FiniteDimensional C ↥(F ⊔ C⟮c⟯) := IntermediateField.finiteDimensional_sup _ _
  haveI : Algebra.IsSeparable C ↥(F ⊔ C⟮c⟯) := IntermediateField.isSeparable_sup _ _ _ _
  have hgood : IsFiniteSeparableInBoth K' C K1 (F ⊔ C⟮c⟯) := by
    refine ⟨?_, inferInstance, inferInstance⟩
    let I0 : IntermediateField C N :=
      (K1.toSubfield ⊓ K').toIntermediateField (fun x => ⟨H.mem_extension_of_mem_constants x.2, H.CK x.2⟩)
    have hle : F ⊔ C⟮c⟯ ≤ I0 :=
      sup_le (fun x hx => hF.1 x hx) (IntermediateField.adjoin_simple_le_iff.2 ⟨hcK1, hcK'⟩)
    intro x hx
    exact hle hx
  have h1 : Module.finrank C ↥(F ⊔ C⟮c⟯) ≤ Module.finrank C F := hd ▸ le_csSup hbdd ⟨_, hgood, rfl⟩
  have h2 : F ≤ F ⊔ C⟮c⟯ := le_sup_left
  have h3 := IntermediateField.eq_of_le_of_finrank_eq h2
    (le_antisymm (IntermediateField.finrank_le_of_le_right h2) h1)
  have : c ∈ F ⊔ C⟮c⟯ := (le_sup_right : C⟮c⟯ ≤ F ⊔ C⟮c⟯) (IntermediateField.mem_adjoin_simple_self C c)
  rw [← h3] at this
  exact this

end

theorem separableExtOfLaurentClosureIsLaurentOfNormSurjective (p : ℕ) [Fact p.Prime] : SeparableExtOfLaurentClosureIsLaurentOfNormSurjective p := by
  intro N _ _ _ _ K' C T es tC tK hK'c hval hCK hC hpb htK hopb hT0 hT1 hG hD E hE K1 hK1c hfd hsep
  have H : DenseGaussHypotheses p K' C T tC tK E K1 := ⟨hK'c, hval, hCK, hC, hpb, htK, hopb, hT0, hT1, hG, hD, hE, hK1c⟩
  obtain ⟨F, hF, hmax⟩ := H.exists_isFiniteSeparableInBoth_forall_separable_mem
  haveI := hF.2.1
  haveI := hF.2.2
  refine ⟨F, fun x hx => (hF.1 x hx).2, inferInstance, inferInstance, ?_⟩
  set S := Subfield.closure ((F : Set N) ∪ {T}) with hS
  have hSle : S ≤ K1.toSubfield :=
    Subfield.closure_le.2 (Set.union_subset (fun x hx => (hF.1 x hx).1) (Set.singleton_subset_iff.2 H.generator_mem_extension))
  have hSK : ∀ z ∈ S, z ∈ K1 := fun z hz => hSle hz
  have hT0' : T ≠ 0 := norm_pos_iff.1 hT0
  have hTS : T ∈ S := Subfield.subset_closure (Or.inr rfl)
  apply Set.Subset.antisymm
  · intro x hx
    have step : ∀ u ∈ K1, ∃ z ∈ S, ‖u - z‖ ≤ ‖T‖ * ‖u‖ := by
      intro u hu
      by_cases hu0 : u = 0
      · exact ⟨0, S.zero_mem, by simp [hu0]⟩
      obtain ⟨k, hk⟩ := H.exists_norm_eq_norm_zpow_of_mem hu hu0
      have hTk : 0 < ‖T‖ ^ k := zpow_pos hT0 k
      set v := u * (T ^ k)⁻¹ with hv
      have hvK : v ∈ K1 := mul_mem hu (inv_mem (zpow_mem H.generator_mem_extension k))
      have hv1 : ‖v‖ = 1 := by
        rw [hv, norm_mul, norm_inv, norm_zpow, hk]; exact mul_inv_cancel₀ hTk.ne'
      obtain ⟨c, hcK1, hcK', hvc, hcs⟩ := H.exists_isSeparable_mem_norm_sub_lt_one hvK hv1
      have hcF := hmax c hcK1 hcK' hcs
      have hzS : c * T ^ k ∈ S := mul_mem (Subfield.subset_closure (Or.inl hcF)) (zpow_mem hTS k)
      refine ⟨c * T ^ k, hzS, ?_⟩
      have hd : u - c * T ^ k = (v - c) * T ^ k := by
        rw [hv, sub_mul, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero k hT0'), mul_one]
      have hlt : ‖u - c * T ^ k‖ < ‖T‖ ^ k := by
        rw [hd, norm_mul, norm_zpow]
        calc ‖v - c‖ * ‖T‖ ^ k < 1 * ‖T‖ ^ k := by gcongr
          _ = ‖T‖ ^ k := one_mul _
      have hmem : u - c * T ^ k ∈ K1 := sub_mem hu (hSK _ hzS)
      by_cases h0 : u - c * T ^ k = 0
      · rw [h0, norm_zero]; positivity
      obtain ⟨k', hk'⟩ := H.exists_norm_eq_norm_zpow_of_mem hmem h0
      rw [hk'] at hlt ⊢
      rw [hk]
      have hkk : k < k' := (zpow_lt_zpow_iff_right_of_lt_one₀ hT0 hT1).1 hlt
      calc ‖T‖ ^ k' ≤ ‖T‖ ^ (k + 1) := zpow_le_zpow_right_of_le_one₀ hT0 hT1.le (by omega)
        _ = ‖T‖ * ‖T‖ ^ k := by rw [zpow_add_one₀ hT0.ne', mul_comm]
    have hxK : x ∈ K1 := hx
    have iter : ∀ m : ℕ, ∃ z ∈ S, ‖x - z‖ ≤ ‖T‖ ^ m * ‖x‖ := by
      intro m
      induction m with
      | zero => exact ⟨0, S.zero_mem, by simp⟩
      | succ m ih =>
        obtain ⟨z, hzS, hz⟩ := ih
        obtain ⟨z', hz'S, hz'⟩ := step (x - z) (sub_mem hxK (hSK z hzS))
        refine ⟨z + z', S.add_mem hzS hz'S, ?_⟩
        rw [show x - (z + z') = (x - z) - z' by ring, pow_succ]
        calc _ ≤ ‖T‖ * ‖x - z‖ := hz'
          _ ≤ ‖T‖ * (‖T‖ ^ m * ‖x‖) := by gcongr
          _ = _ := by ring
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx1 : 0 < ‖x‖ + 1 := by positivity
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hx1) hT1
    obtain ⟨z, hzS, hz⟩ := iter m
    refine ⟨z, hzS, ?_⟩
    rw [dist_eq_norm]
    calc ‖x - z‖ ≤ ‖T‖ ^ m * ‖x‖ := hz
      _ ≤ ‖T‖ ^ m * (‖x‖ + 1) := by gcongr; linarith
      _ < ε / (‖x‖ + 1) * (‖x‖ + 1) := by gcongr
      _ = ε := div_mul_cancel₀ _ hx1.ne'
  · exact closure_minimal (fun z hz => hSK z hz) hK1c

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.LaurentLeadingTerm
