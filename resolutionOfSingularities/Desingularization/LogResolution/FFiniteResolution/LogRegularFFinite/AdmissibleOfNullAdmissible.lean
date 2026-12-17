import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.WallRelativeEquivalence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.FlattenPowerSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogSubmersiveExpansions
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LinearPartExpansion
open MvPowerSeries

section
variable {σ : Type*} {R : Type*} [CommRing R]

def AgreeBeyondOrder (F G : MvPowerSeries σ R) (n : ℕ) : Prop :=
  (n : ℕ∞) ≤ F.order ∧ (n : ℕ∞) ≤ G.order ∧ ((n + 1 : ℕ) : ℕ∞) ≤ (F - G).order

theorem agreeBeyondOrder_mul {F G F' G' : MvPowerSeries σ R} {a b : ℕ} (h : AgreeBeyondOrder F G a) (h' : AgreeBeyondOrder F' G' b) :
    AgreeBeyondOrder (F * F') (G * G') (a + b) := by
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (by push_cast; exact add_le_add h.1 h'.1) le_order_mul
  · exact le_trans (by push_cast; exact add_le_add h.2.1 h'.2.1) le_order_mul
  · have e : F * F' - G * G' = (F - G) * F' + G * (F' - G') := by ring
    rw [e]
    refine le_trans (le_min ?_ ?_) min_order_le_add
    · refine le_trans ?_ le_order_mul
      refine le_trans (le_of_eq ?_) (add_le_add h.2.2 h'.1)
      push_cast; ring
    · refine le_trans ?_ le_order_mul
      refine le_trans (le_of_eq ?_) (add_le_add h.2.1 h'.2.2)
      push_cast; ring

theorem agreeBeyondOrder_one : AgreeBeyondOrder (1 : MvPowerSeries σ R) 1 0 := by
  refine ⟨by simp, by simp, ?_⟩
  rw [sub_self, order_zero]; exact le_top

theorem agreeBeyondOrder_pow {F G : MvPowerSeries σ R} (h : AgreeBeyondOrder F G 1) : ∀ n : ℕ, AgreeBeyondOrder (F ^ n) (G ^ n) n
  | 0 => by simpa using (agreeBeyondOrder_one (σ := σ) (R := R))
  | n + 1 => by rw [pow_succ, pow_succ]; exact agreeBeyondOrder_mul (agreeBeyondOrder_pow h n) h

theorem agreeBeyondOrder_prod {ι : Type*} (s : Finset ι) (F G : ι → MvPowerSeries σ R) (α : ι → ℕ)
    (h : ∀ i ∈ s, AgreeBeyondOrder (F i) (G i) 1) :
    AgreeBeyondOrder (∏ i ∈ s, F i ^ α i) (∏ i ∈ s, G i ^ α i) (∑ i ∈ s, α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (agreeBeyondOrder_one (σ := σ) (R := R))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact agreeBeyondOrder_mul (agreeBeyondOrder_pow (h a (Finset.mem_insert_self a s)) (α a))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem le_order_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ R) (n : ℕ∞)
    (h : ∀ i ∈ s, n ≤ (F i).order) : n ≤ (∑ i ∈ s, F i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
      min_order_le_add

theorem eq_zero_or_eq_single_of_degree_lt_two (d : σ →₀ ℕ) (hd : d.degree < 2) : d = 0 ∨ ∃ j, d = Finsupp.single j 1 := by
  classical
  by_cases h0 : d = 0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra hc; push_neg at hc; exact h0 (Finsupp.ext hc)
  have hle : Finsupp.single j 1 ≤ d := by
    intro i; by_cases hij : i = j
    · subst hij; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hij]
  have e : d = Finsupp.single j 1 + (d - Finsupp.single j 1) := (add_tsub_cancel_of_le hle).symm
  have hdeg : (d - Finsupp.single j 1).degree = 0 := by
    have := congrArg Finsupp.degree e
    rw [map_add, Finsupp.degree_single] at this
    omega
  rw [Finsupp.degree_eq_zero_iff] at hdeg
  exact ⟨j, by rw [e, hdeg, add_zero]⟩
end

section
variable {S : Type*} [CommRing S] [IsLocalRing S] {σ : Type*} [Fintype σ]

noncomputable def linearPart {κ : Type*} [CommRing κ] (P : MvPowerSeries σ κ) : MvPolynomial σ κ :=
  ∑ j : σ, MvPolynomial.monomial (Finsupp.single j 1) (coeff (Finsupp.single j 1) P)

theorem coeff_lin {κ : Type*} [CommRing κ] (P : MvPowerSeries σ κ) (d : σ →₀ ℕ) :
    MvPolynomial.coeff d (linearPart P) = if d.degree = 1 then coeff d P else 0 := by
  classical
  simp only [linearPart, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = 1
  · rw [if_pos hd]
    obtain ⟨j, rfl⟩ : ∃ j, d = Finsupp.single j 1 := by
      rcases eq_zero_or_eq_single_of_degree_lt_two d (by omega) with h | h
      · subst h; simp at hd
      · exact h
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (Finsupp.single_left_injective one_ne_zero h)
    · simp
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; rintro rfl; exact hd (Finsupp.degree_single _ _)

theorem isHomogeneous_linearPart {κ : Type*} [CommRing κ] (P : MvPowerSeries σ κ) : (linearPart P).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
    MvPolynomial.isHomogeneous_monomial _ (by simp [Finsupp.degree_single])

theorem agreeBeyondOrder_linearPart {κ : Type*} [CommRing κ] (P : MvPowerSeries σ κ) (h0 : constantCoeff P = 0) :
    AgreeBeyondOrder P (linearPart P : MvPowerSeries σ κ) 1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (one_le_order_iff_constCoeff_eq_zero).2 h0
  · have : constantCoeff (linearPart P : MvPowerSeries σ κ) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, coeff_lin]; simp
    exact_mod_cast (one_le_order_iff_constCoeff_eq_zero).2 this
  · refine nat_le_order fun d hd => ?_
    rw [map_sub, MvPolynomial.coeff_coe, coeff_lin]
    rcases eq_zero_or_eq_single_of_degree_lt_two d (by omega) with rfl | ⟨j, rfl⟩
    · simp [coeff_zero_eq_constantCoeff_apply, h0]
    · simp [Finsupp.degree_single]

theorem exists_isHomogeneous_aeval_eq_of_mem_maximalIdeal_pow {c : ℕ} (y : Fin c → S)
    (hm : IsLocalRing.maximalIdeal S = Ideal.span (Set.range y)) :
    ∀ n : ℕ, ∀ f ∈ (IsLocalRing.maximalIdeal S) ^ n,
      ∃ Q : MvPolynomial (Fin c) S, Q.IsHomogeneous n ∧ MvPolynomial.aeval y Q = f := by
  intro n
  induction n with
  | zero => intro f _; exact ⟨MvPolynomial.C f, MvPolynomial.isHomogeneous_C _ _, by simp⟩
  | succ n ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun x x' hx hx' => ?_)
    · obtain ⟨Qa, hQa, rfl⟩ := ih a ha
      rw [hm] at hb
      obtain ⟨t, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hb
      have h1 : (∑ i, MvPolynomial.C (t i) * MvPolynomial.X i : MvPolynomial (Fin c) S).IsHomogeneous 1 :=
        MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
          simpa using (MvPolynomial.isHomogeneous_C (Fin c) (t i)).mul (MvPolynomial.isHomogeneous_X S i)
      refine ⟨Qa * ∑ i, MvPolynomial.C (t i) * MvPolynomial.X i, hQa.mul h1, ?_⟩
      simp [map_sum]
    · obtain ⟨Q, hQ, rfl⟩ := hx
      obtain ⟨Q', hQ', rfl⟩ := hx'
      exact ⟨Q + Q', hQ.add hQ', by simp⟩

theorem eq_zero_of_map_eq_zero_of_aeval_lin_injective [IsNoetherianRing S] (ψ : S →+* MvPowerSeries σ (IsLocalRing.ResidueField S))
    (hψ : ∀ s, constantCoeff (ψ s) = IsLocalRing.residue S s) {c : ℕ} (y : Fin c → S)
    (hm : IsLocalRing.maximalIdeal S = Ideal.span (Set.range y))
    (hinj : Function.Injective (MvPolynomial.aeval (fun i => linearPart (ψ (y i))) :
      MvPolynomial (Fin c) (IsLocalRing.ResidueField S) →ₐ[IsLocalRing.ResidueField S]
        MvPolynomial σ (IsLocalRing.ResidueField S)))
    (f : S) (hf : ψ f = 0) : f = 0 := by
  classical
  set m := IsLocalRing.maximalIdeal S
  have ymem : ∀ i, y i ∈ m := fun i => hm ▸ Ideal.subset_span ⟨i, rfl⟩
  have step : ∀ n, f ∈ m ^ n → f ∈ m ^ (n + 1) := by
    intro n hn
    obtain ⟨Q, hQ, rfl⟩ := exists_isHomogeneous_aeval_eq_of_mem_maximalIdeal_pow y hm n f hn
    set L : Fin c → MvPolynomial σ (IsLocalRing.ResidueField S) := fun i => linearPart (ψ (y i))
    have hdeg : ∀ d ∈ Q.support, ∑ i, d i = n := by
      intro d hd
      have := hQ (MvPolynomial.mem_support_iff.mp hd)
      rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp
      · simp
    have key : ((n + 1 : ℕ) : ℕ∞) ≤ (ψ (MvPolynomial.aeval y Q) -
        ((MvPolynomial.aeval L (Q.map (IsLocalRing.residue S)) :
          MvPolynomial σ (IsLocalRing.ResidueField S)) :
            MvPowerSeries σ (IsLocalRing.ResidueField S))).order := by
      have e1 : ψ (MvPolynomial.aeval y Q) = ∑ d ∈ Q.support, ψ (Q.coeff d) * ∏ i, ψ (y i) ^ d i := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [map_mul, map_prod]; simp [map_pow]
      have e2 : ((MvPolynomial.aeval L (Q.map (IsLocalRing.residue S)) :
          MvPolynomial σ (IsLocalRing.ResidueField S)) : MvPowerSeries σ (IsLocalRing.ResidueField S)) =
          ∑ d ∈ Q.support, C (IsLocalRing.residue S (Q.coeff d)) *
            ∏ i, (L i : MvPowerSeries σ (IsLocalRing.ResidueField S)) ^ d i := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_eq']
        rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [map_mul, map_prod]
        simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_pow, MvPolynomial.coe_C]
      rw [e1, e2, ← Finset.sum_sub_distrib]
      refine le_order_sum _ _ _ fun d hd => ?_
      have t0 : AgreeBeyondOrder (ψ (Q.coeff d)) (C (IsLocalRing.residue S (Q.coeff d))) 0 := by
        refine ⟨by simp, by simp, ?_⟩
        refine (one_le_order_iff_constCoeff_eq_zero).2 ?_
        rw [map_sub, hψ, constantCoeff_C, sub_self]
      have t := agreeBeyondOrder_mul t0 (agreeBeyondOrder_prod Finset.univ (fun i => ψ (y i))
        (fun i => (L i : MvPowerSeries σ (IsLocalRing.ResidueField S))) d
        fun i _ => agreeBeyondOrder_linearPart _ (by rw [hψ]; exact (IsLocalRing.residue_eq_zero_iff _).2 (ymem i)))
      rw [zero_add, hdeg d hd] at t
      exact t.2.2
    rw [hf, zero_sub, order_neg] at key
    have hhom : (MvPolynomial.aeval L (Q.map (IsLocalRing.residue S))).IsHomogeneous (1 * n) :=
      (hQ.map _).aeval L fun i => isHomogeneous_linearPart _
    have hP : MvPolynomial.aeval L (Q.map (IsLocalRing.residue S)) = 0 := by
      ext d
      rw [MvPolynomial.coeff_zero_apply]
      by_cases hd : d.degree = n
      · rw [← MvPolynomial.coeff_coe]
        refine coeff_of_lt_order (lt_of_lt_of_le ?_ key)
        rw [hd]; exact_mod_cast Nat.lt_succ_self n
      · exact hhom.coeff_eq_zero (by rw [one_mul]; exact hd)
    have hQ0 : Q.map (IsLocalRing.residue S) = 0 := hinj (by rw [hP, map_zero])
    have hc : ∀ d, Q.coeff d ∈ m := fun d => by
      have := congrArg (MvPolynomial.coeff d) hQ0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at this
      exact (IsLocalRing.residue_eq_zero_iff _).1 this
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Ideal.sum_mem _ fun d hd => ?_
    rw [pow_succ']
    refine Ideal.mul_mem_mul (by simpa using hc d) ?_
    have : ∏ i, y i ^ d i ∈ ∏ i, m ^ d i := Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (ymem i) _
    rwa [Finset.prod_pow_eq_pow_sum, hdeg d hd] at this
  have hall : ∀ n, f ∈ m ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => exact step n ih
  have h := (Submodule.mem_iInf _).2 hall
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal S).ne_top] at h
  exact h
end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LinearPartExpansion

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LinearPartExpansion
section
open MvPolynomial
variable {κ : Type*} [Field κ] {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]

theorem aeval_matrix_injective_of_isUnit_det (M : Matrix ι ι κ) (hM : IsUnit M.det) :
    Function.Injective (aeval (fun r => ∑ l, C (M r l) * X l) : MvPolynomial ι κ →ₐ[κ] MvPolynomial ι κ) := by
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hinv : (aeval (fun l => ∑ r, C (M⁻¹ l r) * X r) : MvPolynomial ι κ →ₐ[κ] MvPolynomial ι κ).comp
      (aeval (fun r => ∑ l, C (M r l) * X l)) = AlgHom.id κ _ := by
    refine MvPolynomial.algHom_ext fun r => ?_
    simp only [AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C, AlgHom.id_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ r', ∑ l, algebraMap κ (MvPolynomial ι κ) (M r l) * (C (M⁻¹ l r') * X r') =
        C ((M * M⁻¹) r r') * X r' := by
      intro r'
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [MvPolynomial.algebraMap_eq, map_mul]; ring
    simp_rw [h1, hMN, Matrix.one_apply]
    simp
  intro P Q h
  have hP := DFunLike.congr_fun hinv P
  have hQ := DFunLike.congr_fun hinv Q
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at hP hQ
  rw [← hP, ← hQ, h]

theorem aeval_linearForms_injective_of_isUnit_det {c : ℕ} (b : Fin c → σ → κ) (M : Matrix ι ι κ) (hM : IsUnit M.det) (e : Fin c → ι)
    (he : Function.Injective e) (a : ι → σ) (hab : ∀ i l, b i (a l) = M (e i) l) :
    Function.Injective (aeval (fun i => ∑ j, monomial (Finsupp.single j 1) (b i j)) :
      MvPolynomial (Fin c) κ →ₐ[κ] MvPolynomial σ κ) := by
  classical
  set Φ : MvPolynomial σ κ →ₐ[κ] MvPolynomial ι κ := aeval (fun j => ∑ l, if a l = j then X l else 0)
  set B : ι → MvPolynomial ι κ := fun r => ∑ l, C (M r l) * X l
  have hcomp : Φ.comp (aeval (fun i => ∑ j, monomial (Finsupp.single j 1) (b i j))) =
      (aeval B).comp (rename e) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, aeval_X, rename_X, map_sum]
    simp only [B, ← C_mul_X_eq_monomial, map_mul, aeval_C, Φ, aeval_X, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_ite_eq]
    simp [hab, MvPolynomial.algebraMap_eq]
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h1 := DFunLike.congr_fun hcomp P
  simp only [AlgHom.comp_apply, hP, map_zero] at h1
  have h2 : rename e P = 0 := aeval_matrix_injective_of_isUnit_det M hM (by rw [← h1, map_zero])
  exact rename_injective e he (by rw [h2, map_zero])
end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LinearPartExpansion

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LinearPartExpansion
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_mul {σ : Type} {T : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (T : Set K) F)
    (hG : HasCoeffsIn (T : Set K) G) : HasCoeffsIn (T : Set K) (F * G) := by
  classical
  intro d; rw [coeff_mul]; exact T.sum_mem fun p _ => T.mul_mem (hF _) (hG _)

theorem hasCoeffsIn_add {σ : Type} {T : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (T : Set K) F)
    (hG : HasCoeffsIn (T : Set K) G) : HasCoeffsIn (T : Set K) (F + G) := by
  intro d; rw [map_add]; exact T.add_mem (hF _) (hG _)

theorem hasCoeffsIn_C {σ : Type} {T : Subalgebra k K} {a : K} (ha : a ∈ T) : HasCoeffsIn (T : Set K) (C a : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_C]; split_ifs
  · exact ha
  · exact T.zero_mem

theorem hasCoeffsIn_one {σ : Type} {T : Subalgebra k K} : HasCoeffsIn (T : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_one]; split_ifs
  · exact T.one_mem
  · exact T.zero_mem

theorem hasCoeffsIn_X {σ : Type} {T : Subalgebra k K} (s : σ) : HasCoeffsIn (T : Set K) (X s : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_X]; split_ifs
  · exact T.one_mem
  · exact T.zero_mem

theorem hasCoeffsIn_pow {σ : Type} {T : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (T : Set K) F) :
    ∀ n : ℕ, HasCoeffsIn (T : Set K) (F ^ n)
  | 0 => by rw [pow_zero]; exact hasCoeffsIn_one
  | n + 1 => by rw [pow_succ]; exact hasCoeffsIn_mul (hasCoeffsIn_pow hF n) hF

theorem hasCoeffsIn_prod {σ ι : Type} {T : Subalgebra k K} (s : Finset ι) (F : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, HasCoeffsIn (T : Set K) (F i)) : HasCoeffsIn (T : Set K) (∏ i ∈ s, F i) :=
  Finset.prod_induction _ (fun G => HasCoeffsIn (T : Set K) G) (fun _ _ => hasCoeffsIn_mul) hasCoeffsIn_one h

theorem isU_one {T : Subalgebra k K} : IsUnitIn T 1 := ⟨T.one_mem, one_ne_zero, by rw [inv_one]; exact T.one_mem⟩

theorem hasCoeffsIn_expansion_of_isLocOf {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    {A T : Subalgebra k K} (hAT : IsLocalizationOf A T) (hk : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f)) :
    ∀ g ∈ T, HasCoeffsIn (T : Set K) (τ g) := by
  intro g hg
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hAT.2 g hg
  have hbT : HasCoeffsIn (T : Set K) (τ b) := fun d => hAT.1 (hk b hb d)
  have haT : HasCoeffsIn (T : Set K) (τ a) := fun d => hAT.1 (hk a ha d)
  obtain ⟨hi, hmul⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.hasCoeffsIn_inv_of_isUnitIn_constantCoeff hbT (by rw [h0]; exact hbu)
  have hb0 : b ≠ 0 := hbu.2.1
  have e1 : τ (a / b) * τ b = τ a := by rw [← map_mul, div_mul_cancel₀ a hb0]
  have e : τ (a / b) = τ a * (τ b)⁻¹ := by
    calc τ (a / b) = τ (a / b) * (τ b * (τ b)⁻¹) := by rw [hmul, mul_one]
      _ = τ a * (τ b)⁻¹ := by rw [← mul_assoc, e1]
  rw [e]; exact hasCoeffsIn_mul haT hi

theorem hasCoeffsIn_expansion_of_isTorusPresentation {j : ℕ} {G : TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p) {A : Subalgebra k K}
    (hA : G.IsGradedSubalgebra A) : ∀ f ∈ A, HasCoeffsIn (A : Set K) (p.τ f) := by
  obtain ⟨-, -, hN, hw⟩ := hp
  have hU : ∀ n : Fin p.N → ℕ, HasCoeffsIn (A : Set K) (∏ i : Fin p.N, (1 + X i : MvPowerSeries (Fin p.N) K) ^ n i) :=
    fun n => hasCoeffsIn_prod _ _ fun i _ => hasCoeffsIn_pow (hasCoeffsIn_add hasCoeffsIn_one (hasCoeffsIn_X i)) _
  have hc : ∀ n : Fin p.N → ℕ, constantCoeff (∏ i : Fin p.N, (1 + X i : MvPowerSeries (Fin p.N) K) ^ n i) = 1 := by
    intro n; simp [map_prod]
  have hmem : ∀ l, ∀ f ∈ G.pc l ⊓ Subalgebra.toSubmodule A, HasCoeffsIn (A : Set K) (p.τ f) := by
    intro l f hf
    have hfA : f ∈ A := hf.2
    have he := hw l f hf.1
    obtain ⟨hi, hmul⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.hasCoeffsIn_inv_of_isUnitIn_constantCoeff (hU fun i => (-l (Fin.cast hN i)).toNat)
      (by rw [hc]; exact isU_one)
    have e : p.τ f = C f * (∏ i : Fin p.N, (1 + X i : MvPowerSeries (Fin p.N) K) ^ (l (Fin.cast hN i)).toNat) *
        (∏ i : Fin p.N, (1 + X i : MvPowerSeries (Fin p.N) K) ^ (-l (Fin.cast hN i)).toNat)⁻¹ := by
      rw [← he, mul_assoc, hmul, mul_one]
    rw [e]; exact hasCoeffsIn_mul (hasCoeffsIn_mul (hasCoeffsIn_C hfA) (hU _)) hi
  intro f hf
  have hf' : f ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A := hA hf
  refine Submodule.iSup_induction _ (motive := fun f => HasCoeffsIn (A : Set K) (p.τ f)) hf' hmem ?_ ?_
  · intro d; rw [map_zero, map_zero]; exact A.zero_mem
  · intro x y hx hy; rw [map_add]; exact hasCoeffsIn_add hx hy

theorem exists_algHom_eq_wordExpansion (l : List (LocalPresentation k K)) :
    ∃ τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (wordExpansion l).σ K, ∀ f, τ f = (wordExpansion l).τ f := by
  induction l with
  | nil =>
    refine ⟨IsScalarTower.toAlgHom (⊥ : Subfield k) K _, fun f => ?_⟩
    show (IsScalarTower.toAlgHom (⊥ : Subfield k) K (MvPowerSeries Empty K)) f = C f
    rw [IsScalarTower.toAlgHom_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  | cons p l ih =>
    obtain ⟨τ, h⟩ := ih
    exact ⟨(Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.mapCoeffsFlatten p.τ).comp τ, fun f => by
      show Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.mapCoeffsFlatten p.τ (τ f) = compExpansion p.τ (wordExpansion l).τ f
      rw [h, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.compExpansion_eq_mapCoeffsFlatten]⟩

theorem hasCoeffsIn_wordExpansion {T : Subalgebra k K} : ∀ {l : List (LocalPresentation k K)},
    (∀ p ∈ l, ∀ f ∈ T, HasCoeffsIn (T : Set K) (p.τ f)) → ∀ f ∈ T, HasCoeffsIn (T : Set K) ((wordExpansion l).τ f)
  | [], _ => fun f hf => hasCoeffsIn_C hf
  | p :: l, h => fun f hf d => by
    show coeff _ (p.τ (coeff _ ((wordExpansion l).τ f))) ∈ T
    exact h p (by simp) _ (hasCoeffsIn_wordExpansion (fun q hq => h q (by simp [hq])) f hf _) _

theorem exists_mem_right_of_forall₂ {α β : Type*} {P : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ →
    ∀ a ∈ l₁, ∃ b ∈ l₂, P a b
  | _, _, .nil => by simp
  | _, _, .cons h t => fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, by simp, h⟩
    · obtain ⟨b, hb, hab⟩ := exists_mem_right_of_forall₂ t a ha; exact ⟨b, by simp [hb], hab⟩

theorem exists_mem_left_of_forall₂ {α β : Type*} {P : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ →
    ∀ b ∈ l₂, ∃ a ∈ l₁, P a b
  | _, _, .nil => by simp
  | _, _, .cons h t => fun b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, h⟩
    · obtain ⟨a, ha, hab⟩ := exists_mem_left_of_forall₂ t b hb; exact ⟨a, by simp [ha], hab⟩

theorem isPoint_of_mem_of_isNormalSeparatedVariety {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (h : R ∈ W) : IsPoint R := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at h
  obtain ⟨A, hA, hRA⟩ := h
  exact ⟨A, hs A hA, hRA⟩

theorem dominates_trans {a b c : Subalgebra k K} (hab : Dominates a b) (hbc : Dominates b c) : Dominates a c :=
  ⟨le_trans hbc.1 hab.1, hbc.2.trans hab.2⟩

theorem mem_spec_of_le (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {A T : Subalgebra k K} (hT : T ∈ W)
    (hAW : spec A ⊆ W) (hAT : A ≤ T) : T ∈ spec A := by
  have hloc := (hB.pt (isPoint_of_mem_of_isNormalSeparatedVariety hW hT)).1
  obtain ⟨R₁, ⟨hR₁, hd⟩, -⟩ := hB.centre hloc hAT
  obtain ⟨O, hO, hDominates⟩ := hB.val_ex hloc
  have := hW.2 T hT R₁ (hAW hR₁) O hO hDominates (dominates_trans hDominates hd)
  rw [this]; exact hR₁

theorem hasCoeffsIn_expansion_of_isPresentationWordAt (hB : SubalgebraSpecProperties k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} (c : PresentationChain F F.X) {T R : Subalgebra k K}
    (hT : T ∈ F.X) (hLeTarget : R ≤ T) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt R l) :
    ∀ p ∈ l, ∀ f ∈ T, HasCoeffsIn (T : Set K) (p.τ f) := by
  obtain ⟨l', rfl, h2⟩ := hl
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp'
  · obtain ⟨A, -, hAinv, hTA, -⟩ := F.inv T hT
    exact hasCoeffsIn_expansion_of_isLocOf c.tor.τ c.tor.id0 (hB.spec_iff.1 hTA).2 (hasCoeffsIn_expansion_of_isTorusPresentation c.isTor hAinv)
  · obtain ⟨m, -, hpm⟩ := exists_mem_left_of_forall₂ h2 p hp'
    obtain ⟨i, rfl, R₀, hR₀, hdom⟩ := hpm
    have hAR : m.A i ≤ T := le_trans (hB.spec_iff.1 hR₀).2.1 (le_trans hdom.1 hLeTarget)
    have hTs : T ∈ spec (m.A i) := mem_spec_of_le hB F.var hT (m.chart i).2.1 hAR
    exact hasCoeffsIn_expansion_of_isLocOf _ (m.p i).id0 (hB.spec_iff.1 hTs).2 ((m.chart i).2.2.1).2.1
end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LinearPartExpansion

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LinearPartExpansion
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem numMonomials_eq_zero_of_one_mem {S : Subalgebra k K} {πS : Set K} (Lc : LogCoordinates S πS) (h1 : (1 : K) ∈ πS) : Lc.r = 0 := by
  obtain ⟨a₀, ha₀, hgen, hrad⟩ := Lc.bdry
  have hgenmem : ∀ a ∈ Lc.Q, a ≠ 0 → ((∏ i, Lc.e i ^ a i : Kˣ) : K) ∈ nonUnitsIn S := by
    intro a ha ha0; rw [Lc.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, ha0, rfl⟩)
  by_contra hr
  have hne : ∃ a ∈ Lc.Q, a ≠ 0 := by
    by_contra hc
    push_neg at hc
    have hle : AddSubgroup.closure (Lc.Q : Set (Fin Lc.r → ℤ)) ≤ ⊥ :=
      (AddSubgroup.closure_le _).2 fun a ha => by rw [SetLike.mem_coe, AddSubgroup.mem_bot]; exact hc a ha
    rw [Lc.gen] at hle
    have hv := hle (AddSubgroup.mem_top (Pi.single (⟨0, Nat.pos_of_ne_zero hr⟩ : Fin Lc.r) (1 : ℤ)))
    rw [AddSubgroup.mem_bot] at hv
    have := congrFun hv ⟨0, Nat.pos_of_ne_zero hr⟩
    simp at this
  obtain ⟨a, ha, ha0⟩ := hne
  by_cases h0 : a₀ = 0
  · obtain ⟨n, hn⟩ := hgen a ha
    rw [h0, smul_zero, zero_sub] at hn
    have h1m := hgenmem a ha ha0
    have h2m := hgenmem (-a) hn (neg_ne_zero.2 ha0)
    have hprod : ((∏ i, Lc.e i ^ (-a) i : Kˣ) : K) * ((∏ i, Lc.e i ^ a i : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, ← Finset.prod_mul_distrib]
      simp [← zpow_add]
    have h1n : (1 : K) ∈ nonUnitsIn S := by
      rw [Lc.maxl] at h1m ⊢
      have := Submodule.smul_mem _ (⟨_, h2m.1⟩ : S) h1m
      rw [Subalgebra.smul_def] at this
      rw [← hprod]; exact this
    exact h1n.2 isU_one
  · have h1m := hgenmem a₀ ha₀ h0
    apply h1m.2
    have h1r : (1 : K) ∈ radicalIn S {((∏ i, Lc.e i ^ a₀ i : Kˣ) : K)} := by
      rw [← hrad]; exact ⟨S.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
    obtain ⟨-, n, hn⟩ := h1r
    rw [one_pow] at hn
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hn
    rw [Subalgebra.smul_def] at hb
    refine ⟨h1m.1, Units.ne_zero _, ?_⟩
    rw [show ((∏ i, Lc.e i ^ a₀ i : Kˣ) : K)⁻¹ = (b : K) from (eq_inv_of_mul_eq_one_left hb).symm]; exact b.2

theorem nonUnitsIn_eq_spanIn_freeParams {S : Subalgebra k K} {πS : Set K} (Lc : LogCoordinates S πS) (hr : Lc.r = 0) :
    nonUnitsIn S = spanIn S (Set.range Lc.y) := by
  rw [Lc.maxl]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨a, -, ha0, -⟩ | h)
    · exact absurd (funext fun i => (Fin.cast hr i).elim0) ha0
    · exact h
  · exact Or.inr

theorem maximalIdeal_eq_span_of_nonUnitsIn_eq_spanIn (hB : SubalgebraSpecProperties k) {S : Subalgebra k K} [IsLocalRing S] {c : ℕ} (y : Fin c → S)
    (h : nonUnitsIn S = spanIn S (Set.range fun i => (y i : K))) :
    IsLocalRing.maximalIdeal S = Ideal.span (Set.range y) := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
  have e1 : (¬ IsUnitIn S (x : K)) ↔ (x : K) ∈ nonUnitsIn S := ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  rw [e1, h]
  have hmap : Submodule.map (Algebra.linearMap S K) (Ideal.span (Set.range y)) =
      Submodule.span S (Set.range fun i => (y i : K)) := by
    rw [Ideal.span, Submodule.map_span, ← Set.range_comp]; rfl
  constructor
  · intro hx
    change (x : K) ∈ Submodule.span S _ at hx
    rw [← hmap] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    have : z = x := Subtype.ext hzx
    rwa [← this]
  · intro hx
    change (x : K) ∈ Submodule.span S _
    rw [← hmap]; exact ⟨x, hx, rfl⟩

theorem exists_isUnitIn_coeff_expansion_of_ne_zero (hB : SubalgebraSpecProperties k) {S : Subalgebra k K} [IsLocalRing S] [IsNoetherianRing S] (W : SeriesExpansion K)
    (τh : K →ₐ[(⊥ : Subfield k)] MvPowerSeries W.σ K) (hτh : ∀ f, τh f = W.τ f)
    (h0 : ∀ f, constantCoeff (W.τ f) = f) (hk : ∀ f ∈ S, HasCoeffsIn (S : Set K) (W.τ f)) (π : IdealSheaf k K)
    (h1 : (1 : K) ∈ π S) (hsub : IsLogSubmersive π S W) :
    ∀ f ∈ S, f ≠ 0 → ∃ d, IsUnitIn S (coeff d (W.τ f)) := by
  classical
  obtain ⟨Lc, a, hdet⟩ := hsub
  have hr := numMonomials_eq_zero_of_one_mem Lc h1
  haveI : Finite W.σ := W.fin
  haveI : Fintype W.σ := Fintype.ofFinite _
  let φ0 : S → MvPowerSeries W.σ S := fun s d => ⟨coeff d (W.τ s), hk s s.2 d⟩
  have hmap : ∀ s : S, MvPowerSeries.map (algebraMap S K) (φ0 s) = τh s := by
    intro s; ext d; rw [coeff_map, hτh]; rfl
  have hinjm : Function.Injective (MvPowerSeries.map (σ := W.σ) (algebraMap S K)) := by
    intro F G h; ext d; have := congrArg (coeff d) h; rw [coeff_map, coeff_map] at this; exact this
  let φS : S →+* MvPowerSeries W.σ S :=
    { toFun := φ0
      map_one' := hinjm (by simp only [hmap, map_one, OneMemClass.coe_one])
      map_mul' := fun x y => hinjm (by simp only [map_mul, hmap, Subalgebra.coe_mul])
      map_zero' := hinjm (by simp only [hmap, map_zero, ZeroMemClass.coe_zero])
      map_add' := fun x y => hinjm (by simp only [map_add, hmap, Subalgebra.coe_add]) }
  let ψ : S →+* MvPowerSeries W.σ (IsLocalRing.ResidueField S) := (MvPowerSeries.map (IsLocalRing.residue S)).comp φS
  have hψc : ∀ s d, coeff d (ψ s) = IsLocalRing.residue S (φ0 s d) := fun s d => by
    show coeff d ((MvPowerSeries.map (σ := W.σ) (IsLocalRing.residue S)) (φS s)) = _
    rw [coeff_map]; rfl
  have hψ : ∀ s, constantCoeff (ψ s) = IsLocalRing.residue S s := by
    intro s
    rw [← coeff_zero_eq_constantCoeff_apply, hψc]
    congr 1; apply Subtype.ext; show coeff 0 (W.τ s) = s; rw [coeff_zero_eq_constantCoeff_apply, h0]
  have hNon := nonUnitsIn_eq_spanIn_freeParams Lc hr
  have hyS : ∀ i, Lc.y i ∈ S := fun i => by
    have : Lc.y i ∈ nonUnitsIn S := by rw [hNon]; exact Submodule.subset_span ⟨i, rfl⟩
    exact this.1
  have hWS : ∀ i, Lc.W i ∈ S := Lc.res.1
  let y' : Fin Lc.c → S := fun i => ⟨Lc.y i, hyS i⟩
  have hm := maximalIdeal_eq_span_of_nonUnitsIn_eq_spanIn hB y' hNon
  let Ms : Matrix (Fin Lc.r ⊕ Fin Lc.c ⊕ Fin Lc.d) (Fin Lc.r ⊕ Fin Lc.c ⊕ Fin Lc.d) S := Matrix.of fun r l =>
    Sum.elim (fun _ => (0 : S)) (Sum.elim (fun i => (⟨coeff (Finsupp.single (a l) 1) (W.τ (Lc.y i)), hk _ (hyS i) _⟩ : S))
      (fun i => (⟨coeff (Finsupp.single (a l) 1) (W.τ (Lc.W i)), hk _ (hWS i) _⟩ : S))) r
  have hMs : (algebraMap S K).mapMatrix Ms = Matrix.of (fun i l => coeff (Finsupp.single (a l) 1)
      (Sum.elim (fun i => C ((Lc.e i : K)⁻¹) * W.τ (Lc.e i))
        (Sum.elim (fun i => W.τ (Lc.y i)) (fun i => W.τ (Lc.W i))) i)) := by
    ext r l
    rcases r with i | i | i
    · exact (Fin.cast hr i).elim0
    · rfl
    · rfl
  have hunit : IsUnit Ms.det := by
    rw [← hB.isU_iff]
    have : ((Ms.det : S) : K) = _ := (RingHom.map_det (algebraMap S K) Ms).trans (congrArg Matrix.det hMs)
    rw [this]; exact hdet
  have hunit' : IsUnit ((IsLocalRing.residue S).mapMatrix Ms).det := by
    rw [← RingHom.map_det]; exact hunit.map _
  have hinj := aeval_linearForms_injective_of_isUnit_det (fun i j => coeff (Finsupp.single j 1) (ψ (y' i))) ((IsLocalRing.residue S).mapMatrix Ms)
    hunit' (fun i => (Sum.inr (Sum.inl i) : Fin Lc.r ⊕ Fin Lc.c ⊕ Fin Lc.d)) (fun i i' h => by simpa using h) a
    (fun i l => by rw [hψc]; rfl)
  intro f hf hf0
  by_contra hno
  push_neg at hno
  apply hf0
  have : (⟨f, hf⟩ : S) = 0 := eq_zero_of_map_eq_zero_of_aeval_lin_injective ψ hψ y' hm hinj ⟨f, hf⟩ (by
    ext d
    rw [map_zero, hψc, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      ← hB.isU_iff]
    exact hno d)
  exact congrArg Subtype.val this

end

theorem gaussPointSupportEqTop (k : Type u) [Field k] : GaussPointSupportEqTop k := by
  intro A lam hA w hw η hG
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k
  obtain ⟨hwX, h1π, -⟩ := hw
  obtain ⟨R, hRX, hwR, hRη, -, l, hl, hv⟩ := hG
  have hkS := hasCoeffsIn_expansion_of_isPresentationWordAt hB A.c hwX hwR.1 hl
  have hkR := hasCoeffsIn_expansion_of_isPresentationWordAt hB A.c hRX le_rfl hl
  obtain ⟨l', rfl, h2⟩ := hl
  have hSpt := isPoint_of_mem_of_isNormalSeparatedVariety A.F.var hwX
  obtain ⟨hSloc, -, -, hSnoeth, -⟩ := hB.pt hSpt
  letI : IsLocalRing w.R := hB.loc_iff.1 hSloc
  haveI : IsNoetherianRing w.R := hSnoeth
  have h1pull : (1 : A.K) ∈ pullback A.F.X A.F.π w.R :=
    Submodule.subset_span ⟨w.R, hwX, ⟨le_rfl, subset_rfl⟩, h1π⟩
  have hlamU : IsUnitIn w.R lam := by
    obtain ⟨hlS, hl0, hsub⟩ := hA.mono w.R hwX
    obtain ⟨-, n, hn⟩ := hsub h1pull
    rw [one_pow] at hn
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hn
    rw [Subalgebra.smul_def] at hb
    refine ⟨hlS, hl0, ?_⟩
    rw [show lam⁻¹ = (b : A.K) from (eq_inv_of_mul_eq_one_left hb).symm]; exact b.2
  obtain ⟨m, hm, hnull⟩ := hA.null
  obtain ⟨p, hpl, hpm⟩ := exists_mem_right_of_forall₂ h2 m hm
  obtain ⟨i, rfl, R₀, hR₀, hdom⟩ := hpm
  have hAS : m.A i ≤ w.R := le_trans (hB.spec_iff.1 hR₀).2.1 (le_trans hdom.1 hwR.1)
  obtain ⟨R₁, ⟨hR₁, hd₁⟩, -⟩ := hB.centre hSloc hAS
  have hpS : m.p i ∈ m.presentationsAt w.R := ⟨i, rfl, R₁, hR₁, hd₁⟩
  have hT : IsUnitIn w.R (m.p i).T := by rw [(hnull i).1.T_eq]; exact hlamU
  have hsub := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogSubmersions.isLogSubmersive_wordExpansion_of_pair _ w.R (A.c.tor :: l') A.c.tor (m.p i) (by simp) (by simp [hpl])
    (A.c.unit m hm w.R hwX (m.p i) hpS hT)
  obtain ⟨τh, hτh⟩ := exists_algHom_eq_wordExpansion (A.c.tor :: l')
  have key := exists_isUnitIn_coeff_expansion_of_ne_zero hB (wordExpansion (A.c.tor :: l')) τh hτh (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogSubmersions.constantCoeff_wordExpansion _) (hasCoeffsIn_wordExpansion hkS)
    (pullback A.F.X A.F.π) h1pull hsub
  have hpos : ∀ f ∈ R, f ≠ 0 → η.v f ≠ 0 := by
    intro f hf hf0
    obtain ⟨d, hd⟩ := key f (hwR.1 hf) hf0
    have hwv : w.v (coeff d ((wordExpansion (A.c.tor :: l')).τ f)) ≠ 0 := fun h => ((w.supp _ hd.1).1 h) hd
    rw [hv f hf]
    have hbdd : BddAbove (Set.range fun d => w.v (coeff d ((wordExpansion (A.c.tor :: l')).τ f))) :=
      ⟨1, by rintro _ ⟨d', rfl⟩; exact (hwR.2 _ (hasCoeffsIn_wordExpansion hkR f hf d')).1⟩
    exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (w.nonneg _) (Ne.symm hwv)) (le_ciSup hbdd d))
  obtain ⟨-, -, hRfrac, -⟩ := hB.pt (isPoint_of_mem_of_isNormalSeparatedVariety A.F.var hRX)
  rw [eq_top_iff]
  intro x _
  obtain ⟨a', ha', b, hb, hb0, rfl⟩ := hRfrac x
  have hbu : IsUnitIn η.R b := by
    by_contra hn
    exact hpos b hb hb0 ((η.supp b (hRη hb)).2 hn)
  rw [div_eq_mul_inv]; exact η.R.mul_mem (hRη ha') hbu.2.2

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LinearPartExpansion
