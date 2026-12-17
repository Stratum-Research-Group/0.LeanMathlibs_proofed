import Desingularization.SemistableReduction.EquivariantFamilies.ResidueCoordinates
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationProperties
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem aeval_cons_eq_eval_map_finSuccEquiv {s : ℕ} (P : MvPolynomial (Fin (s + 1)) k) (e : Ω) (W : Fin s → Ω) :
    MvPolynomial.aeval (Fin.cons e W) P =
      ((MvPolynomial.finSuccEquiv k s P).map (MvPolynomial.aeval W).toRingHom).eval e := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, eval_mul, hp, MvPolynomial.aeval_X]
    congr 1
    induction i using Fin.cases with
    | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
    | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω}

theorem restrict_apply (z : K) : Desingularization.restrict (FormalFlows.normValuation Ω) K z = FormalFlows.normValuation Ω (z : Ω) := rfl

theorem exists_norm_pow_mul_monomial_eq_one
    (hA : BddAbove {m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (FormalFlows.normValuation Ω) K) x})
    (C : MonomialChart (FormalFlows.normValuation Ω) K) : ∀ f : Ω, f ∈ K → f ≠ 0 → ∃ m : ℕ, 1 ≤ m ∧ ∃ a : Fin C.r → ℤ,
      ‖f ^ m * ∏ i, C.x i ^ a i‖ = 1 := by
  intro f hfK hf
  by_contra hno
  push Not at hno
  have hxK : ∀ i, C.x i ∈ K := fun i => mem_of_mem_localRing C (C.x_mem i).1
  set xs : Fin (C.r + 1) → K := Fin.snoc (fun i => (⟨C.x i, hxK i⟩ : K)) ⟨f, hfK⟩ with hxs
  have hval : ∀ (m : ℕ) (a : Fin C.r → ℤ),
      FormalFlows.normValuation Ω (f ^ m * ∏ i, C.x i ^ a i) = FormalFlows.normValuation Ω f ^ m * ∏ i, FormalFlows.normValuation Ω (C.x i) ^ a i := by
    intro m a; simp [map_mul, map_pow, map_prod, map_zpow₀]
  have hind : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (FormalFlows.normValuation Ω) K) xs := by
    refine ⟨fun i => ?_, fun a ha => ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        simp only [xs, Fin.snoc_last]
        exact fun h => hf (congrArg Subtype.val h)
      | cast i =>
        simp only [xs, Fin.snoc_castSucc]
        exact fun h => C.valIndep.1 i (congrArg Subtype.val h)
    · rw [Fin.prod_univ_castSucc] at ha
      simp only [xs, Fin.snoc_castSucc, Fin.snoc_last, restrict_apply] at ha
      set c := a (Fin.last C.r)
      have hx0 : ∀ b : Fin C.r → ℤ, ∏ i, FormalFlows.normValuation Ω (C.x i) ^ b i = 1 → b = 0 := C.valIndep.2
      rcases lt_trichotomy c 0 with hc | hc | hc
      · exfalso
        refine hno (-c).toNat (by omega) (fun i => -a (Fin.castSucc i)) (normValuation_eq_one_iff.1 ?_)
        rw [hval]
        have e1 : FormalFlows.normValuation Ω f ^ (-c).toNat = (FormalFlows.normValuation Ω f ^ c)⁻¹ := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
        rw [e1]
        simp only [zpow_neg]
        rw [Finset.prod_inv_distrib, ← mul_inv, mul_comm, ha, inv_one]
      · have h1 := hx0 _ (by rw [hc, zpow_zero, mul_one] at ha; exact ha)
        funext i
        induction i using Fin.lastCases with
        | last => exact hc
        | cast i => exact congrFun h1 i
      · exfalso
        refine hno c.toNat (by omega) (fun i => a (Fin.castSucc i)) (normValuation_eq_one_iff.1 ?_)
        rw [hval]
        have e1 : FormalFlows.normValuation Ω f ^ c.toNat = FormalFlows.normValuation Ω f ^ c := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hc.le]
        rw [e1, mul_comm, ha]
  have hmem : C.r + 1 ∈ {m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (FormalFlows.normValuation Ω) K) x} := ⟨xs, hind⟩
  have := le_csSup hA hmem
  rw [← Desingularization.rationalRank, ← C.r_eq] at this
  omega

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} [IsAlgClosed Ω]

theorem exists_residue_polynomial_norm_eval_lt_one (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hB : BddAbove {m | ∃ W : Fin m → K, Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict (FormalFlows.normValuation Ω) K) W})
    (C : MonomialChart (FormalFlows.normValuation Ω) K) : ∀ e : Ω, e ∈ K → ‖e‖ = 1 →
      ∃ H : Polynomial (MvPolynomial (Fin C.s) k), 1 ≤ H.natDegree ∧
        ‖MvPolynomial.aeval C.W H.leadingCoeff‖ = 1 ∧
        ‖(H.map (MvPolynomial.aeval C.W).toRingHom).eval e‖ < 1 := by
  intro e heK he
  have hW1 : ∀ l, ‖C.W l‖ ≤ 1 := fun l => norm_le_one_of_mem_localRing C (C.W_mem l)
  set Ws : Fin (C.s + 1) → K := Fin.cons ⟨e, heK⟩ (residueCoordinatesInField C) with hWs
  have hcoe : (fun i => (Ws i : Ω)) = Fin.cons e C.W := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ l => rfl
  have hnot : ¬ Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict (FormalFlows.normValuation Ω) K) Ws := fun hind => by
    have hmem : C.s + 1 ∈ {m | ∃ W : Fin m → K, Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict (FormalFlows.normValuation Ω) K) W} :=
      ⟨Ws, hind⟩
    have := le_csSup hB hmem
    rw [← Desingularization.residueTrdeg, ← C.s_eq] at this
    omega
  unfold Desingularization.AlgebraicIndependentResidues at hnot
  push Not at hnot
  obtain ⟨P, hP0, hP1⟩ := hnot
  rw [restrict_apply, coe_aeval, hcoe, aeval_cons_eq_eval_map_finSuccEquiv] at hP1
  set H := MvPolynomial.finSuccEquiv k C.s P with hH
  have hH0 : H ≠ 0 := fun h =>
    hP0 ((MvPolynomial.finSuccEquiv k C.s).injective (by rw [← hH, h, map_zero]))
  have hHc : ∀ i, ‖(H.map (MvPolynomial.aeval C.W).toRingHom).coeff i‖ ≤ 1 := fun i => by
    rw [coeff_map]; exact norm_aeval_le_one htriv hW1 _
  have hlt : ‖(H.map (MvPolynomial.aeval C.W).toRingHom).eval e‖ < 1 :=
    lt_of_le_of_ne (norm_eval_le_one_of_norm_coeff_le_one hHc he.le) fun h => hP1 (normValuation_eq_one_iff.2 h)
  have hlc : ‖MvPolynomial.aeval C.W H.leadingCoeff‖ = 1 :=
    normValuation_eq_one_iff.1 (C.resIndep _ (leadingCoeff_ne_zero.2 hH0))
  refine ⟨H, ?_, hlc, hlt⟩
  by_contra hd
  push Not at hd
  have hd0 : H.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero hd0, Polynomial.map_C, eval_C] at hlt
  have : H.leadingCoeff = H.coeff 0 := by rw [leadingCoeff, hd0]
  rw [this] at hlc
  exact absurd hlc (ne_of_lt hlt)

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
