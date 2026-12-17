import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.Derivations.UltrametricSums

open MvPolynomial

universe u

namespace Foliation.Curves.Local.Derivations

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

section ultra

variable [IsUltrametricDist Ω]

theorem exponents_eq_of_norm_prod_pow_eq {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)
    (hli : LinearIndependent ℚ (fun i => addValReal (x i))) {α β : Fin r →₀ ℕ}
    (h : ‖∏ i, x i ^ α i‖ = ‖∏ i, x i ^ β i‖) : α = β := by
  have hpos : ∀ i, 0 < ‖x i‖ := fun i => norm_pos_iff.mpr (hx0 i)
  have hlog : ∀ γ : Fin r →₀ ℕ, Real.log ‖∏ i, x i ^ γ i‖ = ∑ i, (γ i : ℝ) * Real.log ‖x i‖ := by
    intro γ
    rw [norm_prod, Real.log_prod (fun i _ => by rw [norm_pow]; exact (pow_pos (hpos i) _).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_pow, Real.log_pow]
  have h2 := congrArg Real.log h
  rw [hlog, hlog] at h2
  have hsum : ∑ i, ((α i : ℚ) - (β i : ℚ)) • addValReal (x i) = 0 := by
    simp only [Rat.smul_def, addValReal]
    push_cast
    have : ∑ i, ((α i : ℝ) - (β i : ℝ)) * -Real.log ‖x i‖ =
        -(∑ i, (α i : ℝ) * Real.log ‖x i‖ - ∑ i, (β i : ℝ) * Real.log ‖x i‖) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, h2, sub_self, neg_zero]
  have := Fintype.linearIndependent_iff.mp hli _ hsum
  ext i
  have hi := this i
  have : (α i : ℚ) = β i := sub_eq_zero.mp hi
  exact_mod_cast this

theorem algebraicIndependent_of_addValReal_linearIndependent (htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)
    (hli : LinearIndependent ℚ (fun i => addValReal (x i))) : AlgebraicIndependent k x := by
  classical
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  have hsum : aeval x P = ∑ α ∈ P.support, algebraMap k Ω (P.coeff α) * ∏ i, x i ^ α i := by
    rw [aeval_def, eval₂_eq']
  set f : (Fin r →₀ ℕ) → Ω := fun α => algebraMap k Ω (P.coeff α) * ∏ i, x i ^ α i with hf
  have hnorm : ∀ α ∈ P.support, ‖f α‖ = ‖∏ i, x i ^ α i‖ := by
    intro α hα
    rw [hf]; dsimp only
    rw [norm_mul, htriv _ (mem_support_iff.mp hα), one_mul]
  have hfne : ∀ α ∈ P.support, f α ≠ 0 := by
    intro α hα h0
    have := hnorm α hα
    rw [h0, norm_zero] at this
    have hne : ∏ i, x i ^ α i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx0 i)
    exact hne (norm_eq_zero.mp this.symm)
  have hsupp : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hP0
  obtain ⟨α0, hα0, hmax⟩ := P.support.exists_max_image (fun α => ‖f α‖) hsupp
  have key := norm_sum_eq_max_of_distinct P.support f
    (fun i hi j hj heq _ => exponents_eq_of_norm_prod_pow_eq x hx0 hli
      (by rw [← hnorm i hi, ← hnorm j hj]; exact heq))
    α0 hα0 hmax (hfne α0 hα0)
  rw [← hsum, hP, norm_zero] at key
  exact hfne α0 hα0 (norm_eq_zero.mp key.symm)

theorem norm_aeval_le_one_of_norm_le_one (htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    {σ : Type*} (t : σ → Ω) (ht : ∀ j, ‖t j‖ ≤ 1) (P : MvPolynomial σ k) :
    ‖aeval t P‖ ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    by_cases hc : c = 0
    · simp [hc]
    · rw [htriv c hc]
  | add p q hp hq =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
  | mul_X p j hp =>
    rw [map_mul, aeval_X, norm_mul]
    exact mul_le_one₀ hp (norm_nonneg _) (ht j)

end ultra

theorem exists_bound_card_algebraicIndependent_of_fg (K : IntermediateField k Ω) (hfg : K.FG) :
    ∃ N : ℕ, ∀ (n : ℕ) (v : Fin n → Ω), (∀ i, v i ∈ K) → AlgebraicIndependent k v → n ≤ N := by
  haveI : Algebra.EssFiniteType k K := IntermediateField.essFiniteType_iff.mpr hfg
  obtain ⟨N, hN⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k K)
  refine ⟨N, fun n v hv hind => ?_⟩
  let w : Fin n → K := fun i => ⟨v i, hv i⟩
  have hw : AlgebraicIndependent k w := by
    apply AlgebraicIndependent.of_comp K.val
    have : (K.val ∘ w) = v := by funext i; rfl
    rw [this]; exact hind
  have := hw.lift_cardinalMk_le_trdeg
  rw [hN] at this
  simpa using this

variable (K : IntermediateField k Ω)

theorem exists_divisibleValueGroup_basis_of_isStandardSetup (h : IsStandardSetup K) : ∃ (r : ℕ) (x : Fin r → Ω), (∀ i, x i ∈ K) ∧ (∀ i, x i ≠ 0) ∧
    LinearIndependent ℚ (fun i => addValReal (x i)) ∧
    ∀ γ ∈ divisibleValueGroup K, γ ∈ Submodule.span ℚ (Set.range fun i => addValReal (x i)) := by
  classical
  haveI : IsUltrametricDist Ω := h.2.1
  have hS := h.2.2
  obtain ⟨N, hN⟩ := exists_bound_card_algebraicIndependent_of_fg K hS.fg
  set s : Set ℝ := addValReal '' {a | a ∈ K ∧ a ≠ 0} with hs
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℚ s
  have hpre : ∀ y : b, ∃ a : Ω, (a ∈ K ∧ a ≠ 0) ∧ addValReal a = y := fun y => hbs y.2
  choose a ha hav using hpre

  have hfin : b.Finite := by
    by_contra hinf
    haveI : Infinite b := Set.infinite_coe_iff.mpr hinf
    let e : Fin (N + 1) → b := fun i => Infinite.natEmbedding b i
    have he : Function.Injective e := fun i j hij =>
      Fin.ext ((Infinite.natEmbedding b).injective hij)
    have hli' : LinearIndependent ℚ (fun i => addValReal (a (e i))) := by
      have : (fun i => addValReal (a (e i))) = ((↑) : b → ℝ) ∘ e := by
        funext i; exact hav (e i)
      rw [this]; exact hli.comp e he
    have hind := algebraicIndependent_of_addValReal_linearIndependent hS.norm_algebraMap_eq_one (fun i => a (e i)) (fun i => (ha (e i)).2) hli'
    have := hN (N + 1) (fun i => a (e i)) (fun i => (ha (e i)).1) hind
    omega
  haveI : Fintype b := hfin.fintype
  let e : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  refine ⟨Fintype.card b, fun i => a (e i), fun i => (ha (e i)).1, fun i => (ha (e i)).2, ?_, ?_⟩
  · have : (fun i => addValReal (a (e i))) = ((↑) : b → ℝ) ∘ e := by
      funext i; exact hav (e i)
    rw [this]; exact hli.comp e e.injective
  · intro γ hγ
    have hγ' : γ ∈ Submodule.span ℚ (b : Set ℝ) := by
      rw [hspan]; exact hγ
    refine Submodule.span_mono ?_ hγ'
    intro y hy
    refine ⟨e.symm ⟨y, hy⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact hav ⟨y, hy⟩

theorem aeval_finCons_eq_eval_finSuccEquiv {d : ℕ} (t : Fin d → Ω) (a : Ω) (P : MvPolynomial (Fin (d + 1)) k) :
    aeval (Fin.cons a t : Fin (d + 1) → Ω) P =
      ((MvPolynomial.finSuccEquiv k d P).map (aeval t).toRingHom).eval a := by
  have h : (aeval (Fin.cons a t : Fin (d + 1) → Ω)).toRingHom =
      (Polynomial.evalRingHom a).comp ((Polynomial.mapRingHom (aeval t).toRingHom).comp
        (MvPolynomial.finSuccEquiv k d).toRingEquiv.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact congrArg (fun f => f P) h

theorem exists_residue_transcendenceBasis_of_isStandardSetup (h : IsStandardSetup K) : ∃ (d : ℕ) (t : Fin d → Ω), (∀ j, t j ∈ K) ∧ (∀ j, ‖t j‖ ≤ 1) ∧
    (∀ P : MvPolynomial (Fin d) k, P ≠ 0 → ‖MvPolynomial.aeval t P‖ = 1) ∧
    ∀ a ∈ K, ‖a‖ ≤ 1 → ∃ P : Polynomial (MvPolynomial (Fin d) k), P ≠ 0 ∧
      ‖(P.map (MvPolynomial.aeval t).toRingHom).eval a‖ < 1 := by
  classical
  haveI : IsUltrametricDist Ω := h.2.1
  have hS := h.2.2
  obtain ⟨N, hN⟩ := exists_bound_card_algebraicIndependent_of_fg K hS.fg
  let Good : ℕ → Prop := fun d => ∃ t : Fin d → Ω, (∀ j, t j ∈ K) ∧ (∀ j, ‖t j‖ ≤ 1) ∧
    ∀ P : MvPolynomial (Fin d) k, P ≠ 0 → ‖MvPolynomial.aeval t P‖ = 1
  have hbound : ∀ d, Good d → d ≤ N := by
    rintro d ⟨t, htm, -, ht⟩
    refine hN d t htm ?_
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP
    by_contra hP0
    have := ht P hP0
    rw [hP, norm_zero] at this
    exact zero_ne_one this
  have hgood0 : Good 0 := by
    refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun P hP => ?_⟩
    rw [eq_C_of_isEmpty P, aeval_C]
    refine hS.norm_algebraMap_eq_one _ fun hc => hP ?_
    rw [eq_C_of_isEmpty P, hc, map_zero]
  let d := Nat.findGreatest Good N
  have hd : Good d := Nat.findGreatest_spec (Nat.zero_le N) hgood0
  have hnot : ¬ Good (d + 1) := by
    intro hg
    by_cases hle : d + 1 ≤ N
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self d) hle hg
    · exact hle (hbound _ hg)
  obtain ⟨t, htm, ht1, ht⟩ := hd
  refine ⟨d, t, htm, ht1, ht, fun a ha ha1 => ?_⟩
  have hex : ∃ P : MvPolynomial (Fin (d + 1)) k, P ≠ 0 ∧
      ‖MvPolynomial.aeval (Fin.cons a t : Fin (d + 1) → Ω) P‖ ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    refine hnot ⟨Fin.cons a t, fun j => ?_, fun j => ?_, hcon⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa using ha
      · simpa using htm j
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa using ha1
      · simpa using ht1 j
  obtain ⟨P, hP0, hP1⟩ := hex
  have hle : ‖MvPolynomial.aeval (Fin.cons a t : Fin (d + 1) → Ω) P‖ ≤ 1 := by
    refine norm_aeval_le_one_of_norm_le_one hS.norm_algebraMap_eq_one _ (fun j => ?_) P
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using ha1
    · simpa using ht1 j
  refine ⟨MvPolynomial.finSuccEquiv k d P, fun h0 => hP0 ?_, ?_⟩
  · have := congrArg (MvPolynomial.finSuccEquiv k d).symm h0
    simpa using this
  · rw [← aeval_finCons_eq_eval_finSuccEquiv]
    exact lt_of_le_of_ne hle hP1

end Foliation.Curves.Local.Derivations
