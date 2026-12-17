import Foliation.Curves.Local.Derivations.HenselisationEvaluation

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem norm_algebraMap_le_one_of_isCompletedAlgClosureSetup {K : IntermediateField k Ω} (h : IsCompletedAlgClosureSetup K) :
    ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := by
  intro c
  by_cases hc : c = 0
  · simp [hc]
  · exact (h.norm_algebraMap_eq_one c hc).le

variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem norm_xpow (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    ‖F.valuePow γ‖ = Real.exp (-γ) := by
  have h1 := hF.addValReal_valuePow γ hγ
  unfold addValReal at h1
  have hpos : 0 < ‖F.valuePow γ‖ := norm_pos_iff.mpr (hF.valuePow_ne_zero γ hγ)
  rw [← Real.exp_log hpos]
  congr 1
  linarith

theorem norm_u_lt_one (hF : F.IsMonomialFrame) {L : IntermediateField k Ω} {q : ℕ} {y : Fin q → Ω}
    {d : BlockData Ω q} (hd : IsBlockData K L y d) (t : Fin q) : ‖d.normalizedCoord F y t‖ < 1 := by
  obtain ⟨-, hr, hlt⟩ := hd t
  have := (coe_lt_nu_iff' _ _).mp hlt
  unfold BlockData.normalizedCoord
  rw [norm_div, norm_xpow hF hr]
  exact (div_lt_one (Real.exp_pos _)).mpr this

theorem u_mem_relAlgClosureAdjoin (hF : F.IsMonomialFrame) {L : IntermediateField k Ω} (hL : frameFieldAlgClosure F ≤ L) {q : ℕ}
    {y : Fin q → Ω} {d : BlockData Ω q} (hd : IsBlockData K L y d) (t : Fin q) :
    d.normalizedCoord F y t ∈ relAlgClosureAdjoin L (Set.range y) := by
  obtain ⟨ha, hr, -⟩ := hd t
  unfold BlockData.normalizedCoord
  refine div_mem (sub_mem (subset_relAlgClosureAdjoin _ _ ⟨t, rfl⟩) (le_relAlgClosureAdjoin _ _ ha)) ?_
  exact le_relAlgClosureAdjoin _ _ (hL (xpow_mem_frameFieldAlgClosure hF hr))

theorem algebraicIndependent_sub_div {L : IntermediateField k Ω} {q : ℕ} {y : Fin q → Ω}
    (hy : AlgebraicIndependent L y) (a c : Fin q → Ω) (ha : ∀ t, a t ∈ L) (hc : ∀ t, c t ∈ L)
    (hc0 : ∀ t, c t ≠ 0) : AlgebraicIndependent L (fun t => (y t - a t) / c t) := by
  rw [algebraicIndependent_iff_injective_aeval] at hy ⊢
  let a' : Fin q → L := fun t => ⟨a t, ha t⟩
  let c' : Fin q → L := fun t => ⟨c t, hc t⟩
  have hc' : ∀ t, c' t ≠ 0 := fun t h => hc0 t (congrArg Subtype.val h)
  let φ : MvPolynomial (Fin q) L →ₐ[L] MvPolynomial (Fin q) L :=
    MvPolynomial.aeval (fun t => (MvPolynomial.X t - MvPolynomial.C (a' t)) *
      MvPolynomial.C (c' t)⁻¹)
  let ψ : MvPolynomial (Fin q) L →ₐ[L] MvPolynomial (Fin q) L :=
    MvPolynomial.aeval (fun t => MvPolynomial.X t * MvPolynomial.C (c' t) + MvPolynomial.C (a' t))
  have h1 : ∀ p, ψ (φ p) = p := by
    have : ψ.comp φ = AlgHom.id L _ := by
      apply MvPolynomial.algHom_ext
      intro t
      simp only [φ, ψ, AlgHom.comp_apply, MvPolynomial.aeval_X, _root_.map_mul, _root_.map_sub,
        MvPolynomial.aeval_C, AlgHom.id_apply]
      simp only [MvPolynomial.algebraMap_eq, add_sub_cancel_right, mul_assoc, ← _root_.map_mul,
        mul_inv_cancel₀ (hc' t), _root_.map_one, mul_one]
    intro p
    exact AlgHom.congr_fun this p
  have h2 : (MvPolynomial.aeval (fun t => (y t - a t) / c t) :
      MvPolynomial (Fin q) L →ₐ[L] Ω) = (MvPolynomial.aeval y).comp φ := by
    apply MvPolynomial.algHom_ext
    intro t
    simp only [φ, AlgHom.comp_apply, MvPolynomial.aeval_X, _root_.map_mul, _root_.map_sub,
      MvPolynomial.aeval_C, map_inv₀]
    rw [div_eq_mul_inv]
    rfl
  rw [h2]
  exact hy.comp (Function.LeftInverse.injective h1)

theorem algebraicIndependent_u (hF : F.IsMonomialFrame) {L : IntermediateField k Ω} (hL : frameFieldAlgClosure F ≤ L) {q : ℕ}
    {y : Fin q → Ω} (hy : AlgebraicIndependent L y) {d : BlockData Ω q} (hd : IsBlockData K L y d) :
    AlgebraicIndependent L (d.normalizedCoord F y) :=
  algebraicIndependent_sub_div hy d.center (fun t => F.valuePow (d.radius t)) (fun t => (hd t).1)
    (fun t => hL (xpow_mem_frameFieldAlgClosure hF (hd t).2.1)) (fun t => hF.valuePow_ne_zero _ (hd t).2.1)

theorem blockRingHenselisationAndEvaluation (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) (hE2a : HenselizationInIsHenselizationOfNormal K) :
    BlockRingHenselisationAndEvaluation K F := by
  obtain ⟨⟨hc, hU, hS⟩, hF⟩ := h
  have := hc; have := hU; have := hS.isAlgClosed
  have hk := norm_algebraMap_le_one_of_isCompletedAlgClosureSetup hS
  intro L hL q y hy d hd
  have hu1 : ∀ t, ‖d.normalizedCoord F y t‖ < 1 := fun t => norm_u_lt_one hF hd t
  have huL' : ∀ t, d.normalizedCoord F y t ∈ relAlgClosureAdjoin L (Set.range y) := fun t => u_mem_relAlgClosureAdjoin hF hL.2.1 hd t
  have hHens' : IsDominatedHenselianSubring (integerSubalgebra (relAlgClosureAdjoin L (Set.range y)) hk) :=
    isDominatedHenselianSubring_integerSubalgebra (relAlgClosure_relAlgClosure _) hk
  have hHensL : IsDominatedHenselianSubring (integerSubalgebra L hk) := isDominatedHenselianSubring_integerSubalgebra hL.1 hk
  have hsub : normLeOneIn L ∪ Set.range (d.normalizedCoord F y) ⊆ (integerSubalgebra (relAlgClosureAdjoin L (Set.range y)) hk : Set Ω) := by
    rintro x (hx | ⟨t, rfl⟩)
    · exact ⟨le_relAlgClosureAdjoin _ _ hx.1, hx.2⟩
    · exact ⟨huL' t, (hu1 t).le⟩
  have hind : AlgebraicIndependent L (d.normalizedCoord F y) := algebraicIndependent_u hF hL.2.1 hy.2.2.1 hd
  have hindB : AlgebraicIndependent (integerSubalgebra L hk) (d.normalizedCoord F y) :=
    algebraicIndependent_of_coe_subset (B := integerSubalgebra L hk) (L := L) (fun x hx => hx.1) hind
  have := isIntegrallyClosed_integerSubalgebra L hk
  have hIC : IsIntegrallyClosed (Algebra.adjoin k (normLeOneIn L ∪ Set.range (d.normalizedCoord F y))) :=
    isIntegrallyClosed_adjoin_union_algebraicIndependent (B := integerSubalgebra L hk) hindB
  have hnorm : ∀ s ∈ Algebra.adjoin k (normLeOneIn L ∪ Set.range (d.normalizedCoord F y)), ‖s‖ ≤ 1 :=
    fun s hs => (Algebra.adjoin_le hsub hs).2
  have hHenOf : IsHenselizationOf (Algebra.adjoin k (normLeOneIn L ∪ Set.range (d.normalizedCoord F y)))
      (blockHenselization F L y d) := by
    have h1 := hE2a ⟨hc, hU, hS⟩ (Algebra.adjoin k (normLeOneIn L ∪ Set.range (d.normalizedCoord F y))) hnorm hIC
    have h2 : henselizationIn k ((Algebra.adjoin k (normLeOneIn L ∪ Set.range (d.normalizedCoord F y)) : Subalgebra k Ω) : Set Ω)
        = blockHenselization F L y d := henselizationIn_adjoin _
    rw [h2] at h1
    exact h1
  obtain ⟨f0, hf0⟩ := exists_isLocalEvaluation_of_henselisation (B := integerSubalgebra L hk) hHensL hindB hu1 hHenOf
  have hev : IsLocalEvaluation (blockHenselization F L y d) (normLeOneIn L) (Set.range (d.normalizedCoord F y)) (blockEvaluation F L y d) := by
    have hex : ∃ f, IsLocalEvaluation (blockHenselization F L y d) (normLeOneIn L) (Set.range (d.normalizedCoord F y)) f := ⟨f0, hf0⟩
    unfold blockEvaluation localEvaluation
    rw [dif_pos hex]
    exact hex.choose_spec
  refine ⟨hind, hnorm, hHenOf, fun x hx => henselizationIn_le hsub hHens' hx, hev, ?_⟩
  intro f hf a ha
  exact isEvaluationInto_unique (B := integerSubalgebra L hk) hHensL hHenOf (isEvaluationInto_of_isLocalEvaluation hf) (isEvaluationInto_of_isLocalEvaluation hev) a ha

end Foliation.Curves.Local.Derivations
