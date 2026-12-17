import Desingularization.SemistableReduction.LevelSubgroups.SeparableRootSpecialization
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.SeparableHomSpecialization
open Polynomial
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

variable (p : ℕ) [Fact p.Prime]

lemma linearIndependent_pow_of_isSeparableHom {κ E : Type u} [Field κ] [Field E] [Algebra κ E] (hsep : IsSeparableHom p (algebraMap κ E))
    {ι : Type*} [Finite ι] (x : ι → E) (hx : LinearIndependent κ x) :
    LinearIndependent κ (fun i => x i ^ p) := by
  classical
  haveI := Fintype.ofFinite ι
  let eq := Fintype.equivFin ι
  let y : Fin (Fintype.card ι) → E := fun k => x (eq.symm k)
  have hy : ∀ c : Fin (Fintype.card ι) → κ, ∑ k, algebraMap κ E (c k) * y k = 0 → c = 0 := by
    intro c hc
    funext k
    have := Fintype.linearIndependent_iff.1 (hx.comp _ eq.symm.injective) c
      (by simp only [Algebra.smul_def, Function.comp_apply]; exact hc)
    exact this k
  have h2 := hsep _ y hy
  have h3 : LinearIndependent κ (fun k => y k ^ p) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have := h2 c (by simpa only [Algebra.smul_def] using hc)
    intro k
    exact congrFun this k
  have h4 := h3.comp _ eq.injective
  convert h4 using 1
  funext i
  simp [y]

theorem nonempty_adjoin_algHom_of_isSeparableHom {κ E : Type u} [Field κ] [Field E] [CharP κ p] [IsSepClosed κ] [Algebra κ E]
    (hsep : IsSeparableHom p (algebraMap κ E)) (s : Finset E) :
    Nonempty (Algebra.adjoin κ (s : Set E) →ₐ[κ] κ) := by
  classical
  haveI : ExpChar κ p := ExpChar.prime (Fact.out : p.Prime)
  let F := IntermediateField.adjoin κ (s : Set E)
  haveI : Algebra.EssFiniteType κ F := by
    haveI : Algebra.FiniteType κ (Algebra.adjoin κ (s : Set E)) := .adjoin_of_finite s.finite_toSet
    haveI : Algebra.EssFiniteType (Algebra.adjoin κ (s : Set E)) F :=
      .of_isLocalization _ (nonZeroDivisors _)
    exact .comp _ (Algebra.adjoin κ (s : Set E)) _
  have H : ∀ s0 : Finset F, LinearIndepOn κ _root_.id (s0 : Set F) →
      LinearIndepOn κ (· ^ p) (s0 : Set F) := by
    intro s0 hs0
    have h1 : LinearIndependent κ (fun x : (s0 : Set F) => ((x : F) : E)) :=
      LinearIndependent.map' hs0 F.val.toLinearMap
        (LinearMap.ker_eq_bot_of_injective F.val.injective)
    have h2 := linearIndependent_pow_of_isSeparableHom p hsep _ h1
    refine LinearIndependent.of_comp F.val.toLinearMap ?_
    convert h2 using 1
    funext i
    rfl
  obtain ⟨t, ht, hts⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType
      (k := κ) (K := F) p (Fact.out : p.Prime) H
  have hT : Set.range ((↑) : t → F) = (t : Set F) := by ext; simp
  rw [← hT] at hts
  let K := IntermediateField.adjoin κ (Set.range ((↑) : t → F))
  let C := Algebra.adjoin κ (Set.range ((↑) : t → F))
  let e : MvPolynomial t κ ≃ₐ[κ] C := ht.1.aevalEquiv
  haveI : UniqueFactorizationMonoid C := e.toMulEquiv.uniqueFactorizationMonoid inferInstance
  haveI halg : Algebra.IsAlgebraic K F := ht.isAlgebraic_field
  let S' : Set F := ((↑) : F → E) ⁻¹' (s : Set E)
  have hS'fin : S'.Finite := s.finite_toSet.preimage Subtype.val_injective.injOn
  have hKtop : IntermediateField.adjoin K S' = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let M := (IntermediateField.adjoin K S').restrictScalars κ
    have hle : F ≤ M.map F.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      exact (IntermediateField.mem_map M).2 ⟨⟨x, IntermediateField.subset_adjoin κ _ hx⟩,
        IntermediateField.subset_adjoin K S' (show _ ∈ (s : Set E) from hx), rfl⟩
    obtain ⟨y', hy', hyy⟩ := (IntermediateField.mem_map M).1 (hle y.2)
    have : y' = y := Subtype.val_injective hyy
    rw [← this]
    exact hy'
  haveI : FiniteDimensional K F := by
    haveI : Finite S' := hS'fin.to_subtype
    have h1 : FiniteDimensional K (IntermediateField.adjoin K S') :=
      IntermediateField.finiteDimensional_adjoin
        (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
    rw [hKtop] at h1
    exact (IntermediateField.topEquiv (F := K) (E := F)).toLinearEquiv.finiteDimensional
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K F
  haveI : Algebra.IsAlgebraic C F := Algebra.IsAlgebraic.trans C K F
  obtain ⟨y, hy0, hyint⟩ :=
    IsAlgebraic.exists_integral_multiple (Algebra.IsAlgebraic.isAlgebraic (R := C) α)
  set θ : F := y • α with hθdef
  have hyF : algebraMap C F y ≠ 0 := fun h => hy0 (Subtype.val_injective (by
    rw [show (y : F) = algebraMap C F y from rfl, h]; rfl))
  have hθtop : K⟮θ⟯ = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have h1 : α = (algebraMap C F y)⁻¹ * θ := by
      rw [hθdef, Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ hyF, one_mul]
    rw [h1]
    refine mul_mem ?_ (IntermediateField.mem_adjoin_simple_self K θ)
    rw [IsScalarTower.algebraMap_apply C K F y, ← map_inv₀]
    exact IntermediateField.algebraMap_mem _ _
  have hθK : IsIntegral K θ := (Algebra.IsAlgebraic.isAlgebraic (R := K) θ).isIntegral
  have hz : ∀ z : F, ∃ P : K[X], aeval θ P = z := by
    intro z
    have hz' : z ∈ K⟮θ⟯ := hθtop ▸ IntermediateField.mem_top
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθK.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hz'
    obtain ⟨P, hP⟩ := hz'
    exact ⟨P, hP⟩
  have hsθ : IsSeparable K θ := Algebra.IsSeparable.isSeparable K θ
  let z : s → F := fun i => ⟨i, IntermediateField.subset_adjoin κ _ i.2⟩
  haveI i1 : IsFractionRing C K := inferInstance
  haveI i2 : IsScalarTower C K F := inferInstance
  haveI i3 : IsIntegrallyClosed C := UniqueFactorizationMonoid.instIsIntegrallyClosed
  obtain ⟨c, hc⟩ := exists_eval_eq_zero_of_aeval_eq_zero_of_isSeparable (K := K) C e θ hyint hsθ z (fun i => hz (z i))
  refine nonempty_adjoin_algHom_of_eval_eq_zero s c (fun P hP => hc P ?_)
  have hval : ∀ Q : MvPolynomial s κ,
      ((MvPolynomial.aeval z Q : F) : E) = MvPolynomial.aeval (fun i : s => (i : E)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simp only [map_add, IntermediateField.coe_add, hP, hQ]
    | mul_X P i hP => simp only [map_mul, IntermediateField.coe_mul, hP, MvPolynomial.aeval_X, z]
  apply Subtype.val_injective
  rw [hval, hP]
  rfl

end Desingularization.SemistableReduction.AnalyticFrames.SeparableHomSpecialization
