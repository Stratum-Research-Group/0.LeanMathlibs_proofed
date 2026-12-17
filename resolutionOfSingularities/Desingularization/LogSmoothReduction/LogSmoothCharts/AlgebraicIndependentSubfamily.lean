import Desingularization.LogSmoothReduction.LogSmoothCharts.GenericRelationGenerators

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_maximal_algebraicIndependent_subfamily {kk κ : Type*} [Field kk] [Field κ] [Algebra kk κ] {σ : Type} [Fintype σ] [DecidableEq σ]
    (x : σ → κ) : ∃ J : Finset σ, AlgebraicIndependent kk (fun j : J => x j) ∧
      ∀ i, IsAlgebraic (Algebra.adjoin kk (x '' J)) (x i) := by
  classical
  set C := (Finset.univ : Finset (Finset σ)).filter (fun J : Finset σ => AlgebraicIndependent kk (fun j : J => x (j : σ))) with hC
  have hne : C.Nonempty := ⟨(∅ : Finset σ), Finset.mem_filter.2 ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩⟩
  obtain ⟨J, hJC, hmax⟩ := C.exists_max_image Finset.card hne
  have hJ : AlgebraicIndependent kk (fun j : J => x j) := (Finset.mem_filter.1 hJC).2
  refine ⟨J, hJ, fun i => ?_⟩
  by_cases hi : i ∈ J
  · have hmem : x i ∈ Algebra.adjoin kk (x '' J) := Algebra.subset_adjoin ⟨i, hi, rfl⟩
    exact isAlgebraic_algebraMap (⟨x i, hmem⟩ : Algebra.adjoin kk (x '' J))
  · by_contra htr
    have hrange : Set.range (fun j : J => x j) = x '' J := by
      ext y; simp
    have hopt := (AlgebraicIndependent.option_iff (x := fun j : J => x j) (a := x i)).2 ⟨hJ, by rw [hrange]; exact htr⟩
    set J' : Finset σ := insert i J with hJ'
    let f : J' → Option J := fun j => if h : (j : σ) ∈ J then some ⟨j, h⟩ else none
    have hf : Function.Injective f := by
      intro j₁ j₂ h
      have e1 := (Finset.mem_insert.1 j₁.2)
      have e2 := (Finset.mem_insert.1 j₂.2)
      by_cases h1 : (j₁ : σ) ∈ J <;> by_cases h2 : (j₂ : σ) ∈ J <;> simp [f, h1, h2] at h
      · exact h
      · exact Subtype.ext ((e1.resolve_right h1).trans (e2.resolve_right h2).symm)
    have hins : AlgebraicIndependent kk (fun j : J' => x (j : σ)) := by
      have := hopt.comp f hf
      convert this using 1
      funext j
      by_cases h1 : (j : σ) ∈ J
      · simp [f, h1]
      · simp only [Function.comp_apply, f, h1, dif_neg, not_false_eq_true, Option.elim_none]
        rw [(Finset.mem_insert.1 j.2).resolve_right h1]
    have := hmax J' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hins⟩)
    rw [hJ', Finset.card_insert_of_notMem hi] at this
    omega

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.isAlgebraic_adjoin_of_algebra_adjoin {kk κ : Type*} [Field kk] [Field κ] [Algebra kk κ] {S : Set κ} {y : κ}
    (h : IsAlgebraic (Algebra.adjoin kk S) y) : IsAlgebraic (IntermediateField.adjoin kk S) y := by
  have := IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin kk S) h
  exact this

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.isAlgebraic_adjoin_subset_of_isAlgebraic_adjoin_range {kk κ : Type*} [Field kk] [Field κ] [Algebra kk κ] {σ : Type} (x : σ → κ) (J₀ : Set κ)
    (hJ₀ : J₀ ⊆ Set.range x) (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin kk J₀) (x i)) (z : κ)
    (hz : IsAlgebraic (IntermediateField.adjoin kk (Set.range x)) z) :
    IsAlgebraic (IntermediateField.adjoin kk J₀) z := by
  set E₀ := IntermediateField.adjoin kk J₀ with hE₀
  set E := IntermediateField.adjoin kk (Set.range x) with hE
  have hle : E₀ ≤ E := IntermediateField.adjoin.mono kk _ _ hJ₀
  letI : Algebra E₀ E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower E₀ E κ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set E' := IntermediateField.adjoin E₀ (Set.range x) with hE'
  haveI : Algebra.IsAlgebraic E₀ E' :=
    IntermediateField.isAlgebraic_adjoin (fun _ ⟨i, hi⟩ => hi ▸ (halg i).isIntegral)
  have hEE' : E ≤ E'.restrictScalars kk := by
    rw [hE, IntermediateField.adjoin_le_iff]
    exact IntermediateField.subset_adjoin E₀ _
  haveI : Algebra.IsAlgebraic E₀ E := by
    refine ⟨fun y => ?_⟩
    have h1 : IsAlgebraic E₀ ((⟨y, hEE' y.2⟩ : E') : κ) :=
      (Algebra.IsAlgebraic.isAlgebraic (⟨y, hEE' y.2⟩ : E')).algebraMap
    exact (isAlgebraic_algebraMap_iff (algebraMap E κ).injective).1 h1
  exact IsAlgebraic.restrictScalars E₀ hz

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_generic_generators_ker_aeval {kk κ : Type*} [Field kk] [Field κ] [Algebra kk κ] {σ : Type} [Fintype σ] [DecidableEq σ]
    (x : σ → κ) (J : Finset σ) (hJ : AlgebraicIndependent kk (fun j : J => x j))
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin kk (Set.range (fun j : J => x j))) (x i)) :
    ∃ g : {i // i ∉ J} → MvPolynomial σ kk, (∀ i, MvPolynomial.aeval x (g i) = 0) ∧
      ∀ f, MvPolynomial.aeval x f = 0 → ∃ h, MvPolynomial.aeval x h ≠ 0 ∧ h * f ∈ Ideal.span (Set.range g) := by
  classical
  let eσ : {i // i ∉ J} ⊕ J ≃ σ := (Equiv.sumComm _ _).trans (Equiv.sumCompl (fun i => i ∈ J))
  let E : MvPolynomial σ kk ≃ₐ[kk] MvPolynomial {i // i ∉ J} (MvPolynomial J kk) :=
    (MvPolynomial.renameEquiv kk eσ.symm).trans (MvPolynomial.sumAlgEquiv kk _ _)
  have hsymm : ∀ y, E.symm y = MvPolynomial.rename eσ ((MvPolynomial.sumAlgEquiv kk _ _).symm y) := fun y => rfl
  have hEC : ∀ a : MvPolynomial J kk, E.symm (MvPolynomial.C a) = MvPolynomial.rename Subtype.val a := by
    intro a
    rw [hsymm]
    have hC : ∀ a : MvPolynomial J kk,
        MvPolynomial.sumAlgEquiv kk {i // i ∉ J} J (MvPolynomial.rename Sum.inr a) = MvPolynomial.C a := by
      intro a
      induction a using MvPolynomial.induction_on with
      | C r => simp [MvPolynomial.sumAlgEquiv_C_inl]
      | add p q hp hq => simp [hp, hq]
      | mul_X p j hp => simp [hp, MvPolynomial.sumAlgEquiv_X_inr]
    rw [show (MvPolynomial.sumAlgEquiv kk {i // i ∉ J} J).symm (MvPolynomial.C a) = MvPolynomial.rename Sum.inr a by
      rw [AlgEquiv.symm_apply_eq, hC], MvPolynomial.rename_rename]
    rfl
  have hEX : ∀ i : {i // i ∉ J}, E.symm (MvPolynomial.X i) = MvPolynomial.X (i : σ) := by
    intro i
    rw [hsymm, MvPolynomial.sumAlgEquiv_symm_X, MvPolynomial.rename_X]
    rfl
  let Ψ : MvPolynomial {i // i ∉ J} (MvPolynomial J kk) →+* κ :=
    (MvPolynomial.aeval x).toRingHom.comp E.symm.toRingHom
  have hΨ : ∀ y, Ψ y = MvPolynomial.aeval x (E.symm y) := fun _ => rfl
  set 𝔭 := RingHom.ker Ψ with h𝔭
  have hp : 𝔭.IsPrime := RingHom.ker_isPrime Ψ
  have hΨC : ∀ a, Ψ (MvPolynomial.C a) = MvPolynomial.aeval (fun j : J => x j) a := by
    intro a
    rw [hΨ, hEC, MvPolynomial.aeval_rename]
    rfl
  have hΨX : ∀ i : {i // i ∉ J}, Ψ (MvPolynomial.X i) = x i := by
    intro i
    rw [hΨ, hEX, MvPolynomial.aeval_X]
  obtain ⟨g', hg', hgen⟩ := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.hasGenericRelationGenerators {i // i ∉ J} (MvPolynomial J kk) 𝔭 hp (fun a ha => by
    rw [RingHom.mem_ker, hΨC] at ha
    exact (injective_iff_map_eq_zero _).1 hJ a ha) (fun i => by
    obtain ⟨P₀, hP₀, hz⟩ := halg i
    let ψ : Algebra.adjoin kk (Set.range (fun j : J => x j)) →+* MvPolynomial J kk := hJ.aevalEquiv.symm.toRingHom
    refine ⟨P₀.map ψ, (Polynomial.map_ne_zero_iff hJ.aevalEquiv.symm.injective).2 hP₀, ?_⟩
    rw [RingHom.mem_ker, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map, hΨX]
    convert hz using 1
    rw [Polynomial.aeval_def]
    congr 1
    refine RingHom.ext fun y => ?_
    simp only [RingHom.comp_apply, MvPolynomial.algebraMap_eq, hΨC, ψ]
    change MvPolynomial.aeval (fun j : J => x j) (hJ.aevalEquiv.symm y) = _
    rw [← hJ.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply])
  refine ⟨fun i => E.symm (g' i), fun i => (RingHom.mem_ker.1 (hg' i) : _), fun f hf => ?_⟩
  obtain ⟨k, hk, hkm⟩ := hgen (E f) (by rw [RingHom.mem_ker, hΨ, AlgEquiv.symm_apply_apply]; exact hf)
  refine ⟨E.symm k, fun h0 => hk (RingHom.mem_ker.2 h0), ?_⟩
  have := Ideal.mem_map_of_mem (E.symm : MvPolynomial {i // i ∉ J} (MvPolynomial J kk) →+* MvPolynomial σ kk) hkm
  rw [Ideal.map_span, map_mul] at this
  simp only [RingHom.coe_coe, AlgEquiv.symm_apply_apply] at this
  convert this using 2
  rw [← Set.range_comp]
  rfl

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_algebraicIndependent_generic_generators_ker_aeval {kk κ : Type*} [Field kk] [Field κ] [Algebra kk κ] {σ : Type} [Fintype σ] [DecidableEq σ]
    (x : σ → κ) :
    ∃ (J : Finset σ), AlgebraicIndependent kk (fun j : J => x j) ∧
      (∀ z : κ, IsAlgebraic (IntermediateField.adjoin kk (Set.range x)) z →
        IsAlgebraic (IntermediateField.adjoin kk (x '' J)) z) ∧
      ∃ g : {i // i ∉ J} → MvPolynomial σ kk, (∀ i, MvPolynomial.aeval x (g i) = 0) ∧
        ∀ f, MvPolynomial.aeval x f = 0 → ∃ h, MvPolynomial.aeval x h ≠ 0 ∧ h * f ∈ Ideal.span (Set.range g) := by
  obtain ⟨J, hJ, halg⟩ := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_maximal_algebraicIndependent_subfamily (kk := kk) x
  have hrange : Set.range (fun j : J => x j) = x '' J := by
    ext y; simp
  refine ⟨J, hJ, fun z hz => Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.isAlgebraic_adjoin_subset_of_isAlgebraic_adjoin_range x (x '' (J : Set σ)) (Set.image_subset_range _ _)
    (fun i => Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.isAlgebraic_adjoin_of_algebra_adjoin (halg i)) z hz, ?_⟩
  exact Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_generic_generators_ker_aeval x J hJ (fun i => by rw [hrange]; exact halg i)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
