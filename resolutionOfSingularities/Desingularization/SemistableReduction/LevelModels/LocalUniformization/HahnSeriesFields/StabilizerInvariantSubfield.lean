import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditivePolynomialOreCondition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicMatroidClosureField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConnectedSubgroupLattice

open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u v

section
variable {κ : Type*} [Field κ]

theorem EuclideanComposition.le_span_invariant_of_stable {V J Γ : Type*} [AddCommGroup V] [Module κ V] (co : J → V →ₗ[κ] κ)
    (hinj : ∀ w, (∀ j, co j w = 0) → w = 0) (hfin : ∀ w, {j | co j w ≠ 0}.Finite)
    (s : Γ → κ →+* κ) (t : Γ → V → V) (hco : ∀ g w j, co j (t g w) = s g (co j w))
    (N : Submodule κ V) (hN : ∀ g, ∀ w ∈ N, t g w ∈ N) :
    N ≤ Submodule.span κ {w | w ∈ N ∧ ∀ g j, s g (co j w) = co j w} := by
  have key : ∀ n : ℕ, ∀ w ∈ N, {j | co j w ≠ 0}.ncard = n → w ≠ 0 → ∃ u ∈ N, ∃ j, co j u = 1 ∧
      {j | co j u ≠ 0} ⊆ {j | co j w ≠ 0} ∧ ∀ g j, s g (co j u) = co j u := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro w hw hn w0
    obtain ⟨j, hj⟩ : ∃ j, co j w ≠ 0 := by
      by_contra h; push Not at h; exact w0 (hinj w h)
    have h1 : co j ((co j w)⁻¹ • w) = 1 := by simp [hj]
    have h2 : {k | co k ((co j w)⁻¹ • w) ≠ 0} ⊆ {j | co j w ≠ 0} := fun k hk h => hk (by simp [h])
    have hu := N.smul_mem (co j w)⁻¹ hw
    generalize (co j w)⁻¹ • w = u at h1 h2 hu
    by_cases hf : ∀ g j, s g (co j u) = co j u
    · exact ⟨u, hu, j, h1, h2, hf⟩
    push Not at hf
    obtain ⟨g, k, hk⟩ := hf
    have h3 : {k | co k (t g u - u) ≠ 0} ⊆ {j | co j w ≠ 0} := fun k hk =>
      h2 fun h => hk (by simp [hco, h])
    have h4 : {k | co k (t g u - u) ≠ 0} ⊂ {j | co j w ≠ 0} :=
      (ssubset_iff_of_subset h3).2 ⟨j, hj, by simp [hco, h1]⟩
    obtain ⟨u', a, i, b, c, d⟩ := ih _ (hn ▸ ncard_lt_ncard h4 (hfin w)) _
      (N.sub_mem (hN g u hu) hu) rfl (fun h => hk (by
        have := congrArg (co k) h
        simpa [hco, sub_eq_zero] using this))
    exact ⟨u', a, i, b, c.trans h3, d⟩
  intro w hw
  generalize hn : {j | co j w ≠ 0}.ncard = n
  induction n using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  by_cases w0 : w = 0
  · rw [w0]; exact zero_mem _
  obtain ⟨u, hu, j, h1, h2, h3⟩ := key _ w hw rfl w0
  have h4 : {k | co k (w - co j w • u) ≠ 0} ⊂ {j | co j w ≠ 0} := by
    refine (ssubset_iff_of_subset ?_).2 ⟨j, h2 (by simp [h1]), by simp [h1]⟩
    intro k hk h
    refine hk ?_
    have : co k u = 0 := by by_contra h'; exact h2 h' h
    simp [h, this]
  have := ih _ (hn ▸ ncard_lt_ncard h4 (hfin w)) (N.sub_mem hw (N.smul_mem (co j w) hu)) rfl
  have := add_mem this (Submodule.smul_mem _ (co j w) (Submodule.subset_span ⟨hu, h3⟩))
  simpa using this

end

section
variable (L : Type u) {κ : Type v} [Field L] [Field κ] [Algebra L κ]

noncomputable def stabilizerInvariantField (S : Set κ) : IntermediateField L κ :=
  IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ) S)

variable {L} {S : Set κ} {x : κ}

lemma mem_stabilizerInvariantField_iff : x ∈ stabilizerInvariantField L S ↔ ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, σ x = x :=
  IntermediateField.mem_fixedField_iff _ _

lemma subset_stabilizerInvariantField : S ⊆ stabilizerInvariantField L S := fun _ hx => mem_stabilizerInvariantField_iff.2 fun _ hσ => mem_fixingSubgroup_iff.1 hσ _ hx

lemma stabilizerInvariantField_mono {S' : Set κ} (h : S ⊆ S') : stabilizerInvariantField L S ≤ stabilizerInvariantField L S' :=
  fun _ hx => mem_stabilizerInvariantField_iff.2 fun σ hσ => mem_stabilizerInvariantField_iff.1 hx σ (mem_fixingSubgroup_of_subset hσ h)

lemma adjoin_le_stabilizerInvariantField : IntermediateField.adjoin L S ≤ stabilizerInvariantField L S :=
  IntermediateField.adjoin_le_iff.2 subset_stabilizerInvariantField

lemma mem_fixingSubgroup_stabilizerInvariantField_iff {σ : κ ≃ₐ[L] κ} :
    σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) (stabilizerInvariantField L S : Set κ) ↔ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S :=
  ⟨fun h => mem_fixingSubgroup_of_subset h subset_stabilizerInvariantField, fun h => mem_fixingSubgroup_iff.2 fun _ ha => mem_stabilizerInvariantField_iff.1 ha σ h⟩

lemma mem_stabilizerInvariantField_of_pow_mem (p : ℕ) [Fact p.Prime] [CharP κ p] (x : κ) (h : x ^ p ∈ stabilizerInvariantField L S) : x ∈ stabilizerInvariantField L S :=
  mem_stabilizerInvariantField_iff.2 fun σ hσ => frobenius_inj κ p (by
    rw [frobenius_def, frobenius_def, ← map_pow]; exact mem_stabilizerInvariantField_iff.1 h σ hσ)

lemma restrictScalars_mem_fixingSubgroup {K : IntermediateField L κ} (τ : κ ≃ₐ[K] κ) (h : S ⊆ K) :
    τ.restrictScalars L ∈ fixingSubgroup (κ ≃ₐ[L] κ) S :=
  mem_fixingSubgroup_iff.2 fun a ha => τ.commutes (⟨a, h ha⟩ : K)

lemma exists_mem_fixingSubgroup_apply_eq_of_algebraicIndependent [IsAlgClosed κ] {K : IntermediateField L κ} {ι : Type} [Finite ι]
    {x y : ι → κ} (hx : AlgebraicIndependent K x) (hy : AlgebraicIndependent K y) :
    ∃ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) (K : Set κ), ∀ i, σ (x i) = y i := by
  obtain ⟨τ, hτ⟩ := AlgebraicMatroid.exists_algEquiv_comp_eq_of_injective (K := K) (R := MvPolynomial ι K) (κ := κ)
    (by rw [MvPolynomial.trdeg_of_isDomain]; simp)
    (MvPolynomial.aeval x) (MvPolynomial.aeval y) hx hy
  exact ⟨_, restrictScalars_mem_fixingSubgroup τ subset_rfl, fun i => by simpa using hτ (MvPolynomial.X i)⟩

lemma algebraicIndependent_add_algebraMap {K : Type*} [Field K] [Algebra K κ] {ι : Type*} {x : ι → κ}
    (hx : AlgebraicIndependent K x) (z : ι → K) :
    AlgebraicIndependent K fun i => x i + algebraMap K κ (z i) := by
  have e : (MvPolynomial.aeval fun i => x i + algebraMap K κ (z i) : MvPolynomial ι K →ₐ[K] κ) =
      (MvPolynomial.aeval x).comp
        (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (z i)) := by
    ext i; simp
  have e' : (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (z i) :
      MvPolynomial ι K →ₐ[K] MvPolynomial ι K).comp
        (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (z i)) = AlgHom.id _ _ := by
    ext i : 1; simp
  rw [AlgebraicIndependent, e]
  rw [AlgHom.coe_comp]
  exact Function.Injective.comp hx (Function.HasLeftInverse.injective
    ⟨_, fun P => (AlgHom.comp_apply _ _ P).symm.trans (DFunLike.congr_fun e' P)⟩)

lemma exists_mem_fixingSubgroup_apply_eq_add_of_algebraicIndependent [IsAlgClosed κ] {K : IntermediateField L κ} {ι : Type} [Finite ι]
    {x z : ι → κ} (hx : AlgebraicIndependent K x) (hz : ∀ i, z i ∈ K) :
    ∃ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) (K : Set κ), ∀ i, σ (x i) = x i + z i :=
  exists_mem_fixingSubgroup_apply_eq_of_algebraicIndependent hx (algebraicIndependent_add_algebraMap hx fun i => ⟨z i, hz i⟩)

lemma exists_mem_fixingSubgroup_apply_eq_add_of_transcendental [IsAlgClosed κ] {K : IntermediateField L κ} {x z : κ}
    (hx : Transcendental K x) (hz : z ∈ K) :
    ∃ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) (K : Set κ), σ x = x + z := by
  obtain ⟨σ, h, e⟩ := exists_mem_fixingSubgroup_apply_eq_add_of_algebraicIndependent (ι := Unit) (x := fun _ => x) (z := fun _ => z)
    (algebraicIndependent_unique_type_iff.2 hx) fun _ => hz
  exact ⟨σ, h, e ()⟩

theorem mem_stabilizerInvariantField_iff_pow_mem_adjoin [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p] :
    x ∈ stabilizerInvariantField L S ↔ ∃ j : ℕ, x ^ p ^ j ∈ IntermediateField.adjoin L S := by
  constructor
  · intro hx
    set K := IntermediateField.adjoin L S
    have hS : S ⊆ K := IntermediateField.subset_adjoin L S
    have ha : IsAlgebraic K x := by
      by_contra h
      obtain ⟨σ, hσ, e⟩ := exists_mem_fixingSubgroup_apply_eq_add_of_transcendental h (one_mem K)
      rw [mem_stabilizerInvariantField_iff.1 hx σ (mem_fixingSubgroup_of_subset hσ hS)] at e
      simp at e
    have hi := ha.isIntegral
    have hr : ∀ y ∈ (minpoly K x).aroots κ, y = x := by
      intro y hy
      have hy' := (mem_aroots'.1 hy).2
      have : Fact (Irreducible (minpoly K x)) := ⟨minpoly.irreducible hi⟩
      have : Module.Finite K (AdjoinRoot (minpoly K x)) :=
        (AdjoinRoot.powerBasis (minpoly.ne_zero hi)).finite
      obtain ⟨τ, hτ⟩ := AlgebraicMatroid.exists_algEquiv_comp_eq_of_injective (K := K) (R := AdjoinRoot (minpoly K x)) (κ := κ)
        (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos)
        (AdjoinRoot.liftAlgHom _ (Algebra.ofId K κ) x (minpoly.aeval K x))
        (AdjoinRoot.liftAlgHom _ (Algebra.ofId K κ) y hy')
        (RingHom.injective _) (RingHom.injective _)
      have h1 := hτ (AdjoinRoot.root _)
      erw [AdjoinRoot.liftAlgHom_root, AdjoinRoot.liftAlgHom_root] at h1
      exact h1.symm.trans (mem_stabilizerInvariantField_iff.1 hx _ (restrictScalars_mem_fixingSubgroup τ hS))
    have : CharP K p := (algebraMap K κ).charP (algebraMap K κ).injective p
    have h1 : (minpoly K x).natSepDegree = 1 := by
      classical
      rw [natSepDegree_eq_of_isAlgClosed κ, Finset.card_eq_one]
      refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy => hr y (by simpa using hy)⟩⟩
      simp [minpoly.ne_zero hi, minpoly.aeval]
    obtain ⟨j, y, hy⟩ := (minpoly.natSepDegree_eq_one_iff_pow_mem p).1 h1
    exact ⟨j, hy ▸ y.2⟩
  · rintro ⟨j, hj⟩
    replace hj := adjoin_le_stabilizerInvariantField hj
    induction j with
    | zero => simpa using hj
    | succ j ih => exact ih (mem_stabilizerInvariantField_of_pow_mem p _ (by rwa [← pow_mul, ← pow_succ]))

lemma transcendental_matroidClosureField (h : x ∉ (AlgebraicIndependent.matroid L κ).closure S) :
    Transcendental (AlgebraicMatroid.matroidClosureField L S) x := fun ha => h (by
  have := (AlgebraicMatroid.closure_matroidClosureField (κ₀ := L) S ∅).subset (AlgebraicMatroid.mem_closure_iff_isAlgebraic_adjoin.2
    (ha.extendScalars fun a b h => (algebraMap _ κ).injective (congrArg Subtype.val h)))
  simpa using this)

theorem stabilizerInvariantField_subset_closure [IsAlgClosed κ] :
    (stabilizerInvariantField L S : Set κ) ⊆ (AlgebraicIndependent.matroid L κ).closure S := by
  intro x hx
  by_contra h
  obtain ⟨σ, hσ, e⟩ := exists_mem_fixingSubgroup_apply_eq_add_of_transcendental (transcendental_matroidClosureField h) (one_mem _)
  rw [mem_stabilizerInvariantField_iff.1 hx σ (mem_fixingSubgroup_of_subset hσ (by
    rw [AlgebraicMatroid.coe_matroidClosureField]; exact subset_closure_of_subset rfl subset_rfl))] at e
  simp at e

theorem coe_stabilizerInvariantField_of_isFiniteRankFlat [IsAlgClosed κ] {B : Set κ} (hB : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B) :
    (stabilizerInvariantField L B : Set κ) = B :=
  subset_antisymm (stabilizerInvariantField_subset_closure.trans hB.closure_eq.subset) subset_stabilizerInvariantField

theorem eq_span_coeffsMem_stabilizerInvariantField {ι : Type*} [Finite ι] (S : Set κ) (N : Submodule κ (ι → κ[X]))
    (hN : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ χ ∈ N,
      (fun i => (χ i).map (σ : κ →+* κ)) ∈ N) :
    N = Submodule.span κ {χ | χ ∈ N ∧ ∀ i, CoeffsMem (stabilizerInvariantField L S : Set κ) (χ i)} := by
  refine le_antisymm ?_ (Submodule.span_le.2 fun _ h => h.1)
  refine (EuclideanComposition.le_span_invariant_of_stable (J := ι × ℕ) (Γ := fixingSubgroup (κ ≃ₐ[L] κ) S)
    (fun j => (lcoeff κ j.2).comp (LinearMap.proj (φ := fun _ : ι => κ[X]) j.1)) ?_ ?_ (fun σ => (σ.1 : κ →+* κ))
    (fun σ χ i => (χ i).map (σ.1 : κ →+* κ)) ?_ N fun σ => hN σ.1 σ.2).trans
    (Submodule.span_mono fun χ h => ⟨h.1, fun i k => mem_stabilizerInvariantField_iff.2 fun σ hσ => by simpa using h.2 ⟨σ, hσ⟩ (i, k)⟩)
  · intro w h; ext i k; exact h (i, k)
  · intro w
    refine (finite_iUnion fun i => ((w i).support.finite_toSet.image (Prod.mk i))).subset ?_
    rintro ⟨i, k⟩ h
    exact mem_iUnion.2 ⟨i, k, by simpa using h, rfl⟩
  · intro g w j; simp

theorem exists_ne_zero_coeffsMem_stabilizerInvariantField {ι : Type*} [Finite ι] (S : Set κ) (N : Submodule κ (ι → κ[X]))
    (hN : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ χ ∈ N,
      (fun i => (χ i).map (σ : κ →+* κ)) ∈ N) (h0 : N ≠ ⊥) :
    ∃ χ ∈ N, χ ≠ 0 ∧ ∀ i, CoeffsMem (stabilizerInvariantField L S : Set κ) (χ i) := by
  by_contra h
  refine h0 ((eq_span_coeffsMem_stabilizerInvariantField S N hN).trans (Submodule.span_eq_bot.2 fun χ hχ => ?_))
  by_contra h'
  exact h ⟨χ, hχ.1, h', hχ.2⟩

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
