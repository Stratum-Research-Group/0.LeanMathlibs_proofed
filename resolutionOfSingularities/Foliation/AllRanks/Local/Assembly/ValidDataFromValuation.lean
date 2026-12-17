import Foliation.AllRanks.Local.Assembly.ValidDataExist

namespace Foliation.AllRanks.Local.Assembly

open Statement.RationalCharts Curves.Local.Derivations Polynomial

universe u

theorem exists_valid_of_isCompletedAlgClosureSetup {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (t : Ω)
    (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hS : IsCompletedAlgClosureSetup (IntermediateField.adjoin k {t})) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (D : UniformizationData k Ω E) (n ρ : ℕ), D.IsValid n ρ ∧ D.StandingConventions ∧ D.F = ⊤ := by
  classical
  haveI := hS.isAlgClosed
  set K' := IntermediateField.adjoin k {t} with hK'
  let E := relAlgClosure K'
  haveI : IsAlgClosed E := (algebraicClosure.isAlgClosure K' Ω).isAlgClosed
  have htK : t ∈ K' := IntermediateField.subset_adjoin k _ rfl
  let tE : E := ⟨t, le_relAlgClosure K' htK⟩
  let v : E →ₐ[k] Ω := E.val
  have hv : Function.Injective v := Subtype.val_injective
  let K := IntermediateField.adjoin k {tE}
  let A := Algebra.adjoin k {tE}
  have hKm : K.map v = K' := by rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  have hk1 : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hS.norm_algebraMap_eq_one c hc).le
  have hA1 : ∀ z ∈ Algebra.adjoin k {t}, ‖z‖ ≤ 1 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx => rw [hx]; exact ht.le
    | algebraMap c => exact hk1 c
    | add x y _ _ h1 h2 => exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le h1 h2)
    | mul x y _ _ h1 h2 => rw [norm_mul]; exact mul_le_one₀ h1 (norm_nonneg _) h2
  have htr : Transcendental k t := by
    intro halg
    have hinv : t⁻¹ ∈ Algebra.adjoin k {t} :=
      (Algebra.adjoin k {t}).inv_mem_of_algebraic (x := ⟨t, Algebra.self_mem_adjoin_singleton k t⟩) halg
    have := hA1 _ hinv
    rw [norm_inv, inv_le_one₀ (norm_pos_iff.2 ht0)] at this
    exact absurd ht (not_lt.2 this)
  have htrE : Transcendental k tE := fun h => htr (h.algHom v)
  haveI : Algebra.IsAlgebraic K E := ⟨fun z => by
    obtain ⟨p, hp0, hp⟩ := (mem_algebraicClosure_iff.1 (show (z : Ω) ∈ algebraicClosure K' Ω from z.2) : IsAlgebraic K' (z : Ω))
    let e : K ≃ₐ[k] K' := (IntermediateField.equivMap K v).trans (IntermediateField.equivOfEq hKm)
    refine ⟨p.map e.symm.toRingEquiv.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).2 hp0, hv ?_⟩
    rw [_root_.map_zero, aeval_def, eval₂_map, ← hp, aeval_def]
    refine (hom_eval₂ p _ v.toRingHom z).trans (congrArg₂ (fun f x => eval₂ f x p) (RingHom.ext fun c => ?_) rfl)
    obtain ⟨c, rfl⟩ := e.surjective c
    show v ((e.symm (e c) : K) : E) = ((e c : K') : Ω)
    rw [e.symm_apply_apply]; rfl⟩
  have hAK : (A : Set E) ⊆ K := IntermediateField.algebra_adjoin_le_adjoin k _
  have hfr : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b := by
    have : K ≤ Slicing.fractionIntermediateField A := IntermediateField.adjoin_le_iff.2 fun z hz =>
      ⟨z, Algebra.subset_adjoin hz, 1, one_mem _, one_ne_zero, by simp⟩
    exact fun x hx => this hx
  have hfg : A.FG := ⟨{tE}, by simp [A]⟩
  have hno : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv (algEquivOfTranscendental k tE htrE).toRingEquiv
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Algebra.trdeg k K = n := by
    haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
    letI : Algebra A K := (Subalgebra.inclusion (show A ≤ K.toSubalgebra from hAK)).toRingHom.toAlgebra
    haveI : IsScalarTower k A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2 (Subalgebra.inclusion_injective _)
    haveI : Algebra.IsAlgebraic A K := ⟨fun x => by
      obtain ⟨a, ha, b, hb, hb0, e⟩ := hfr x x.2
      refine ⟨C ⟨b, hb⟩ * X - C ⟨a, ha⟩, fun h => hb0 ?_, Subtype.ext ?_⟩
      · simpa using congrArg (fun p : A[X] => ((p.coeff 1 : A) : E)) h
      · simp only [_root_.map_sub, _root_.map_mul, aeval_C, aeval_X]
        show b * (x : E) - a = 0
        rw [e, mul_div_cancel₀ _ hb0, sub_self]⟩
    haveI : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).2 (algebraMap k A).injective
    have h1 := trdeg_add_eq k A (A := K)
    rw [trdeg_eq_zero (R := A) (A := K), add_zero] at h1
    exact Cardinal.lt_aleph0.1 (h1 ▸ trdeg_lt_aleph0_of_finiteType (R := k) (S := A))
  let ρ : A →ₐ[k] Ω := v.comp A.val
  have hρA : ∀ a : A, ρ a ∈ Algebra.adjoin k {t} := fun a => by
    have : A.map v = Algebra.adjoin k {t} := by rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
    exact this ▸ Subalgebra.mem_map.2 ⟨a, a.2, rfl⟩
  let g : A := ⟨tE, Algebra.self_mem_adjoin_singleton k tE⟩
  have hKT : IntermediateField.adjoin k (Set.range ρ) = K' := le_antisymm
    (IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨a, rfl⟩; exact IntermediateField.algebra_adjoin_le_adjoin k _ (hρA a)))
    (IntermediateField.adjoin_le_iff.2 (by rintro _ rfl; exact IntermediateField.subset_adjoin k _ ⟨g, rfl⟩))
  obtain ⟨h1, h2⟩ := isValid_trivialBoundaryData K ⟨{tE}, by simp [K]⟩ hn ⊤ (fun _ _ _ _ => trivial) A hAK hfg hfr hno ρ
    (hv.comp Subtype.val_injective) (fun a => hA1 _ (hρA a)) (hKT ▸ hS) g
    (fun h => ht0 (congrArg (fun z : A => ((z : E) : Ω)) h)) ht
  exact ⟨E, inferInstance, inferInstance, _, n, _, h1, h2, rfl⟩

theorem exists_valid_of_addValuation {k H : Type} [Field k] [CharZero k] [Field H] [Algebra k H] (ν0 : AddValuation H (WithTop ℝ))
    (s : H) (hs : ν0 s = ((1 : ℝ) : WithTop ℝ)) (htriv : ∀ c : k, c ≠ 0 → ν0 (algebraMap k H c) = ((0 : ℝ) : WithTop ℝ)) :
    ∃ (Ω : Type) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : Algebra k Ω) (E : Type)
    (_ : Field E) (_ : Algebra k E) (D : UniformizationData k Ω E) (n ρ : ℕ), D.IsValid n ρ ∧ D.StandingConventions ∧ D.F = ⊤ := by
  classical
  let K := IntermediateField.adjoin k {s}
  let ν : AddValuation K (WithTop ℝ) := ν0.comap K.val.toRingHom
  let sK : K := ⟨s, IntermediateField.subset_adjoin k _ rfl⟩
  have hνs : ν sK = ((1 : ℝ) : WithTop ℝ) := hs
  have hs0 : sK ≠ 0 := fun h => by rw [h, AddValuation.map_zero] at hνs; exact WithTop.top_ne_coe hνs
  have hnt : ∃ f : K, f ≠ 0 ∧ ν f ≠ 0 := ⟨sK, hs0, by rw [hνs]; simp⟩
  haveI : Fact (∃ f : K, f ≠ 0 ∧ ν f ≠ 0) := ⟨hnt⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI : Algebra k (CompletedAlgClosure ν) := RingHom.toAlgebra ((toCompletedAlgClosure ν).comp (algebraMap k K))
  let ι : K →ₐ[k] CompletedAlgClosure ν := { toCompletedAlgClosure ν with commutes' := fun _ => rfl }
  have hnorm : ∀ a : K, ‖ι a‖ = expNegWithTop (ν a) := fun a => norm_toCompletedAlgClosure ν a
  have ht : ‖ι sK‖ < 1 := by rw [hnorm, hνs, expNegWithTop_coe]; exact Real.exp_lt_one_iff.2 (by norm_num)
  have ht0 : ι sK ≠ 0 := (_root_.map_ne_zero_iff _ ι.toRingHom.injective).2 hs0
  have hrange : ι.fieldRange = IntermediateField.adjoin k {ι sK} := by
    have htop : IntermediateField.adjoin k {sK} = ⊤ := by
      apply IntermediateField.map_injective K.val
      rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
      rfl
    rw [AlgHom.fieldRange_eq_map, ← htop, IntermediateField.adjoin_map, Set.image_singleton]
  have hmem : ∀ a : K, ι a ∈ IntermediateField.adjoin k {ι sK} := fun a => hrange ▸ AlgHom.mem_fieldRange.mpr ⟨a, rfl⟩
  have hS : IsCompletedAlgClosureSetup (IntermediateField.adjoin k {ι sK}) := by
    refine ⟨⟨{ι sK}, by simp⟩, fun c hc => ?_, ⟨ι sK, hmem _, ht0, ht.ne⟩, inferInstance, inferInstance, ?_⟩
    · show ‖ι (algebraMap k K c)‖ = 1
      have : ν (algebraMap k K c) = ((0 : ℝ) : WithTop ℝ) := htriv c hc
      rw [hnorm, this, expNegWithTop_coe, neg_zero, Real.exp_zero]
    · refine (denseRange_algClosureInValuationCompletion ν).mono ?_
      rintro _ ⟨e, rfl⟩
      obtain ⟨p, hp0, hp⟩ := exists_polynomial_of_algClosureInValuationCompletion ν e
      rw [SetLike.mem_coe, mem_relAlgClosure_iff_isAlgebraic]
      let φ : WithValuationNorm ν →+* IntermediateField.adjoin k {ι sK} := ((toCompletedAlgClosure ν).codRestrict _ hmem : K →+* _)
      refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hp
  obtain ⟨E, i1, i2, D, n, ρ, h⟩ := exists_valid_of_isCompletedAlgClosureSetup (ι sK) ht0 ht hS
  exact ⟨CompletedAlgClosure ν, inferInstance, inferInstance, inferInstance, E, i1, i2, D, n, ρ, h⟩

theorem exists_validData (k : Type) [Field k] [CharZero k] : ∃ (Ω : Type) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : Algebra k Ω) (E : Type)
    (_ : Field E) (_ : Algebra k E) (D : UniformizationData k Ω E) (n ρ : ℕ), D.IsValid n ρ ∧ D.StandingConventions ∧ D.F = ⊤ :=
  @exists_valid_of_addValuation k (HahnSeries ℝ k) _ _ _ (HahnSeries.C : k →+* HahnSeries ℝ k).toAlgebra (HahnSeries.addVal ℝ k)
    (HahnSeries.single 1 1) (HahnSeries.addVal_apply.trans (HahnSeries.orderTop_single one_ne_zero))
    fun _ hc => HahnSeries.addVal_apply.trans (HahnSeries.orderTop_single hc)

end Foliation.AllRanks.Local.Assembly
