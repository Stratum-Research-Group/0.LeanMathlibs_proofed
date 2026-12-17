import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.RamifiedLevelTriangulation
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk]

theorem le_stratum (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) :
    R ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R := by
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem exists_eq_mul_of_mem_uniformizerIdeal {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {S : Subalgebra g.vE.integer K} {x : K}
    (hx : x ∈ Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K S) : ∃ a ∈ S, x = a * algebraMap g.Eb K g.π := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨a, a.2, rfl⟩

theorem monomials_mono {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {R S : Subalgebra g.vE.integer K}
    (hRS : R ≤ S) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) S := by
  rintro m ⟨hmR, hm0, hrad⟩
  have hπR : algebraMap g.Eb K g.π ∈ Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R :=
    Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨hπ, n, hn⟩ := hrad hπR
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hn
  refine ⟨hRS hmR, hm0, fun x hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_mul_of_mem_uniformizerIdeal hx
  refine ⟨S.mul_mem ha (hRS hπ), n, ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨⟨a, ha⟩ ^ n * ⟨b, hRS b.2⟩, ?_⟩
  rw [mul_pow, ← hb]
  simp [Subalgebra.smul_def, mul_assoc]

theorem levelMonomials_subset_levelMonomials_stratum {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L R ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) :=
  fun _ hm => ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomials_mono (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_stratum g R) hm.1, hm.2⟩

theorem embedding_formUniformizer {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) :
    L.incl L.formUniformizer = algebraMap g.Eb K L.ϖ :=
  (L.base L.ϖ L.mem).choose_spec

theorem exists_uniformizer_eq_mul {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) : ∃ y : g.Eb, g.vE y ≤ 1 ∧ g.π = L.ϖ * y := by
  obtain ⟨y, -, hy, e⟩ := L.unif g.π (L.le g.π_mem) g.π_lt
  exact ⟨y, hy, e⟩

theorem algebraMap_mem_of_valuation_le_one {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (S : Subalgebra g.vE.integer K)
    {x : g.Eb} (hx : g.vE x ≤ 1) : algebraMap g.Eb K x ∈ S :=
  S.algebraMap_mem (⟨x, hx⟩ : g.vE.integer)

theorem pow_mem_span_formUniformizer_pow_of_mem {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (S : Subalgebra g.vE.integer K) {x : K} (hx : x ∈ Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K S) (N : ℕ) :
    x ∈ S ∧ x ^ (N + 1) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {(L.incl L.formUniformizer) ^ (N + 1)} := by
  obtain ⟨a, ha, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_mul_of_mem_uniformizerIdeal hx
  obtain ⟨y, hy, e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_uniformizer_eq_mul L.toDiscretelyValuedSubfield
  have hyS := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_of_valuation_le_one S hy
  have hπS := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_of_valuation_le_one S g.π_lt.le
  refine ⟨S.mul_mem ha hπS, Submodule.mem_span_singleton.2 ⟨⟨a, ha⟩ ^ (N + 1) * ⟨_, hyS⟩ ^ (N + 1), ?_⟩⟩
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_formUniformizer, e, map_mul]
  simp only [Subalgebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_pow]
  ring

theorem formUniformizer_pow_mem_levelMonomials {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (S : Subalgebra g.vE.integer K) (N : ℕ) : (L.incl L.formUniformizer) ^ (N + 1) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L S := by
  refine ⟨⟨S.pow_mem (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_formUniformizer]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_of_valuation_le_one S L.lt.le) _, ?_, fun x hx => ?_⟩,
    ⟨L.formUniformizer ^ (N + 1), map_pow _ _ _⟩⟩
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_formUniformizer]
    exact pow_ne_zero _ ((map_ne_zero _).2 L.ne)
  · exact ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pow_mem_span_formUniformizer_pow_of_mem L S hx N).1, N + 1, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pow_mem_span_formUniformizer_pow_of_mem L S hx N).2⟩

theorem eval_embedding_formUniformizer_pow (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)}
    (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (i : Fin h) {R : Subalgebra g.vE.integer (K i)}
    (hR : R ∈ V i) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (N : ℕ) :
    ev i (cellAt i R) (((L₂ i).incl (L₂ i).formUniformizer) ^ (N + 1)) = (N + 1) • ℓ (cellAt i R) := by
  have h6 := hS.2.2.2.2.2.1 i R hR hV
  induction N with
  | zero => rw [zero_add, pow_one, one_smul, h6.2.2.2]
  | succ N ih =>
    rw [pow_succ, ((h6.1 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_pow_mem_levelMonomials _ _ N) _ (by simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_pow_mem_levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) 0)).1), ih,
      ← h6.2.2.2]
    exact (succ_nsmul _ _).symm

theorem isCosupportedIn_of_isTriangulationIdeal (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g} {L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g} {L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {k : ℕ} {𝔨 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)}
    (hL2 : ∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀) (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev)
    (hO : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω) (hRam : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsRamifiedLevel L₂₀ L₂ c L₀ L)
    (hI : ∀ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsTriangulationIdeal (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i) (𝔨 i)) (i : Fin h) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (V i) (𝔨 i) (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) := by
  intro R hR x hx
  by_cases hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
  · set M : ℕ := Finset.univ.sup (fun j => ((T j).biUnion id).sup (fun w => (ω j w + k).toNat)) with hMdef
    have hfm : ((L i).incl (L i).formUniformizer ^ (M + 1)) ^ c = (L₂ i).incl (L₂ i).formUniformizer ^ (M + 1) := by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_formUniformizer, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_formUniformizer, ← pow_mul, mul_comm, pow_mul, ← map_pow]
      have e1 : (L i).ϖ = L₀.ϖ := by rw [← hRam.2.1 i]
      have e2 : (L₂ i).ϖ = L₂₀.ϖ := by rw [← hL2 i]
      rw [e1, e2, hRam.2.2.1]
    have hm0 : (L₂ i).incl (L₂ i).formUniformizer ^ (M + 1) ≠ 0 := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_pow_mem_levelMonomials (L₂ i) R M).1.2.1
    have hf : (L i).incl (L i).formUniformizer ^ (M + 1) ∈ 𝔨 i R := by
      rw [((hI i) R hR).2 hV]
      refine Submodule.subset_span ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_pow_mem_levelMonomials _ _ M, _, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_pow_mem_levelMonomials _ _ M, ?_, ?_⟩
      · rw [hfm, div_self hm0]
        exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
      · intro s hs w hw
        rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eval_embedding_formUniformizer_pow g hS i hR hV M, AddMonoidHom.nsmul_apply, nsmul_eq_mul, ((hO.2.1 _).2.1 s hs).2.1 w hw]
        have h1 : (ω (cellAt i R) w + k).toNat ≤ M :=
          le_trans (Finset.le_sup (f := fun w => (ω (cellAt i R) w + k).toNat)
            (Finset.mem_biUnion.2 ⟨s, hs, hw⟩))
            (Finset.le_sup (f := fun j => ((T j).biUnion id).sup (fun w => (ω j w + k).toNat))
              (Finset.mem_univ (cellAt i R)))
        have h2 : ω (cellAt i R) w + k ≤ (M : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast h1)
        have hc : (0 : ℤ) ≤ c := Int.natCast_nonneg c
        push_cast
        nlinarith
    obtain ⟨hxR, hxp⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pow_mem_span_formUniformizer_pow_of_mem (L i) R hx M
    exact ⟨hxR, M + 1, Submodule.span_mono (Set.singleton_subset_iff.2 hf) hxp⟩
  · have hxR := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pow_mem_span_formUniformizer_pow_of_mem (L i) R hx 0).1
    refine ⟨hxR, 1, Submodule.subset_span ?_⟩
    rw [((hI i) R hR).1 hV, pow_one]
    exact hxR

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
