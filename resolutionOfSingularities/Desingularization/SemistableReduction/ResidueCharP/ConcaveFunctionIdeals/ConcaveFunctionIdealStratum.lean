import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SemistableRefinement
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk]

theorem le_stratum (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) :
    R ≤ stratum g R := by
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem exists_mul_uniformizer_of_mem_groundConstantIdealOnBase {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {S : Subalgebra g.vE.integer K} {x : K}
    (hx : x ∈ groundConstantIdealOnBase g K S) : ∃ a ∈ S, x = a * algebraMap g.Eb K g.π := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨a, a.2, rfl⟩

theorem monomials_mono {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {R S : Subalgebra g.vE.integer K}
    (hRS : R ≤ S) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g K) R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g K) S := by
  rintro m ⟨hmR, hm0, hrad⟩
  have hπR : algebraMap g.Eb K g.π ∈ groundConstantIdealOnBase g K R :=
    Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨hπ, n, hn⟩ := hrad hπR
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hn
  refine ⟨hRS hmR, hm0, fun x hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := exists_mul_uniformizer_of_mem_groundConstantIdealOnBase hx
  refine ⟨S.mul_mem ha (hRS hπ), n, ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨⟨a, ha⟩ ^ n * ⟨b, hRS b.2⟩, ?_⟩
  rw [mul_pow, ← hb]
  simp [Subalgebra.smul_def, mul_assoc]

theorem levelMonomials_subset_stratum {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K) : levelMonomials L R ⊆ levelMonomials L (stratum g R) :=
  fun _ hm => ⟨monomials_mono (le_stratum g R) hm.1, hm.2⟩

theorem inclusion_uniformizerForm_eq_algebraMap {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) :
    L.incl L.uniformizerForm = algebraMap g.Eb K L.ϖ :=
  L.compat L.subfieldUniformizer

theorem exists_ground_uniformizer_eq_uniformizer_mul {g : RankOneBase kk} (L : DiscreteSubfield g) : ∃ y : g.Eb, g.vE y ≤ 1 ∧ g.π = L.ϖ * y := by
  obtain ⟨y, -, hy, e⟩ := L.unif g.π (L.le g.uniformizer_mem_discreteSubfield) g.π_lt
  exact ⟨y, hy, e⟩

theorem algebraMap_mem_of_valuation_le_one {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (S : Subalgebra g.vE.integer K)
    {x : g.Eb} (hx : g.vE x ≤ 1) : algebraMap g.Eb K x ∈ S :=
  S.algebraMap_mem (⟨x, hx⟩ : g.vE.integer)

theorem pow_mem_span_uniformizerForm_pow_of_mem {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (S : Subalgebra g.vE.integer K) {x : K} (hx : x ∈ groundConstantIdealOnBase g K S) (N : ℕ) :
    x ∈ S ∧ x ^ (N + 1) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {(L.incl L.uniformizerForm) ^ (N + 1)} := by
  obtain ⟨a, ha, rfl⟩ := exists_mul_uniformizer_of_mem_groundConstantIdealOnBase hx
  obtain ⟨y, hy, e⟩ := exists_ground_uniformizer_eq_uniformizer_mul L.toDiscreteSubfieldOver
  have hyS := algebraMap_mem_of_valuation_le_one S hy
  have hπS := algebraMap_mem_of_valuation_le_one S g.π_lt.le
  refine ⟨S.mul_mem ha hπS, Submodule.mem_span_singleton.2 ⟨⟨a, ha⟩ ^ (N + 1) * ⟨_, hyS⟩ ^ (N + 1), ?_⟩⟩
  rw [inclusion_uniformizerForm_eq_algebraMap, e, map_mul]
  simp only [Subalgebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_pow]
  ring

theorem uniformizerForm_pow_mem_levelMonomials {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (S : Subalgebra g.vE.integer K) (N : ℕ) : (L.incl L.uniformizerForm) ^ (N + 1) ∈ levelMonomials L S := by
  refine ⟨⟨S.pow_mem (by rw [inclusion_uniformizerForm_eq_algebraMap]; exact algebraMap_mem_of_valuation_le_one S L.lt.le) _, ?_, fun x hx => ?_⟩,
    ⟨L.uniformizerForm ^ (N + 1), map_pow _ _ _⟩⟩
  · rw [inclusion_uniformizerForm_eq_algebraMap]
    exact pow_ne_zero _ ((map_ne_zero _).2 L.ne)
  · exact ⟨(pow_mem_span_uniformizerForm_pow_of_mem L S hx N).1, N + 1, (pow_mem_span_uniformizerForm_pow_of_mem L S hx N).2⟩

theorem eval_pow_uniformizerForm_eq_nsmul_of_isStrataComplex (g : RankOneBase kk) {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂ : ∀ i, FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)}
    (hS : IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (i : Fin h) {R : Subalgebra g.vE.integer (K i)}
    (hR : R ∈ V i) (hV : IsVertical g R) (N : ℕ) :
    ev i (cellAt i R) (((L₂ i).incl (L₂ i).uniformizerForm) ^ (N + 1)) = (N + 1) • ℓ (cellAt i R) := by
  have h6 := hS.2.2.2.2.2.1 i R hR hV
  induction N with
  | zero => rw [zero_add, pow_one, one_smul, h6.2.2.2]
  | succ N ih =>
    rw [pow_succ, ((h6.1 _ (uniformizerForm_pow_mem_levelMonomials _ _ N) _ (by simpa using uniformizerForm_pow_mem_levelMonomials (L₂ i) (stratum g R) 0)).1), ih,
      ← h6.2.2.2]
    exact (succ_nsmul _ _).symm

theorem isCosupportedIn_of_isConcaveFunctionIdeal (g : RankOneBase kk) {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂₀ : DiscreteSubfield g} {L₂ : ∀ i, FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L₀ : DiscreteSubfield g} {L : ∀ i, FunctionFieldForm g (K i)} {k : ℕ} {𝔨 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)}
    (hL2 : ∀ i, (L₂ i).toDiscreteSubfieldOver = L₂₀) (hS : IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev)
    (hO : IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω) (hRam : IsRamifiedLevel L₂₀ L₂ c L₀ L)
    (hI : ∀ i, IsConcaveFunctionIdeal (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i) (𝔨 i)) (i : Fin h) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (V i) (𝔨 i) (groundConstantIdealOnBase g (K i)) := by
  intro R hR x hx
  by_cases hV : IsVertical g R
  · set M : ℕ := Finset.univ.sup (fun j => ((T j).biUnion id).sup (fun w => (ω j w + k).toNat)) with hMdef
    have hfm : ((L i).incl (L i).uniformizerForm ^ (M + 1)) ^ c = (L₂ i).incl (L₂ i).uniformizerForm ^ (M + 1) := by
      rw [inclusion_uniformizerForm_eq_algebraMap, inclusion_uniformizerForm_eq_algebraMap, ← pow_mul, mul_comm, pow_mul, ← map_pow]
      have e1 : (L i).ϖ = L₀.ϖ := by rw [← hRam.2.1 i]
      have e2 : (L₂ i).ϖ = L₂₀.ϖ := by rw [← hL2 i]
      rw [e1, e2, hRam.2.2.1]
    have hm0 : (L₂ i).incl (L₂ i).uniformizerForm ^ (M + 1) ≠ 0 := (uniformizerForm_pow_mem_levelMonomials (L₂ i) R M).1.2.1
    have hf : (L i).incl (L i).uniformizerForm ^ (M + 1) ∈ 𝔨 i R := by
      rw [((hI i) R hR).2 hV]
      refine Submodule.subset_span ⟨uniformizerForm_pow_mem_levelMonomials _ _ M, _, uniformizerForm_pow_mem_levelMonomials _ _ M, ?_, ?_⟩
      · rw [hfm, div_self hm0]
        exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
      · intro s hs w hw
        rw [eval_pow_uniformizerForm_eq_nsmul_of_isStrataComplex g hS i hR hV M, AddMonoidHom.nsmul_apply, nsmul_eq_mul, ((hO.2.1 _).2.1 s hs).2.1 w hw]
        have h1 : (ω (cellAt i R) w + k).toNat ≤ M :=
          le_trans (Finset.le_sup (f := fun w => (ω (cellAt i R) w + k).toNat)
            (Finset.mem_biUnion.2 ⟨s, hs, hw⟩))
            (Finset.le_sup (f := fun j => ((T j).biUnion id).sup (fun w => (ω j w + k).toNat))
              (Finset.mem_univ (cellAt i R)))
        have h2 : ω (cellAt i R) w + k ≤ (M : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast h1)
        have hc : (0 : ℤ) ≤ c := Int.natCast_nonneg c
        push_cast
        nlinarith
    obtain ⟨hxR, hxp⟩ := pow_mem_span_uniformizerForm_pow_of_mem (L i) R hx M
    exact ⟨hxR, M + 1, Submodule.span_mono (Set.singleton_subset_iff.2 hf) hxp⟩
  · have hxR := (pow_mem_span_uniformizerForm_pow_of_mem (L i) R hx 0).1
    refine ⟨hxR, 1, Submodule.subset_span ?_⟩
    rw [((hI i) R hR).1 hV, pow_one]
    exact hxR

end
end Desingularization.SemistableReduction.LevelIdeals
