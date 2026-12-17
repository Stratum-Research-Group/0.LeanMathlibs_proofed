import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.TorusFamilies.LogRegularComap
import Desingularization.LogResolution.TorusFamilies.WeightZeroRatio
import Desingularization.LogResolution.TorusFamilies.NormalizationAdjoinComap
open scoped BigOperators Pointwise

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers Desingularization.LogResolution.Torification Desingularization.LogResolution.Torification.TorificationPreservesGood Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

universe u

theorem gradedLocalChart_of_localizationAxioms (k : Type u) [Field k] (hb : LocalizationAxioms k) : GradedLocalChart k := by
  intro K K' _ _ _ _ i μ E M c ht _ hM hE hinv hu
  have hμ : μ ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have hc := LaurentEvaluation.ne_zero_of_isUnitIn_pow_mul hu
  obtain ⟨H, hH, hHE⟩ := LaurentEvaluation.exists_finset_weighted_adjoin_eq i μ hμ hinv hE.1
  choose η d hh using fun t : H => (hH t.1 t.2).2
  have hE' : Algebra.adjoin k (Set.range (fun t : H => (t : K'))) = E := by
    have : Set.range (fun t : H => (t : K')) = (H : Set K') := by ext x; simp
    rw [this, hHE]
  refine ⟨⟨LaurentEvaluation.fg_comap i μ hμ ht hh hE' hM hu, LaurentEvaluation.exists_mem_comap_eq_div_of_isAffineChart i μ ht hE hinv hM hu, fun x hx => ?_⟩,
    fun l => LaurentEvaluation.exists_finite_spanIn_weight_eq hb i μ hμ ht hinv hh hE' hM hu l,
    fun R' hR => LaurentEvaluation.comap_mem_spec_comap hb i μ ht hinv hM hu hR, fun C => LaurentEvaluation.comap_normalization_adjoin_eq_normalization i μ hμ ht hM hc C⟩
  show i x ∈ E
  apply hE.2.2
  let ψ : E.comap i →ₐ[k] E := (i.comp (E.comap i).val).codRestrict E (fun a => a.2)
  exact hx.map_of_comp_eq ψ.toRingHom i.toRingHom (by ext; rfl)

theorem finrank_exponentLattice (r c : ℕ) : @Module.finrank ℤ (ExponentLattice r c) _ _ (AddCommGroup.toIntModule _) = r + c + 1 := by
  have e : (AddCommGroup.toIntModule (ExponentLattice r c)) = Prod.instModule := Subsingleton.elim _ _
  rw [e, Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
    Module.finrank_self]
  ring

theorem finrank_ker_of_apply_eq_one {r c : ℕ} (wt : ExponentLattice r c →+ ℤ) (m₁ : ExponentLattice r c) (h1 : wt m₁ = 1) :
    @Module.finrank ℤ wt.ker _ _ (AddCommGroup.toIntModule _) = r + c := by
  have hsurj : Function.Surjective wt.toIntLinearMap := fun n => ⟨n • m₁, by
    show wt (n • m₁) = n
    rw [map_zsmul, h1, smul_eq_mul, mul_one]⟩
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker wt.toIntLinearMap)
  have e1 : Module.finrank ℤ (ExponentLattice r c ⧸ LinearMap.ker wt.toIntLinearMap) = 1 := by
    rw [(wt.toIntLinearMap.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_self]
  let a : (LinearMap.ker wt.toIntLinearMap) ≃+ wt.ker :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have e3 : Module.finrank ℤ (LinearMap.ker wt.toIntLinearMap) =
      @Module.finrank ℤ wt.ker _ _ (AddCommGroup.toIntModule _) := a.toIntLinearEquiv.finrank_eq
  have e2 := finrank_exponentLattice r c
  have e4 : (AddCommGroup.toIntModule (ExponentLattice r c)) = Prod.instModule := Subsingleton.elim _ _
  rw [e4] at e2
  omega

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem ringExpChar_eq_of_charP (p : ℕ) [Fact p.Prime] (L : Type u) [Field L] [CharP L p] : ringExpChar L = p := by
  have : ExpChar L p := ExpChar.prime Fact.out
  exact ringExpChar.eq L p

theorem isGeneratedOverPthPowers_adjoinCharacters (i : K →ₐ[k] K') {Λ₀ Λ : Type} (χ₀ : Λ₀ → K) (Q₀ : Set Λ₀) (χ : Λ → K') (Q : Set Λ) {d : ℕ}
    (W : Fin d → K) (A₀ : Subalgebra k K) (he : ringExpChar K = ringExpChar K')
    (hU : IsGeneratedOverPthPowers (χ₀ '' Q₀ ∪ Set.range W) A₀) (hχ : ∀ x ∈ Q₀, ∃ y ∈ Q, i (χ₀ x) = χ y) :
    IsGeneratedOverPthPowers (χ '' Q ∪ Set.range (fun l => i (W l))) (adjoinCharacters i A₀ χ Q) := by
  set T := Subring.closure ({x | ∃ a ∈ adjoinCharacters i A₀ χ Q, x = a ^ ringExpChar K'} ∪
    (χ '' Q ∪ Set.range (fun l => i (W l)))) with hT
  have hA : ∀ a ∈ A₀, i a ∈ T := by
    intro a ha
    have h1 := hU ha
    have h2 : Subring.closure ({x | ∃ a ∈ A₀, x = a ^ ringExpChar K} ∪ (χ₀ '' Q₀ ∪ Set.range W)) ≤
        T.comap i.toRingHom := by
      rw [Subring.closure_le]
      rintro x (⟨b, hb, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨l, rfl⟩)
      · show i.toRingHom (b ^ ringExpChar K) ∈ T
        apply Subring.subset_closure
        refine Or.inl ⟨i b, map_mem_adjoinCharacters i χ Q hb, ?_⟩
        rw [map_pow, he]; rfl
      · show i (χ₀ y) ∈ T
        obtain ⟨z, hz, e⟩ := hχ y hy
        rw [e]; exact Subring.subset_closure (Or.inr (Or.inl ⟨z, hz, rfl⟩))
      · exact Subring.subset_closure (Or.inr (Or.inr ⟨l, rfl⟩))
    exact h2 h1
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · exact hA a ha
    · exact Subring.subset_closure (Or.inr (Or.inl ⟨z, hz, rfl⟩))
  | algebraMap r =>
    have : algebraMap k K' r = i (algebraMap k K r) := (i.commutes r).symm
    rw [this]; exact hA _ (A₀.algebraMap_mem r)
  | add y z _ _ hy hz => exact T.add_mem hy hz
  | mul y z _ _ hy hz => exact T.mul_mem hy hz

theorem monoidSubalgebra_le_adjoinCharacters (i : K →ₐ[k] K') {Λ₀ Λ : Type} (χ₀ : Λ₀ → K) (Q₀ : Set Λ₀) (χ : Λ → K') (Q : Set Λ) {d : ℕ}
    (W : Fin d → K) (A₀ : Subalgebra k K) (h₀ : monoidSubalgebra k χ₀ Q₀ W ≤ A₀) :
    monoidSubalgebra k χ Q (fun l => i (W l)) ≤ adjoinCharacters i A₀ χ Q := by
  apply Algebra.adjoin_le
  rintro _ (⟨x, hx, rfl⟩ | ⟨l, rfl⟩)
  · exact character_mem_adjoinCharacters i A₀ χ hx
  · exact map_mem_adjoinCharacters i χ Q (h₀ (Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)))

theorem isCharacter_of_isCharacter_map (i : K →ₐ[k] K') {Λ₀ Λ : Type} [AddCommGroup Λ₀] [AddCommGroup Λ] (χ₀ : Λ₀ → K)
    (χ : Λ → K') (e : Λ₀ →+ Λ) (hχ : ∀ x, i (χ₀ x) = χ (e x)) {d : ℕ}
    (W : Fin d → K) (hc : IsCharacter k χ (fun l => i (W l))) : IsCharacter k χ₀ W := by
  have hi : Function.Injective i := i.toRingHom.injective
  exact ⟨hi (by rw [hχ, map_zero, hc.1, map_one]), fun x y => hi (by rw [hχ, map_add, hc.2, map_mul, hχ, hχ])⟩

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}
variable (D : HomogeneousLogCoordinates i μ M g R')

theorem character_zero : D.χ 0 = 1 := D.char.1
theorem character_add : ∀ x y, D.χ (x + y) = D.χ x * D.χ y := D.char.2
theorem character_ne_zero (x : ExponentLattice D.r D.c) : D.χ x ≠ 0 := Desingularization.LogResolution.Torification.TorificationPreservesGood.character_ne_zero (character_zero D) (character_add D) x

theorem character_mem_spanIn {R'' : Subalgebra k K'} (h : R' ≤ R'') {l : ℤ} {S : Set (ExponentLattice D.r D.c)}
    (hS : ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S, m - s ∈ extendedMonoid D.Q D.c) {m : ExponentLattice D.r D.c} (hm : m ∈ extendedMonoid D.Q D.c)
    (hw : D.wt m = l) : D.χ m ∈ Desingularization.LogRegularModels.spanIn R'' (D.χ '' S) := by
  obtain ⟨s, hs, hms⟩ := hS m hm hw
  have e : D.χ m = D.χ (m - s) * D.χ s := by rw [← character_add D, sub_add_cancel]
  rw [e]
  exact Submodule.smul_mem _ (⟨D.χ (m - s), h (D.mem _ hms)⟩ : R'') (Submodule.subset_span ⟨s, hs, rfl⟩)

theorem spanIn_weightIdeal_eq {R'' : Subalgebra k K'} (h : R' ≤ R'') (l : ℕ) {S : Set (ExponentLattice D.r D.c)}
    (hS1 : ∀ s ∈ S, s ∈ extendedMonoid D.Q D.c ∧ D.wt s = l)
    (hS2 : ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S, m - s ∈ extendedMonoid D.Q D.c) :
    Desingularization.LogRegularModels.spanIn R'' (Desingularization.LogResolution.FrameTowers.weightIdeal i μ l R') = Desingularization.LogRegularModels.spanIn R'' (D.χ '' S) := by
  apply subset_antisymm
  · apply spanIn_subset_spanIn le_rfl
    show Desingularization.LogRegularModels.spanIn R' _ ⊆ _
    apply spanIn_subset_spanIn h
    rintro f ⟨hf, g', rfl⟩
    have hf' := D.span l _ hf ⟨g', by rw [zpow_natCast]⟩
    refine spanIn_subset_spanIn (fun x hx => ?_) ?_ hf'
    · obtain ⟨y, hy, rfl⟩ := hx; exact h hy
    · rintro _ ⟨x, hx, hw, rfl⟩; exact character_mem_spanIn D h hS2 hx hw
  · refine spanIn_subset_spanIn le_rfl ?_
    rintro _ ⟨s, hs, rfl⟩
    apply Submodule.subset_span
    apply Submodule.subset_span
    obtain ⟨g', e⟩ := D.hwt s
    refine ⟨D.mem s (hS1 s hs).1, g', ?_⟩
    rw [e, (hS1 s hs).2, zpow_natCast]

theorem exists_spanIn_character_eq_singleton (hB : LocalizationAxioms k) {R'' : Subalgebra k K'} (hL : IsLocalSubring R'') (h : R' ≤ R'') {j : K'} (hj0 : j ≠ 0)
    (hj : Submodule.span R'' (torificIdeal i μ M R') = Submodule.span R'' {j}) (S : ℤ → Set (ExponentLattice D.r D.c))
    (hS1 : ∀ l, ∀ s ∈ S l, s ∈ extendedMonoid D.Q D.c ∧ D.wt s = l)
    (hS2 : ∀ l, ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S l, m - s ∈ extendedMonoid D.Q D.c) (l : Fin M) :
    ∃ s ∈ S (l : ℕ), Desingularization.LogRegularModels.spanIn R'' (D.χ '' S (l : ℕ)) = Desingularization.LogRegularModels.spanIn R'' {D.χ s} := by
  obtain ⟨a, ha, e⟩ := exists_span_weightIdeal_eq_singleton hB hL h hj0 hj l
  have e2 : Desingularization.LogRegularModels.spanIn R'' (D.χ '' S (l : ℕ)) = Desingularization.LogRegularModels.spanIn R'' {a} := by
    rw [← spanIn_weightIdeal_eq D h l (hS1 _) (hS2 _)]
    unfold Desingularization.LogRegularModels.spanIn; rw [e]
  obtain ⟨t, ⟨s, hs, rfl⟩, -, e3⟩ := hB.gen_of_princ hL ha e2
  exact ⟨s, hs, e3⟩

theorem character_sub_mem {R'' : Subalgebra k K'} (h : R' ≤ R'') {S : Set (ExponentLattice D.r D.c)} {l : ℤ}
    (hS2 : ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S, m - s ∈ extendedMonoid D.Q D.c) {s₀ : ExponentLattice D.r D.c}
    (e : Desingularization.LogRegularModels.spanIn R'' (D.χ '' S) = Desingularization.LogRegularModels.spanIn R'' {D.χ s₀}) {m : ExponentLattice D.r D.c} (hm : m ∈ extendedMonoid D.Q D.c) (hw : D.wt m = l) :
    D.χ (m - s₀) ∈ R'' := by
  have := character_mem_spanIn D h hS2 hm hw
  rw [e, mem_spanIn_singleton] at this
  obtain ⟨r, hr, e'⟩ := this
  rw [character_sub (character_zero D) (character_add D), e', mul_div_cancel_right₀ _ (character_ne_zero D _)]
  exact hr

theorem character_mem_of_mem_torificChartMonoid (hB : LocalizationAxioms k) {N R'' : Subalgebra k K'} (hN : ∀ x, IsIntegral N x → x ∈ N) (hR : R'' ∈ Desingularization.LogRegularModels.spec N)
    (h : R' ≤ R'') (gl : Fin M → ExponentLattice D.r D.c)
    (hg : ∀ l : Fin M, ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = (l : ℕ) → D.χ (m - gl l) ∈ R'')
    {x : ExponentLattice D.r D.c} (hx : x ∈ torificChartMonoid D.Q D.wt gl) : D.χ x ∈ R'' := by
  obtain ⟨n, hn, hx⟩ := hx
  have : D.χ (n • x) ∈ R'' := character_mem_of_mem_closure (character_zero D) (character_add D) (by
    rintro t (ht | ⟨l, m, hm, hw, rfl⟩)
    · exact h (D.mem t ht)
    · exact hg l m hm hw) hx
  rw [character_nsmul (character_zero D) (character_add D)] at this
  exact mem_of_pow_mem_of_mem_spec hB hN hR hn this

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters
