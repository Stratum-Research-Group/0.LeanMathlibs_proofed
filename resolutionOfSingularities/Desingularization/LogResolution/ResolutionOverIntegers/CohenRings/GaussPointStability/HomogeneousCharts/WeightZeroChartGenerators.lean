import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.WeightZeroCharacters
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightZeroDescent
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.Torification Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization LaurentPolynomial
universe u

theorem add_mem_torificChartMonoid {s c M : ℕ} {Q : AddSubmonoid (Fin s → ℤ)} {wt : ExponentLattice s c →+ ℤ} {g : Fin M → ExponentLattice s c}
    {x y : ExponentLattice s c} (hx : x ∈ torificChartMonoid Q wt g) (hy : y ∈ torificChartMonoid Q wt g) : x + y ∈ torificChartMonoid Q wt g := by
  obtain ⟨n, hn, hnx⟩ := hx
  obtain ⟨m, hm, hmy⟩ := hy
  refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  have e : (n * m) • (x + y) = m • (n • x) + n • (m • y) := by
    rw [smul_add, smul_smul, smul_smul, mul_comm m n]
  rw [e]
  exact AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ hnx _) (AddSubmonoid.nsmul_mem _ hmy _)

theorem zero_mem_torificChartMonoid {s c M : ℕ} {Q : AddSubmonoid (Fin s → ℤ)} {wt : ExponentLattice s c →+ ℤ} {g : Fin M → ExponentLattice s c} :
    (0 : ExponentLattice s c) ∈ torificChartMonoid Q wt g :=
  ⟨1, one_pos, by rw [smul_zero]; exact AddSubmonoid.zero_mem _⟩

section

theorem hasWeight_unique (k : Type u) {K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']
    [Algebra K' K''] [IsScalarTower k K' K''] {T : K''} (hT : Transcendental K' T) {l m : ℤ} {x : K''} (hx0 : x ≠ 0)
    (hl : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T l x) (hm : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T m x) : l = m := by
  have ht := isTranscendentalOverImage_of_transcendental (k := k) T hT
  have hμ : T ≠ 0 := ne_zero_of_isTranscendentalOverImage ht
  obtain ⟨g, rfl⟩ := hl
  obtain ⟨g', hg'⟩ := hm
  by_contra hlm
  have e : (AddMonoidAlgebra.single l g : K'[T;T⁻¹]) = AddMonoidAlgebra.single m g' := by
    apply laurentEval_injective _ T hμ ht
    rw [laurentEval_single, laurentEval_single, toAlgHom_apply, toAlgHom_apply]; exact hg'
  have := congrArg (fun q : K'[T;T⁻¹] => q.coeff l) e
  rw [coeff_single_self, coeff_single_of_ne hlm] at this
  apply hx0
  rw [this, map_zero, zero_mul]

end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'']
variable {p : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : HomogeneousChartData (K' := K') p T E r f) (g : Fin r → ExponentLattice H.s H.cc)

def weightZeroCharacterProducts : Set K'' := {z | ∃ e ∈ weightZeroPart (K' := K') E, ∃ a ∈ torificChartMonoid (positiveOrthant H.s) H.wt g, z = e * H.χ a}

theorem mem_span_weightZeroCharacterProducts_of_mem : ∀ x ∈ monomialChart H g, x ∈ Submodule.span k (weightZeroCharacterProducts H g) := by
  set M := Submodule.span k (weightZeroCharacterProducts H g) with hM
  have hmul : ∀ a b, a ∈ M → b ∈ M → a * b ∈ M := by
    intro a b ha hb
    induction ha using Submodule.span_induction with
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨e, he, x, hx, rfl⟩ := ha
        obtain ⟨e', he', y, hy, rfl⟩ := hb
        refine Submodule.subset_span ⟨e * e', Subalgebra.mul_mem _ he he', x + y, add_mem_torificChartMonoid hx hy, ?_⟩
        rw [H.χ_add]; ring
      | zero => rw [mul_zero]; exact M.zero_mem
      | add x y _ _ hx hy => rw [mul_add]; exact M.add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact M.smul_mem c hx
    | zero => rw [zero_mul]; exact M.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact M.add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact M.smul_mem c hx
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨a, ha, rfl⟩
    · exact Submodule.subset_span ⟨x, hx, 0, zero_mem_torificChartMonoid, by rw [H.χ_zero, mul_one]⟩
    · exact Submodule.subset_span ⟨1, Subalgebra.one_mem _, a, ha, by rw [one_mul]⟩
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact M.smul_mem c (Submodule.subset_span ⟨1, Subalgebra.one_mem _, 0, zero_mem_torificChartMonoid, by rw [H.χ_zero, mul_one]⟩)
  | add x y _ _ hx hy => exact M.add_mem hx hy
  | mul x y _ _ hx hy => exact hmul x y hx hy

theorem weightZeroCharacter_mem_comapBase {x : H.wt.ker} (hx : (x : ExponentLattice H.s H.cc) ∈ torificChartMonoid (positiveOrthant H.s) H.wt g) :
    weightZeroCharacter H x ∈ comapBase (K := K') (monomialChart H g) := by
  show IsScalarTower.toAlgHom k K' K'' (weightZeroCharacter H x) ∈ monomialChart H g
  rw [toAlgHom_apply, algebraMap_weightZeroCharacter]; exact TorificChartMonoid.character_mem_monomialChart H g hx

theorem comapBase_le_comapBase_monomialChart (hinv : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsWeightInvariant (K' := K') T E) : comapBase (K := K') E ≤ comapBase (K := K') (monomialChart H g) :=
  fun _ hx => WeightIdeal.le_monomialChart H hinv g hx

noncomputable def weightZeroChartGenerators : Set K' := (comapBase (K := K') E : Set K') ∪ weightZeroCharacter H '' {x | (x : ExponentLattice H.s H.cc) ∈ torificChartMonoid (positiveOrthant H.s) H.wt g}

theorem comapBase_monomialChart_le_adjoin (hT : Transcendental K' T) :
    comapBase (K := K') (monomialChart H g) ≤ Algebra.adjoin k (weightZeroChartGenerators H g) := by
  intro x hx
  have hx' : algebraMap K' K'' x ∈ monomialChart H g := hx
  have hhom : ∀ s ∈ weightZeroCharacterProducts H g, ∃ l, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T l s := by
    rintro _ ⟨_, ⟨e', -, rfl⟩, a, -, rfl⟩
    obtain ⟨c, hc⟩ := H.χ_wt a
    exact ⟨H.wt a, e' * c, by rw [hc, map_mul, ← mul_assoc]; rfl⟩
  have h0 := algebraMap_mem_span_weightZero_of_mem_span hT hhom (mem_span_weightZeroCharacterProducts_of_mem H g _ hx')
  set S := Algebra.adjoin k (weightZeroChartGenerators H g) with hS
  have hsub : Submodule.span k {s | s ∈ weightZeroCharacterProducts H g ∧ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T 0 s} ≤
      Subalgebra.toSubmodule (S.map (IsScalarTower.toAlgHom k K' K'')) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨_, ⟨e', he', rfl⟩, a, ha, rfl⟩, hw⟩
    by_cases he0 : e' = 0
    · rw [he0, map_zero, zero_mul]; exact (S.map _).zero_mem
    have hne : algebraMap K' K'' e' ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap K' K'').injective]; exact he0
    have hwa : H.wt a = 0 := by
      have h1 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T 0 (H.χ a) := by
        obtain ⟨c, hc⟩ := hw
        refine ⟨c / e', ?_⟩
        change algebraMap K' K'' e' * H.χ a = algebraMap K' K'' c * T ^ (0 : ℤ) at hc
        rw [zpow_zero, mul_one] at hc
        rw [map_div₀, zpow_zero, mul_one, ← hc]
        field_simp
      exact hasWeight_unique k hT (H.χ_ne a) (H.χ_wt a) h1
    let a0 : H.wt.ker := ⟨a, hwa⟩
    refine ⟨e' * weightZeroCharacter H a0, S.mul_mem (Algebra.subset_adjoin (Or.inl he'))
      (Algebra.subset_adjoin (Or.inr ⟨a0, ha, rfl⟩)), ?_⟩
    rw [map_mul]
    congr 1
    exact algebraMap_weightZeroCharacter H a0
  obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.1 (hsub h0)
  have : y = x := (algebraMap K' K'').injective hyx
  rw [← this]; exact hy

variable {r₀ f₀ : ℕ} (ψ : H.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f₀ → ℤ)) (Q₀ : AddSubmonoid (Fin r₀ → ℤ))

def KernelChartMonoidSplits : Prop := ∀ x : H.wt.ker, (x : ExponentLattice H.s H.cc) ∈ torificChartMonoid (positiveOrthant H.s) H.wt g ↔ (ψ x).1 ∈ Q₀ ∧ ∀ j, 0 ≤ (ψ x).2 j

theorem coe_symm_fst_mem_torificChartMonoid (hmem : KernelChartMonoidSplits H g ψ Q₀) {q : Fin r₀ → ℤ} (hq : q ∈ Q₀) :
    ((ψ.symm (q, 0) : H.wt.ker) : ExponentLattice H.s H.cc) ∈ torificChartMonoid (positiveOrthant H.s) H.wt g := by
  rw [hmem]; simp [hq]

theorem coe_symm_single_mem_torificChartMonoid (hmem : KernelChartMonoidSplits H g ψ Q₀) (j : Fin f₀) :
    ((ψ.symm (0, Pi.single j 1) : H.wt.ker) : ExponentLattice H.s H.cc) ∈ torificChartMonoid (positiveOrthant H.s) H.wt g := by
  rw [hmem]; simp only [AddEquiv.apply_symm_apply]
  refine ⟨Q₀.zero_mem, fun i => ?_⟩
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem weightZeroCharacter_symm_fst_mem_adjoin {F : Set K'} (G : Set (Fin r₀ → ℤ)) (hG : AddSubmonoid.closure G = Q₀)
    (hF : ∀ q ∈ G, weightZeroCharacter H (ψ.symm (q, 0)) ∈ F) {q : Fin r₀ → ℤ} (hq : q ∈ Q₀) :
    weightZeroCharacter H (ψ.symm (q, 0)) ∈ Algebra.adjoin k F := by
  rw [← hG] at hq
  induction hq using AddSubmonoid.closure_induction with
  | mem q hq => exact Algebra.subset_adjoin (hF q hq)
  | zero => rw [Prod.mk_zero_zero, map_zero, weightZeroCharacter_zero]; exact Subalgebra.one_mem _
  | add a b _ _ ha hb =>
    have e : ((a + b, (0 : Fin f₀ → ℤ)) : (Fin r₀ → ℤ) × (Fin f₀ → ℤ)) = (a, 0) + (b, 0) := by simp
    rw [e, map_add, weightZeroCharacter_add]; exact Subalgebra.mul_mem _ ha hb

theorem comapBase_monomialChart_fg (hT : Transcendental K' T) (hinv : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsWeightInvariant (K' := K') T E) (hE0 : (comapBase (K := K') E).FG)
    (hQfg : Q₀.FG) (hmem : KernelChartMonoidSplits H g ψ Q₀) : (comapBase (K := K') (monomialChart H g)).FG := by
  classical
  obtain ⟨G, hG, -⟩ := hQfg.exists_minimal_closure_eq
  obtain ⟨sE, hsE⟩ := hE0
  set F : Set K' := (fun q => weightZeroCharacter H (ψ.symm (q, 0))) '' (G : Set (Fin r₀ → ℤ)) ∪ Set.range (chartParameter H ψ) with hF
  have hQt : ∀ x : H.wt.ker, (x : ExponentLattice H.s H.cc) ∈ torificChartMonoid (positiveOrthant H.s) H.wt g → weightZeroCharacter H x ∈ Algebra.adjoin k F := by
    intro x hx
    obtain ⟨h1, h2⟩ := (hmem x).1 hx
    rw [weightZeroCharacter_eq_fst_mul_snd H ψ x, weightZeroCharacter_symm_snd_eq_prod H ψ _ h2]
    refine Subalgebra.mul_mem _ (weightZeroCharacter_symm_fst_mem_adjoin H ψ Q₀ (k := k) (G : Set (Fin r₀ → ℤ)) hG
      (fun q hq => Or.inl ⟨q, hq, rfl⟩) h1) ?_
    apply prod_mem; intro j _; apply pow_mem; apply Algebra.subset_adjoin; exact Or.inr ⟨j, rfl⟩
  have hFfin : F.Finite := (G.finite_toSet.image _).union (Set.finite_range _)
  have hfin : ((sE : Set K') ∪ F).Finite := Set.Finite.union sE.finite_toSet hFfin
  refine Subalgebra.fg_def.2 ⟨_, hfin, ?_⟩
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (hx | (⟨q, hq, rfl⟩ | ⟨j, rfl⟩))
    · refine comapBase_le_comapBase_monomialChart H g hinv ?_
      rw [← hsE]; exact Algebra.subset_adjoin hx
    · exact weightZeroCharacter_mem_comapBase H g (coe_symm_fst_mem_torificChartMonoid H g ψ Q₀ hmem (hG ▸ AddSubmonoid.subset_closure hq))
    · exact weightZeroCharacter_mem_comapBase H g (coe_symm_single_mem_torificChartMonoid H g ψ Q₀ hmem j)
  · refine (comapBase_monomialChart_le_adjoin H g hT).trans (Algebra.adjoin_le ?_)
    rintro x (hx | ⟨y, hy, rfl⟩)
    · have : x ∈ Algebra.adjoin k (sE : Set K') := by rw [hsE]; exact hx
      exact Algebra.adjoin_mono Set.subset_union_left this
    · exact Algebra.adjoin_mono Set.subset_union_right (hQt y hy)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightZeroDescent
