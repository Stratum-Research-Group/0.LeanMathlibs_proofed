import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.TorusFamilies.KernelCharacterLogCoords
import Desingularization.LogResolution.TorusFamilies.WeightZeroRatio
import Desingularization.LogResolution.TorusFamilies.NormalizationAdjoinComap
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.GradedChartLocalization
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

def GradedChartLocalizes (k : Type u) [Field k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (i : K →ₐ[k] K') (μ : K') (E : Subalgebra k K') (M : ℕ) (c : K),
  Transcendental i.fieldRange μ → IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ → 0 < M →
  Desingularization.LogRegularModels.IsAffineChart E → IsPowerInvariant i μ E → Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c) →
  Desingularization.LogRegularModels.IsAffineChart (E.comap i) ∧
  (∀ l : ℤ, ∃ S : Set K', S.Finite ∧ S ⊆ E ∧ (∀ f ∈ S, HasPowerWeight i μ l f) ∧
    ∀ R' ∈ Desingularization.LogRegularModels.spec E, Desingularization.LogRegularModels.spanIn R' {f | f ∈ R' ∧ HasPowerWeight i μ l f} = Desingularization.LogRegularModels.spanIn R' S) ∧
  (∀ R' ∈ Desingularization.LogRegularModels.spec E, R'.comap i ∈ Desingularization.LogRegularModels.spec (E.comap i)) ∧
  ∀ C : Subalgebra k K,
    (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹}))).comap i = Desingularization.LogRegularModels.normalization C

theorem gradedChartLocalizes_of_localizationAxioms (k : Type u) [Field k] (hb : LocalizationAxioms k) : GradedChartLocalizes k := by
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

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}

theorem inj (i : K →ₐ[k] K') : Function.Injective i := fun _ _ h => i.toRingHom.injective h

noncomputable def character (D : HomogeneousLogCoordinates i μ M g R') (x : D.wt.ker) : K :=
  Classical.choose (D.hwt (x : ExponentLattice D.r D.c))

theorem map_character (D : HomogeneousLogCoordinates i μ M g R') (x : D.wt.ker) : i (character D x) = D.χ x := by
  have h : D.χ x = i (character D x) * μ ^ D.wt (x : ExponentLattice D.r D.c) := Classical.choose_spec (D.hwt (x : ExponentLattice D.r D.c))
  have hx : D.wt (x : ExponentLattice D.r D.c) = 0 := x.2
  rw [hx, zpow_zero, mul_one] at h
  exact h.symm

theorem character_zero (D : HomogeneousLogCoordinates i μ M g R') : character D 0 = 1 := by
  apply inj i
  rw [map_character, map_one]
  simpa using D.char.1

theorem character_add (D : HomogeneousLogCoordinates i μ M g R') (x y : D.wt.ker) : character D (x + y) = character D x * character D y := by
  apply inj i
  rw [map_character, map_mul, map_character, map_character]
  simpa using D.char.2 x y

theorem character_ne_zero (D : HomogeneousLogCoordinates i μ M g R') (x : D.wt.ker) : character D x ≠ 0 := by
  intro h
  have := character_add D x (-x)
  rw [add_neg_cancel, character_zero, h, zero_mul] at this
  exact one_ne_zero this

noncomputable def characterUnitsHom (D : HomogeneousLogCoordinates i μ M g R') : D.wt.ker →+ Additive Kˣ where
  toFun x := Additive.ofMul (Units.mk0 (character D x) (character_ne_zero D x))
  map_zero' := by
    apply Additive.toMul.injective
    ext
    simp [character_zero]
  map_add' x y := by
    apply Additive.toMul.injective
    ext
    simp [character_add]

noncomputable def basisCoordUnit (D : HomogeneousLogCoordinates i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (j : Fin r₀) : Kˣ :=
  Units.mk0 (character D (ψ.symm (Pi.single j 1, 0))) (character_ne_zero D _)

noncomputable def basisCoordY (D : HomogeneousLogCoordinates i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (j : Fin f) : K :=
  character D (ψ.symm (0, Pi.single j 1))

theorem character_symm_inl (D : HomogeneousLogCoordinates i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (a : Fin r₀ → ℤ) : character D (ψ.symm (a, 0)) = LogCharts.laurentMonomial (basisCoordUnit D ψ) a := by
  let F : (Fin r₀ → ℤ) →+ Additive Kˣ :=
    (characterUnitsHom D).comp (ψ.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))
  have h1 : character D (ψ.symm (a, 0)) = ((Additive.toMul (F a) : Kˣ) : K) := rfl
  rw [h1, Desingularization.LogResolution.Torification.TorificQuotientUnramified.addMonoidHom_apply_eq_sum_single F a, toMul_sum]
  unfold LogCharts.laurentMonomial
  congr 1

theorem character_symm_inr (D : HomogeneousLogCoordinates i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (n : Fin f → ℕ) : character D (ψ.symm (0, fun j => (n j : ℤ))) = ∏ j, basisCoordY D ψ j ^ n j := by
  let F : (Fin f → ℤ) →+ Additive Kˣ :=
    (characterUnitsHom D).comp (ψ.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _))
  have h1 : character D (ψ.symm (0, fun j => (n j : ℤ))) = ((Additive.toMul (F (fun j => (n j : ℤ))) : Kˣ) : K) := rfl
  rw [h1, Desingularization.LogResolution.Torification.TorificQuotientUnramified.addMonoidHom_apply_eq_sum_single F, toMul_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [toMul_zsmul, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

theorem character_symm_eq_laurentMonomial_mul_prod (D : HomogeneousLogCoordinates i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
    (a : Fin r₀ → ℤ) (n : Fin f → ℕ) :
    character D (ψ.symm (a, fun j => (n j : ℤ))) = LogCharts.laurentMonomial (basisCoordUnit D ψ) a * ∏ j, basisCoordY D ψ j ^ n j := by
  have : ((a, fun j => (n j : ℤ)) : (Fin r₀ → ℤ) × (Fin f → ℤ)) = (a, 0) + (0, fun j => (n j : ℤ)) := by
    simp
  rw [this, map_add, character_add, character_symm_inl, character_symm_inr]
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}
variable (D : HomogeneousLogCoordinates i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
  (Q'' : AddSubmonoid (Fin r₀ → ℤ))
  (hmem : ∀ x : D.wt.ker, (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j)
include hmem

theorem character_eq_laurentMonomial_mul_prod_pow (x : D.wt.ker) (hx : (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c) :
    character D x = LogCharts.laurentMonomial (basisCoordUnit D ψ) (ψ x).1 * ∏ j, basisCoordY D ψ j ^ ((ψ x).2 j).toNat := by
  have hn := ((hmem x).mp hx).2
  have h : ψ x = ((ψ x).1, fun j => (((ψ x).2 j).toNat : ℤ)) := by
    refine Prod.ext rfl ?_
    funext j
    exact (Int.toNat_of_nonneg (hn j)).symm
  conv_lhs => rw [← ψ.symm_apply_apply x, h]
  exact character_symm_eq_laurentMonomial_mul_prod D ψ _ _

theorem symm_inl_mem_extendedMonoid (a : Fin r₀ → ℤ) (ha : a ∈ Q'') : ((ψ.symm (a, 0) : D.wt.ker) : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c := by
  rw [hmem]; simp [ha]

theorem symm_inr_single_mem_extendedMonoid (j : Fin f) : ((ψ.symm (0, Pi.single j 1) : D.wt.ker) : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c := by
  rw [hmem]
  refine ⟨by simpa using Q''.zero_mem, fun l => ?_⟩
  simp only [AddEquiv.apply_symm_apply]
  by_cases h : l = j
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem character_mem_comap (x : D.wt.ker) (hx : (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c) : character D x ∈ R'.comap i := by
  rw [Subalgebra.mem_comap, map_character]
  exact D.mem _ hx

theorem laurentMonomial_basisCoordUnit_mem_comap (a : Fin r₀ → ℤ) (ha : a ∈ Q'') : LogCharts.laurentMonomial (basisCoordUnit D ψ) a ∈ R'.comap i := by
  rw [← character_symm_inl]; exact character_mem_comap D ψ Q'' hmem _ (symm_inl_mem_extendedMonoid D ψ Q'' hmem a ha)

theorem basisCoordY_mem_comap (j : Fin f) : basisCoordY D ψ j ∈ R'.comap i :=
  character_mem_comap D ψ Q'' hmem _ (symm_inr_single_mem_extendedMonoid D ψ Q'' hmem j)

theorem not_isUnitIn_character_of_ne_zero (x : D.wt.ker) (hx : (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c) (h0 : x ≠ 0) :
    ¬ Desingularization.LogRegularModels.IsUnitIn (R'.comap i) (character D x) := by
  intro ⟨h1, h2, h3⟩
  apply D.nonU _ hx x.2 (fun h => h0 (Subtype.ext h))
  rw [← map_character]
  refine ⟨h1, (map_ne_zero i).mpr h2, ?_⟩
  rw [← map_inv₀]
  exact h3

theorem monoidSubalgebra_eq_monomialSubalgebra : monoidSubalgebra k (character D) {x : D.wt.ker | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} D.W =
    LogCharts.monomialSubalgebra (basisCoordUnit D ψ) Q'' (basisCoordY D ψ) D.W := by
  apply le_antisymm
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro t ⟨x, hx, rfl⟩
      rw [character_eq_laurentMonomial_mul_prod_pow D ψ Q'' hmem x hx]
      refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, ((hmem x).mp hx).1, rfl⟩))) ?_
      refine Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ ?_ _
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    · rintro t ⟨j, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  · refine Algebra.adjoin_le (Set.union_subset (Set.union_subset ?_ ?_) ?_)
    · rintro t ⟨a, ha, rfl⟩
      rw [← character_symm_inl]
      exact Algebra.subset_adjoin (Or.inl ⟨_, symm_inl_mem_extendedMonoid D ψ Q'' hmem a ha, rfl⟩)
    · rintro t ⟨j, rfl⟩
      exact Algebra.subset_adjoin (Or.inl ⟨_, symm_inr_single_mem_extendedMonoid D ψ Q'' hmem j, rfl⟩)
    · rintro t ⟨j, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

theorem isGeneratedOverPthPowers_of_isGeneratedByPthPowersAndMonomials (A : Subalgebra k K) (h : IsGeneratedByPthPowersAndMonomials A (basisCoordUnit D ψ) Q'' (basisCoordY D ψ) D.W) :
    IsGeneratedOverPthPowers (character D '' {x : D.wt.ker | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} ∪ Set.range D.W) A := by
  intro x hx
  refine Subring.closure_mono ?_ (h hx)
  rintro t (((ht | ⟨a, ha, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · exact Or.inl ht
  · refine Or.inr (Or.inl ⟨_, symm_inl_mem_extendedMonoid D ψ Q'' hmem a ha, ?_⟩)
    rw [character_symm_inl]
  · exact Or.inr (Or.inl ⟨_, symm_inr_single_mem_extendedMonoid D ψ Q'' hmem j, rfl⟩)
  · exact Or.inr (Or.inr ⟨j, rfl⟩)

noncomputable def maximalIdealGenerators : Set K :=
  {f | ∃ a ∈ Q'', a ≠ 0 ∧ f = ((∏ l, basisCoordUnit D ψ l ^ a l : Kˣ) : K)} ∪ Set.range (basisCoordY D ψ)

theorem maximalIdealGenerators_subset_nonUnits : maximalIdealGenerators D ψ Q'' ⊆ Desingularization.LogRegularModels.nonUnits (R'.comap i) := by
  rintro t (⟨a, ha, h0, rfl⟩ | ⟨j, rfl⟩)
  · refine ⟨laurentMonomial_basisCoordUnit_mem_comap D ψ Q'' hmem a ha, ?_⟩
    have := not_isUnitIn_character_of_ne_zero D ψ Q'' hmem _ (symm_inl_mem_extendedMonoid D ψ Q'' hmem a ha)
      (fun h => h0 (by simpa using congrArg (fun z => (ψ z).1) h))
    rwa [character_symm_inl] at this
  · refine ⟨basisCoordY_mem_comap D ψ Q'' hmem j, ?_⟩
    refine not_isUnitIn_character_of_ne_zero D ψ Q'' hmem _ (symm_inr_single_mem_extendedMonoid D ψ Q'' hmem j) (fun h => ?_)
    have := congrArg (fun z => (ψ z).2 j) h
    simp at this

theorem character_mem_spanIn_maximalIdealGenerators (x : D.wt.ker) (hx : (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c) (h0 : x ≠ 0) :
    character D x ∈ Desingularization.LogRegularModels.spanIn (R'.comap i) (maximalIdealGenerators D ψ Q'') := by
  rw [character_eq_laurentMonomial_mul_prod_pow D ψ Q'' hmem x hx]
  have hP : (∏ j, basisCoordY D ψ j ^ ((ψ x).2 j).toNat) ∈ R'.comap i :=
    Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (basisCoordY_mem_comap D ψ Q'' hmem j) _
  by_cases ha : (ψ x).1 = 0
  · have hn : ∃ j, (ψ x).2 j ≠ 0 := by
      by_contra hc
      push Not at hc
      apply h0
      apply ψ.injective
      rw [map_zero]
      exact Prod.ext ha (funext hc)
    obtain ⟨j, hj⟩ := hn
    have hj1 : 1 ≤ ((ψ x).2 j).toNat := by
      have := ((hmem x).mp hx).2 j
      omega
    rw [ha]
    have hm0 : LogCharts.laurentMonomial (basisCoordUnit D ψ) 0 = 1 := by simp [LogCharts.laurentMonomial]
    rw [hm0, one_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    obtain ⟨m, hm⟩ : ∃ m, ((ψ x).2 j).toNat = m + 1 := ⟨_, (Nat.sub_add_cancel hj1).symm⟩
    have hrest : basisCoordY D ψ j ^ m * ∏ l ∈ Finset.univ.erase j, basisCoordY D ψ l ^ ((ψ x).2 l).toNat ∈ R'.comap i :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (basisCoordY_mem_comap D ψ Q'' hmem j) _)
        (Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _ (basisCoordY_mem_comap D ψ Q'' hmem l) _)
    have : basisCoordY D ψ j ^ ((ψ x).2 j).toNat * ∏ l ∈ Finset.univ.erase j, basisCoordY D ψ l ^ ((ψ x).2 l).toNat =
        (⟨_, hrest⟩ : R'.comap i) • basisCoordY D ψ j := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      change _ = (basisCoordY D ψ j ^ m * ∏ l ∈ Finset.univ.erase j, basisCoordY D ψ l ^ ((ψ x).2 l).toNat) * basisCoordY D ψ j
      rw [hm, pow_succ]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
  · have : LogCharts.laurentMonomial (basisCoordUnit D ψ) (ψ x).1 * ∏ j, basisCoordY D ψ j ^ ((ψ x).2 j).toNat =
        (⟨_, hP⟩ : R'.comap i) • LogCharts.laurentMonomial (basisCoordUnit D ψ) (ψ x).1 := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨_, ((hmem x).mp hx).1, ha, rfl⟩))

theorem nonUnits_eq_spanIn_maximalIdealGenerators (hB : LocalizationAxioms k) (hL : IsLocalSubring (R'.comap i)) :
    Desingularization.LogRegularModels.nonUnits (R'.comap i) = Desingularization.LogRegularModels.spanIn (R'.comap i) (maximalIdealGenerators D ψ Q'') := by
  apply Set.Subset.antisymm
  · intro t ht
    have h1 := D.maxl t ht
    let T0 : Set K := {t | ∃ x : D.wt.ker, (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c ∧ x ≠ 0 ∧ t = character D x}
    have hS : {h | ∃ x ∈ extendedMonoid D.Q D.c, D.wt x = 0 ∧ x ≠ 0 ∧ h = D.χ x} ⊆ i '' T0 := by
      rintro h ⟨x, hx, hw, h0, rfl⟩
      exact ⟨character D ⟨x, hw⟩, ⟨⟨x, hw⟩, hx, fun h => h0 (congrArg Subtype.val h), rfl⟩, map_character D _⟩
    have h2 : i t ∈ Desingularization.LogRegularModels.spanIn ((R'.comap i).map i) (i '' T0) := Submodule.span_mono hS h1
    obtain ⟨y, hy, hyt⟩ := Desingularization.LogResolution.Torification.TorificQuotientUnramified.exists_mem_spanIn_of_mem_spanIn_map i _ _ h2
    rw [inj i hyt]
    have hT : T0 ⊆ Desingularization.LogRegularModels.spanIn (R'.comap i) (maximalIdealGenerators D ψ Q'') := by
      rintro t ⟨x, hx, h0, rfl⟩
      exact character_mem_spanIn_maximalIdealGenerators D ψ Q'' hmem x hx h0
    exact (Submodule.span_le.mpr hT) hy
  · intro t ht
    rw [← hB.nonU_add hL]
    exact Submodule.span_mono (maximalIdealGenerators_subset_nonUnits D ψ Q'' hmem) ht

theorem character_eq_laurentMonomial_of_snd_eq_zero (a : D.wt.ker) (ha2 : (ψ a).2 = 0) : character D a = LogCharts.laurentMonomial (basisCoordUnit D ψ) (ψ a).1 := by
  have h : ψ.symm ((ψ a).1, 0) = a := by rw [← ha2, Prod.mk.eta, ψ.symm_apply_apply]
  rw [← character_symm_inl, h]

noncomputable def logCoordOfCharacter (hB : LocalizationAxioms k) (hL : IsLocalSubring (R'.comap i)) (hfg : Q''.FG) (hsat : IsSaturated Q'')
    (hgen : AddSubgroup.closure (Q'' : Set (Fin r₀ → ℤ)) = ⊤) (a : D.wt.ker) (ha2 : (ψ a).2 = 0)
    (ha1 : (ψ a).1 ∈ Q'') (hun : ∀ b ∈ Q'', ∃ n : ℕ, n • (ψ a).1 - b ∈ Q'') :
    LogCoordinatesFFinite (R'.comap i) (Desingularization.LogRegularModels.spanIn (R'.comap i) {character D a}) where
  r := r₀
  c := f
  d := D.d
  e := basisCoordUnit D ψ
  Q := Q''
  y := basisCoordY D ψ
  W := D.W
  fg := hfg
  sat := hsat
  gen := hgen
  maxl := nonUnits_eq_spanIn_maximalIdealGenerators D ψ Q'' hmem hB hL
  res := D.res
  dim := by rw [Desingularization.LogResolution.Torification.TorificQuotientUnramified.add_eq_add_of_ker_addEquiv D.wt D.m₁ D.hm.2.2 ψ]; exact D.dim
  bdry := ⟨(ψ a).1, ha1, hun, by rw [Desingularization.LogResolution.Torification.TorificQuotientUnramified.radical_spanIn, character_eq_laurentMonomial_of_snd_eq_zero D ψ Q'' hmem a ha2]; rfl⟩
end

theorem exists_finite_le_adjoin_union_character {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}
    (D : HomogeneousLogCoordinates i μ M g R') (E : Subalgebra k K') (hE : E.FG) (hinv : IsPowerInvariant i μ E) (hER : E ≤ R') :
    ∃ C : Set K', C.Finite ∧ C ⊆ (R'.comap i).map i ∧
      E ≤ Algebra.adjoin k (C ∪ D.χ '' extendedMonoid D.Q D.c) := by
  obtain ⟨t, ht⟩ := hE
  have hG : ∀ x ∈ {x | x ∈ E ∧ IsPowerHomogeneous i μ x}, ∃ C : Set K', C.Finite ∧ C ⊆ (R'.comap i).map i ∧
      x ∈ Algebra.adjoin k (C ∪ D.χ '' extendedMonoid D.Q D.c) := by
    rintro x ⟨hxE, l, hl⟩
    have h1 := D.span l x (hER hxE) hl
    have hsub : {h | ∃ x ∈ extendedMonoid D.Q D.c, D.wt x = l ∧ h = D.χ x} ⊆ D.χ '' extendedMonoid D.Q D.c := by
      rintro h ⟨x, hx, -, rfl⟩
      exact ⟨x, hx, rfl⟩
    exact Desingularization.LogResolution.Torification.TorificQuotientUnramified.exists_finite_subset_mem_adjoin_of_mem_spanIn _ _ (Submodule.span_mono hsub h1)
  obtain ⟨C, hC, hCR, hCt⟩ := Desingularization.LogResolution.Torification.TorificQuotientUnramified.exists_finite_subset_forall_mem_adjoin ((R'.comap i).map i) (D.χ '' extendedMonoid D.Q D.c) t
    (fun x hx => Desingularization.LogResolution.Torification.TorificQuotientUnramified.exists_finite_subset_of_mem_span _ _ _ hG (hinv x (ht ▸ Algebra.subset_adjoin hx)))
  refine ⟨C, hC, hCR, ?_⟩
  rw [← ht]
  exact Algebra.adjoin_le fun x hx => hCt x hx

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.GradedChartLocalization
