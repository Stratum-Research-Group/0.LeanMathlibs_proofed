import Foliation.AllRanks.Local.LieAlgebroid.NonzeroDegreeInMaximalIdeal
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.Curves.Local.Derivations.DerivationKernelSubfield
import Foliation.Curves.Local.Derivations.BoundedDerivationExtension
import Foliation.Curves.Local.Derivations.FormValuationFinite

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Foliation.Curves.Local.Derivations Foliation.Statement.RationalCharts Foliation.AllRanks.Local.Slicing Foliation.AllRanks.Local.LieAlgebroid

section C1

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem maxThickTowerDerivationStructure_of_isStandardFramedSetup {K : IntermediateField k Ω} {F : MonomialFrame K} (h : IsStandardFramedSetup K F) : MaxThickTowerDerivationStructure K F := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ :=
    allStatements_of_std K F h
  exact h15

end C1

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem boundedDerivation_eq_of_apply_ρ_eq [CharZero k] (D : UniformizationData k Ω E) {F : MonomialFrame D.residueField} (hstd : IsStandardFramedSetup D.residueField F)
    {θ θ' : Derivation k Ω Ω} (hθ : θ ∈ boundedDerivations k Ω) (hθ' : θ' ∈ boundedDerivations k Ω)
    (h : ∀ a : D.A, θ (D.ρ a) = θ' (D.ρ a)) : θ = θ' := by
  have h15 := Foliation.AllRanks.Local.LieAlgebroid.maxThickTowerDerivationStructure_of_isStandardFramedSetup hstd
  have hd : Dense ((algClosureInCompletion D.residueField : IntermediateField k Ω) : Set Ω) := hstd.1.2.2.dense_relAlgClosure
  refine boundedDerivation_eq_of_eqOn_dense (algClosureInCompletion D.residueField) hd (bdd_of_maxThickTowerDerivationStructure h15 hθ) (bdd_of_maxThickTowerDerivationStructure h15 hθ') ?_
  let δ : Derivation k (algClosureInCompletion D.residueField) Ω := (θ - θ').compAlgebraMap (algClosureInCompletion D.residueField)
  have hle : D.residueField ≤ algClosureInCompletion D.residueField := fun x hx => by
    rw [algClosureInCompletion, relAlgClosure, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : D.residueField)
  have hgen : Set.range D.ρ ⊆ (derivationKernelField δ : Set Ω) := by
    rintro _ ⟨a, rfl⟩
    refine ⟨hle (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩), ?_⟩
    show (θ - θ') (D.ρ a) = 0
    rw [Derivation.sub_apply, h a, sub_self]
  have hKT : D.residueField ≤ derivationKernelField δ := adjoin_le_derivationKernelField δ hgen
  have hall := relAlgClosure_le_derivationKernelField δ hKT le_rfl
  intro a
  have h0 : δ a = 0 := apply_eq_zero_of_mem_derivationKernelField (hall a.2)
  have : (θ - θ') (a : Ω) = 0 := h0
  rw [Derivation.sub_apply, sub_eq_zero] at this
  exact this

section Brk

variable {A : Type u} [CommRing A] [Algebra k A]

theorem lie_smul_derivation_left (f : A) (X Y : Derivation k A A) : ⁅f • X, Y⁆ = f • ⁅X, Y⁆ - Y f • X := by
  ext a
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.sub_apply,
    Derivation.leibniz]
  ring

theorem lie_smul_derivation_right (f : A) (X Y : Derivation k A A) : ⁅X, f • Y⁆ = f • ⁅X, Y⁆ + X f • Y := by
  ext a
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.add_apply,
    Derivation.leibniz]
  ring

theorem finset_sum_smul_derivation_apply {ι : Type*} (s : Finset ι) (c : ι → A) (X : ι → Derivation k A A) (z : A) :
    (∑ j ∈ s, c j • X j) z = ∑ j ∈ s, c j * X j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
      smul_eq_mul]

theorem finset_sum_smul_derivation_lie {ι : Type*} (s : Finset ι) (c : ι → A) (X : ι → Derivation k A A)
    (Y : Derivation k A A) : ⁅∑ j ∈ s, c j • X j, Y⁆ = ∑ j ∈ s, (c j • ⁅X j, Y⁆ - Y (c j) • X j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_lie, ih, Foliation.AllRanks.Local.LieAlgebroid.lie_smul_derivation_left]

theorem derivation_lie_jacobi (X Y Z : Derivation k A A) : ⁅⁅X, Y⁆, Z⁆ + ⁅⁅Y, Z⁆, X⁆ + ⁅⁅Z, X⁆, Y⁆ = 0 := by
  ext a
  simp only [Derivation.commutator_apply, Derivation.add_apply, map_sub, Derivation.zero_apply]
  ring

theorem eq_of_sum_smul_derivation_eq {ι : Type*} [Fintype ι] {X : ι → Derivation k A A}
    (hind : ∀ c : ι → A, ∑ j, c j • X j = 0 → ∀ j, c j = 0) {c c' : ι → A}
    (h : ∑ j, c j • X j = ∑ j, c' j • X j) : c = c' := by
  funext j
  have := hind (fun j => c j - c' j) (by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.1 (this j)

end Brk

variable {D : UniformizationData k Ω E}

theorem lie_mem_extendedFoliation_of_forall_lie_mem {K : IntermediateField k E} {F : Submodule K (Derivation k K K)}
    (hinv : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) {X Y : Derivation k E E} (hX : X ∈ extendedFoliation K F) (hY : Y ∈ extendedFoliation K F) :
    ⁅X, Y⁆ ∈ extendedFoliation K F := by
  have gen : ∀ θ ∈ {θ : Derivation k E E | ∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)},
      ∀ θ' ∈ {θ : Derivation k E E | ∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)}, ⁅θ, θ'⁆ ∈ extendedFoliation K F := by
    rintro θ ⟨D1, hD1, h1⟩ θ' ⟨D2, hD2, h2⟩
    apply Submodule.subset_span
    refine ⟨⁅D1, D2⁆, hinv _ hD1 _ hD2, fun a => ?_⟩
    rw [Derivation.commutator_apply, Derivation.commutator_apply, h2, h1, h1, h2]
    simp
  have step : ∀ θ ∈ {θ : Derivation k E E | ∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)},
      ∀ Y ∈ extendedFoliation K F, ⁅θ, Y⁆ ∈ extendedFoliation K F := by
    intro θ hθ Y hY
    induction hY using Submodule.span_induction with
    | mem x hx => exact gen θ hθ x hx
    | zero => simp
    | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
    | smul f x hx ih =>
      rw [Foliation.AllRanks.Local.LieAlgebroid.lie_smul_derivation_right]
      exact add_mem (Submodule.smul_mem _ f ih) (Submodule.smul_mem _ _ hx)
  induction hX using Submodule.span_induction with
  | mem x hx => exact step x hx Y hY
  | zero => simp
  | add x y _ _ hx hy => rw [add_lie]; exact add_mem hx hy
  | smul f x hx ih =>
    rw [Foliation.AllRanks.Local.LieAlgebroid.lie_smul_derivation_left]
    exact sub_mem (Submodule.smul_mem _ f ih) (Submodule.smul_mem _ _ hx)

theorem isFoliationLogDerivation_lie {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {X Y : Derivation k E E} (hX : IsFoliationLogDerivation D X)
    (hY : IsFoliationLogDerivation D Y) : IsFoliationLogDerivation D ⁅X, Y⁆ := by
  refine ⟨Foliation.AllRanks.Local.LieAlgebroid.lie_mem_extendedFoliation_of_forall_lie_mem hv.F_lie_closed hX.1 hY.1, fun s hs => ?_, fun i => ?_⟩
  · rw [Derivation.commutator_apply]
    exact D.boundaryNormalization.sub_mem (hX.2.1 _ (hY.2.1 s hs)) (hY.2.1 _ (hX.2.1 s hs))
  · obtain ⟨w, hw, hXe⟩ := hX.2.2 i
    obtain ⟨w', hw', hYe⟩ := hY.2.2 i
    refine ⟨X w' - Y w, D.boundaryNormalization.sub_mem (hX.2.1 _ hw') (hY.2.1 _ hw), ?_⟩
    rw [Derivation.commutator_apply, hYe, hXe, Derivation.leibniz, Derivation.leibniz, hXe, hYe]
    simp only [smul_eq_mul]
    ring

theorem isFoliationLogDerivation_smul {c : E} (hc : c ∈ D.boundaryNormalization) {X : Derivation k E E} (hX : IsFoliationLogDerivation D X) :
    IsFoliationLogDerivation D (c • X) := by
  refine ⟨Submodule.smul_mem _ c hX.1, fun s hs => ?_, fun i => ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul]; exact D.boundaryNormalization.mul_mem hc (hX.2.1 s hs)
  · obtain ⟨w, hw, hXe⟩ := hX.2.2 i
    refine ⟨c * w, D.boundaryNormalization.mul_mem hc hw, ?_⟩
    rw [Derivation.smul_apply, smul_eq_mul, hXe]; ring

theorem isFoliationLogDerivation_zero : IsFoliationLogDerivation D (0 : Derivation k E E) :=
  ⟨zero_mem _, fun _ _ => by simp, fun _ => ⟨0, D.boundaryNormalization.zero_mem, by simp⟩⟩

theorem isFoliationLogDerivation_add {X Y : Derivation k E E} (hX : IsFoliationLogDerivation D X) (hY : IsFoliationLogDerivation D Y) : IsFoliationLogDerivation D (X + Y) := by
  refine ⟨add_mem hX.1 hY.1, fun s hs => ?_, fun i => ?_⟩
  · rw [Derivation.add_apply]; exact D.boundaryNormalization.add_mem (hX.2.1 s hs) (hY.2.1 s hs)
  · obtain ⟨w, hw, hXe⟩ := hX.2.2 i
    obtain ⟨w', hw', hYe⟩ := hY.2.2 i
    refine ⟨w + w', D.boundaryNormalization.add_mem hw hw', ?_⟩
    rw [Derivation.add_apply, hXe, hYe]; ring

theorem isFoliationLogDerivation_sum {ι : Type*} (s : Finset ι) (X : ι → Derivation k E E) (h : ∀ j ∈ s, IsFoliationLogDerivation D (X j)) :
    IsFoliationLogDerivation D (∑ j ∈ s, X j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Foliation.AllRanks.Local.LieAlgebroid.isFoliationLogDerivation_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Foliation.AllRanks.Local.LieAlgebroid.isFoliationLogDerivation_add (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem apply_boundary_div_mem_boundaryNormalization {X : Derivation k E E} (hX : IsFoliationLogDerivation D X) (i : Fin D.numBoundary) : X (D.n i) / D.n i ∈ D.boundaryNormalization := by
  obtain ⟨w, hw, he⟩ := hX.2.2 i
  by_cases hn : D.n i = 0
  · rw [hn, div_zero]; exact D.boundaryNormalization.zero_mem
  · rw [he, mul_div_cancel_left₀ _ hn]; exact hw

theorem isResidue_apply_of_isResidueDerivation {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {X : Derivation k E E} (hX : IsFoliationLogDerivation D X)
    {δ : Derivation k Ω Ω} (hδ : IsResidueDerivation D X δ) {z : E} {w : Ω} (h : IsResidue D z w) : IsResidue D (X z) (δ w) := by
  have hz := mem_boundaryNormalization_of_isResidue hv h
  obtain ⟨w', hw'⟩ := exists_isResidue hv (hX.2.1 z hz)
  rw [hδ.2 z hz w w' h hw']
  exact hw'

theorem isResidueDerivation_unique [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {F : MonomialFrame D.residueField} (hstd : IsStandardFramedSetup D.residueField F)
    {X : Derivation k E E} (hX : IsFoliationLogDerivation D X) {δ δ' : Derivation k Ω Ω} (hδ : IsResidueDerivation D X δ)
    (hδ' : IsResidueDerivation D X δ') : δ = δ' :=
  Foliation.AllRanks.Local.LieAlgebroid.boundedDerivation_eq_of_apply_ρ_eq D hstd hδ.1 hδ'.1 fun a =>
    isResidue_unique hv (Foliation.AllRanks.Local.LieAlgebroid.isResidue_apply_of_isResidueDerivation hv hX hδ (isResidue_coe_A hv a)) (Foliation.AllRanks.Local.LieAlgebroid.isResidue_apply_of_isResidueDerivation hv hX hδ' (isResidue_coe_A hv a))

end Foliation.AllRanks.Local.LieAlgebroid
