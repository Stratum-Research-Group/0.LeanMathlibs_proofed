import Desingularization.SemistableReduction.LogChartAlgebra.LocalToricStructure
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_chart_of_mem {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A, Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA, Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec A) hA⟩

theorem isPoint_of_isNormalVariety {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) {R : Subalgebra k K} (hR : R ∈ V) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := exists_chart_of_mem hV hR
  exact ⟨A, hA, hRA⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem a.2 hx

theorem spanIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R {(1:K)} = (R : Set K) := by
  ext x
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩

theorem subset_of_isIdeal {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_chart_of_mem hW hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAW
  rw [hS R hRA]
  exact spanIn_subset (fun x hx => le_of_mem_spec hRA (hSA hx))

theorem pull_subset {X : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) (R : Subalgebra k K) :
    Desingularization.LogRegularModels.pullback X J R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (subset_of_isIdeal hX hJ hR₀ hf)

theorem one_mem_mono {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀) (R : Subalgebra k K) :
    (1 : K) ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R := by
  refine ⟨R.one_mem, one_ne_zero, fun f hf => ⟨pull_subset hX hπ R hf, 1, ?_⟩⟩
  rw [spanIn_one, pow_one]
  exact pull_subset hX hπ R hf

theorem isIdeal_oneIdeal (W : Desingularization.LogRegularModels.Model k K) : Desingularization.LogRegularModels.IsCoherentIdeal W (oneIdeal : Desingularization.LogRegularModels.IdealSheaf k K) := by
  intro A _ _
  refine ⟨{1}, Set.finite_singleton 1, ?_, ⟨1, rfl, one_ne_zero⟩, fun R _ => (spanIn_one R).symm⟩
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact A.one_mem

theorem mem_spanIn_of_one_mem {R : Subalgebra k K} {S : Set K} (h1 : (1:K) ∈ Desingularization.LogRegularModels.spanIn R S) {x : K} (hx : x ∈ R) :
    x ∈ Desingularization.LogRegularModels.spanIn R S := by
  have : x = (⟨x, hx⟩ : R) • (1:K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ h1

theorem isMonomialIdeal_oneIdeal {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀) (R : Subalgebra k K) :
    Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback X π₀) oneIdeal R := by
  apply Set.Subset.antisymm
  · intro x hx
    have h1 : (1:K) ∈ Desingularization.LogRegularModels.spanIn R ((oneIdeal : Desingularization.LogRegularModels.IdealSheaf k K) R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R) :=
      Submodule.subset_span (show (1:K) ∈ (oneIdeal : Desingularization.LogRegularModels.IdealSheaf k K) R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R from ⟨R.one_mem, one_mem_mono hX hπ R⟩)
    exact mem_spanIn_of_one_mem h1 hx
  · exact spanIn_subset (fun x hx => hx.1)

theorem normalizedBlowupChart_one (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : IsPoint R) : normalizedBlowupChart R {(1:K)} 1 = R := by
  have hn : IsNormal R := (hB.pt hR).2.1
  have h1 : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / 1) '' {(1:K)}) = R := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact hx
      · rw [Set.mem_singleton_iff.mp hy]
        show (1:K) / 1 ∈ R
        rw [div_one]
        exact R.one_mem
    · intro x hx
      exact Algebra.subset_adjoin (Or.inl hx)
  unfold normalizedBlowupChart Desingularization.LogRegularModels.normalization
  rw [h1]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    exact hn x hx
  · intro x hx
    apply Algebra.subset_adjoin
    show IsIntegral R x
    have := isIntegral_algebraMap (R := R) (A := K) (x := ⟨x, hx⟩)
    simpa using this

theorem normalizedBlowup_oneIdeal (hN : NormalizedBlowupChartDescription k) (hB : SubalgebraSpectrumProperties k) {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) :
    Desingularization.LogRegularModels.normalizedBlowup V (oneIdeal : Desingularization.LogRegularModels.IdealSheaf k K) = V := by
  ext R'
  constructor
  · intro h
    obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := id h
    have hRpt : IsPoint R := isPoint_of_isNormalVariety hV hR
    obtain ⟨s, hs, -, hspec⟩ := (hN.at_pt hV (isIdeal_oneIdeal V) hR (S := {(1:K)}) (spanIn_one R).symm).mp ⟨h, hdom.1⟩
    rw [Set.mem_singleton_iff.mp hs, normalizedBlowupChart_one hB hRpt] at hspec
    have hloc : IsLocalSubalgebra R' := (hB.spec_iff.mp hspec).1
    have hRl : IsLocalSubalgebra R := (hB.pt hRpt).1
    obtain ⟨R₀, -, huniq⟩ := hB.centre hloc hdom.1
    have e1 := huniq R' ⟨hspec, le_rfl, subset_rfl⟩
    have e2 := huniq R ⟨hB.self hRl, hdom⟩
    rw [e1, ← e2]
    exact hR
  · intro hR
    exact (hN.of_princ hV (isIdeal_oneIdeal V) hR).mpr ⟨1, (spanIn_one R').symm⟩

theorem isLogBlowup_refl (hN : NormalizedBlowupChartDescription k) (hB : SubalgebraSpectrumProperties k) {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀) {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) : IsLogBlowup (Desingularization.LogRegularModels.pullback X π₀) V V :=
  ⟨oneIdeal, isIdeal_oneIdeal V, fun R _ => isMonomialIdeal_oneIdeal hX hπ R, (normalizedBlowup_oneIdeal hN hB hV).symm⟩

theorem mem_normalizedBlowup_of_one_mem (hN : NormalizedBlowupChartDescription k) {V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J)
    {R : Subalgebra k K} (hR : R ∈ V) (h1 : (1:K) ∈ J R) : R ∈ Desingularization.LogRegularModels.normalizedBlowup V J := by
  refine (hN.of_princ hV hJ hR).mpr ⟨1, ?_⟩
  rw [spanIn_one]
  apply Set.Subset.antisymm (subset_of_isIdeal hV hJ hR)
  obtain ⟨A, hA, hRA, hAW⟩ := exists_chart_of_mem hV hR
  obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAW
  rw [hS R hRA] at h1 ⊢
  intro x hx
  exact mem_spanIn_of_one_mem h1 hx

theorem exists_dominates_of_mem_normalizedBlowup {V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ Desingularization.LogRegularModels.normalizedBlowup V J) :
    ∃ R ∈ V, Desingularization.LogRegularModels.Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := h
  exact ⟨R, hR, hdom⟩

theorem isLocalSubalgebra_of_mem_normalizedBlowup (hB : SubalgebraSpectrumProperties k) {V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ Desingularization.LogRegularModels.normalizedBlowup V J) :
    IsLocalSubalgebra R' := by
  obtain ⟨R, -, -, -, -, A, -, hA, -⟩ := h
  exact (hB.spec_iff.mp hA).1

noncomputable def orderLattice (π : Desingularization.LogRegularModels.IdealSheaf k K) (S : Set (Subalgebra k K)) (M : Set K) : AddSubgroup (S → ℤ) :=
  AddSubgroup.closure ((fun m (ξ : S) => ord π ξ.1 m) '' M)

theorem monomialLattice_eq_orderLattice (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) :
    monomialLattice V π R = orderLattice π (components V π R) (Desingularization.LogRegularModels.monomials π R) := rfl

theorem orderLattice_le_of_ord_eq {π : Desingularization.LogRegularModels.IdealSheaf k K} {S : Set (Subalgebra k K)} {M M' : Set K}
    (h : ∀ m' ∈ M', ∃ m ∈ M, ∀ ξ ∈ S, ord π ξ m' = ord π ξ m) : orderLattice π S M' ≤ orderLattice π S M := by
  rw [orderLattice, AddSubgroup.closure_le]
  rintro _ ⟨m', hm', rfl⟩
  obtain ⟨m, hm, he⟩ := h m' hm'
  have : (fun (ξ : S) => ord π ξ.1 m') = (fun (ξ : S) => ord π ξ.1 m) := funext fun ξ => he ξ.1 ξ.2
  show (fun (ξ : S) => ord π ξ.1 m') ∈ _
  rw [this]
  exact AddSubgroup.subset_closure ⟨m, hm, rfl⟩

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals
