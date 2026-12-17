import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_isNormalAffineChart_mem_spec_subset {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA, Set.subset_biUnion_of_mem (u := fun A => spec A) hA⟩

theorem isChartPoint_of_mem {V : PointSpace k K} (hV : IsNormalVariety V) {R : Subalgebra k K} (hR : R ∈ V) : IsChartPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := exists_isNormalAffineChart_mem_spec_subset hV hR
  exact ⟨A, hA, hRA⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem a.2 hx

theorem spanIn_singleton_one (R : Subalgebra k K) : spanIn R {(1:K)} = (R : Set K) := by
  ext x
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩

theorem isCoherentIdeal_apply_subset {W : PointSpace k K} {J : IdealSheaf k K} (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_mem_spec_subset hW hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAW
  rw [hS R hRA]
  exact spanIn_subset_of_subset (fun x hx => le_of_mem_spec hRA (hSA hx))

theorem pullback_apply_subset {X : PointSpace k K} {J : IdealSheaf k K} (hX : IsNormalVariety X) (hJ : IsCoherentIdeal X J) (R : Subalgebra k K) :
    pullback X J R ⊆ R := by
  apply spanIn_subset_of_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (isCoherentIdeal_apply_subset hX hJ hR₀ hf)

theorem one_mem_boundaryMonoid_pullback {X : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π₀) (R : Subalgebra k K) :
    (1 : K) ∈ boundaryMonoid (pullback X π₀) R := by
  refine ⟨R.one_mem, one_ne_zero, fun f hf => ⟨pullback_apply_subset hX hπ R hf, 1, ?_⟩⟩
  rw [spanIn_singleton_one, pow_one]
  exact pullback_apply_subset hX hπ R hf

theorem isCoherentIdeal_unitIdeal (W : PointSpace k K) : IsCoherentIdeal W (unitIdeal : IdealSheaf k K) := by
  intro A _ _
  refine ⟨{1}, Set.finite_singleton 1, ?_, ⟨1, rfl, one_ne_zero⟩, fun R _ => (spanIn_singleton_one R).symm⟩
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact A.one_mem

theorem mem_spanIn_of_one_mem {R : Subalgebra k K} {S : Set K} (h1 : (1:K) ∈ spanIn R S) {x : K} (hx : x ∈ R) :
    x ∈ spanIn R S := by
  have : x = (⟨x, hx⟩ : R) • (1:K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ h1

theorem isMonomialIdealAt_unitIdeal {X : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π₀) (R : Subalgebra k K) :
    IsMonomialIdealAt (pullback X π₀) unitIdeal R := by
  apply Set.Subset.antisymm
  · intro x hx
    have h1 : (1:K) ∈ spanIn R ((unitIdeal : IdealSheaf k K) R ∩ boundaryMonoid (pullback X π₀) R) :=
      Submodule.subset_span (show (1:K) ∈ (unitIdeal : IdealSheaf k K) R ∩ boundaryMonoid (pullback X π₀) R from ⟨R.one_mem, one_mem_boundaryMonoid_pullback hX hπ R⟩)
    exact mem_spanIn_of_one_mem h1 hx
  · exact spanIn_subset_of_subset (fun x hx => hx.1)

theorem normalizedBlowupChart_singleton_one (hB : ChartAxioms k) {R : Subalgebra k K} (hR : IsChartPoint R) : normalizedBlowupChart R {(1:K)} 1 = R := by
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
  unfold normalizedBlowupChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization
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

theorem normalizedBlowup_unitIdeal (hN : NormalizedBlowupProperties k) (hB : ChartAxioms k) {V : PointSpace k K} (hV : IsNormalVariety V) :
    normalizedBlowup V (unitIdeal : IdealSheaf k K) = V := by
  ext R'
  constructor
  · intro h
    obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := id h
    have hRpt : IsChartPoint R := isChartPoint_of_mem hV hR
    obtain ⟨s, hs, -, hspec⟩ := (hN.at_pt hV (isCoherentIdeal_unitIdeal V) hR (S := {(1:K)}) (spanIn_singleton_one R).symm).mp ⟨h, hdom.1⟩
    rw [Set.mem_singleton_iff.mp hs, normalizedBlowupChart_singleton_one hB hRpt] at hspec
    have hloc : IsLocalSubalgebra R' := (hB.spec_iff.mp hspec).1
    have hRl : IsLocalSubalgebra R := (hB.pt hRpt).1
    obtain ⟨R₀, -, huniq⟩ := hB.centre hloc hdom.1
    have e1 := huniq R' ⟨hspec, le_rfl, subset_rfl⟩
    have e2 := huniq R ⟨hB.self hRl, hdom⟩
    rw [e1, ← e2]
    exact hR
  · intro hR
    exact (hN.of_princ hV (isCoherentIdeal_unitIdeal V) hR).mpr ⟨1, (spanIn_singleton_one R').symm⟩

theorem isLogBlowup_refl (hN : NormalizedBlowupProperties k) (hB : ChartAxioms k) {X : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X)
    (hπ : IsCoherentIdeal X π₀) {V : PointSpace k K} (hV : IsNormalVariety V) : IsLogBlowup (pullback X π₀) V V :=
  ⟨unitIdeal, isCoherentIdeal_unitIdeal V, fun R _ => isMonomialIdealAt_unitIdeal hX hπ R, (normalizedBlowup_unitIdeal hN hB hV).symm⟩

theorem mem_normalizedBlowup_of_one_mem (hN : NormalizedBlowupProperties k) {V : PointSpace k K} {J : IdealSheaf k K} (hV : IsNormalVariety V) (hJ : IsCoherentIdeal V J)
    {R : Subalgebra k K} (hR : R ∈ V) (h1 : (1:K) ∈ J R) : R ∈ normalizedBlowup V J := by
  refine (hN.of_princ hV hJ hR).mpr ⟨1, ?_⟩
  rw [spanIn_singleton_one]
  apply Set.Subset.antisymm (isCoherentIdeal_apply_subset hV hJ hR)
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_mem_spec_subset hV hR
  obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAW
  rw [hS R hRA] at h1 ⊢
  intro x hx
  exact mem_spanIn_of_one_mem h1 hx

theorem exists_dominates_of_mem_normalizedBlowup {V : PointSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup V J) :
    ∃ R ∈ V, Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := h
  exact ⟨R, hR, hdom⟩

theorem isLocalSubalgebra_of_mem_normalizedBlowup (hB : ChartAxioms k) {V : PointSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup V J) :
    IsLocalSubalgebra R' := by
  obtain ⟨R, -, -, -, -, A, -, hA, -⟩ := h
  exact (hB.spec_iff.mp hA).1

noncomputable def orderLatticeOfComponents (π : IdealSheaf k K) (S : Set (Subalgebra k K)) (M : Set K) : AddSubgroup (S → ℤ) :=
  AddSubgroup.closure ((fun m (ξ : S) => ord π ξ.1 m) '' M)

theorem monomialLattice_eq_orderLatticeOfComponents (V : PointSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) :
    monomialLattice V π R = orderLatticeOfComponents π (components V π R) (boundaryMonoid π R) := rfl

theorem orderLatticeOfComponents_le_of_ord_eq {π : IdealSheaf k K} {S : Set (Subalgebra k K)} {M M' : Set K}
    (h : ∀ m' ∈ M', ∃ m ∈ M, ∀ ξ ∈ S, ord π ξ m' = ord π ξ m) : orderLatticeOfComponents π S M' ≤ orderLatticeOfComponents π S M := by
  rw [orderLatticeOfComponents, AddSubgroup.closure_le]
  rintro _ ⟨m', hm', rfl⟩
  obtain ⟨m, hm, he⟩ := h m' hm'
  have : (fun (ξ : S) => ord π ξ.1 m') = (fun (ξ : S) => ord π ξ.1 m) := funext fun ξ => he ξ.1 ξ.2
  show (fun (ξ : S) => ord π ξ.1 m') ∈ _
  rw [this]
  exact AddSubgroup.subset_closure ⟨m, hm, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction
