import Foliation.Curves.GlobalStep.ValuationChartDataAndLocalProps
import Foliation.Curves.GlobalStep.OverlapPrincipalGenerators
import Foliation.Curves.GlobalStep.InvertibleIdealsInvariant

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section alg
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem nsmul_le_valuation_of_mem_pow (μ : AddValuation L (WithTop ℤ)) (A' : Subalgebra k L) (hA : ∀ x ∈ A', 0 ≤ μ x)
    (P : Submodule A' L) (b : WithTop ℤ) (hP : ∀ x ∈ P, b ≤ μ x) : ∀ m : ℕ, ∀ x ∈ P ^ m, m • b ≤ μ x := by
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [zero_nsmul]
    exact hA _ a.2
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun y z hy hz => ?_)
    · rw [AddValuation.map_mul, succ_nsmul]
      exact add_le_add (ih y hy) (hP z hz)
    · exact le_trans (le_min hy hz) (AddValuation.map_add μ _ _)

theorem valuation_le_of_mem_span_singleton (μ : AddValuation L (WithTop ℤ)) (A' : Subalgebra k L) (hA : ∀ x ∈ A', 0 ≤ μ x)
    (y : L) : ∀ x ∈ Submodule.span A' {y}, μ y ≤ μ x := by
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  show μ y ≤ μ ((a : L) * y)
  rw [AddValuation.map_mul]
  exact le_add_of_nonneg_left (hA _ a.2)

end alg

section val
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem valuation_eq_zero_of_isUnitIn {ν : AddValuation K (WithTop ℤ)} {R : Subalgebra k K} (h : ValuationDominates ν (R : Set K)) {u : K}
    (hu : IsUnitIn R u) : ν u = 0 := by
  obtain ⟨hu1, hu0, hu2⟩ := hu
  have a := (h u hu1).1
  have b := (h _ hu2).1
  obtain ⟨n, hn, hi⟩ := addValuation_inv_eq_neg ν hu0
  rw [hn] at a; rw [hi] at b
  have h1 : (0 : ℤ) ≤ n := by exact_mod_cast a
  have h2 : (0 : ℤ) ≤ -n := by exact_mod_cast b
  have : n = 0 := by omega
  rw [hn, this]; rfl

theorem valuation_le_of_mem_spanIn_singleton {ν : AddValuation K (WithTop ℤ)} {R : Subalgebra k K} (h : ValuationDominates ν (R : Set K)) {y x : K}
    (hx : x ∈ spanIn R {y}) : ν y ≤ ν x := by
  unfold spanIn at hx
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
  obtain ⟨a, rfl⟩ := hx
  show ν y ≤ ν ((a : K) * y)
  rw [AddValuation.map_mul]
  exact le_add_of_nonneg_left (h _ a.2).1

theorem exists_valuation_le_of_mem_spanIn {ν : AddValuation K (WithTop ℤ)} {R : Subalgebra k K} (h : ValuationDominates ν (R : Set K)) {r : ℕ}
    (f : Fin r → K) {x : K} (hx0 : x ≠ 0) (hx : x ∈ spanIn R (Set.range f)) : ∃ i, ν (f i) ≤ ν x := by
  by_contra hne
  push Not at hne
  have hxt : ν x ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hx0
  have key : ∀ y ∈ Submodule.span R (Set.range f), ν x < ν y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hne i
    | zero => rw [AddValuation.map_zero]; exact lt_top_iff_ne_top.2 hxt
    | add y z _ _ hy hz => exact lt_of_lt_of_le (lt_min hy hz) (AddValuation.map_add ν _ _)
    | smul a y _ hy =>
      show ν x < ν ((a : K) * y)
      rw [AddValuation.map_mul]
      exact lt_of_lt_of_le hy (le_add_of_nonneg_left (h _ a.2).1)
  exact lt_irrefl _ (key x hx)

theorem isNormalizedValuationOf_nonnegSubalgebraOfAddValuation (ν : AddValuation K (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hs : ∀ n : ℤ, ∃ f : K, ν f = (n : WithTop ℤ)) :
    IsNormalizedValuationOf ν ((nonnegSubalgebraOfAddValuation ν hk : Subalgebra k K) : Set K) :=
  ⟨rfl, hs⟩

theorem centre_unique_on_variety {X : Model k K} (hX : IsNormalVariety X) {ν : AddValuation K (WithTop ℤ)}
    (hk : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) {S₁ S₂ R₁ R₂ : Subalgebra k K}
    (h1 : ValuationDominates ν (S₁ : Set K)) (h2 : ValuationDominates ν (S₂ : Set K)) (hR₁ : R₁ ∈ X) (hR₂ : R₂ ∈ X)
    (d1 : Dominates S₁ R₁) (d2 : Dominates S₂ R₂) : R₁ = R₂ :=
  hX.2 R₁ hR₁ R₂ hR₂ (nonnegSubalgebraOfAddValuation ν hk) (mem_or_inv_mem_nonnegSubalgebraOfAddValuation ν hk)
    (Seeing.dominates_trans (nonnegSubalgebraOfAddValuation_dominates ν hk h1) d1) (Seeing.dominates_trans (nonnegSubalgebraOfAddValuation_dominates ν hk h2) d2)

end val

section centre
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem exists_centre_on_firstBlowup (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingBlowupData D X W β) {ν : AddValuation K (WithTop ℤ)}
    (hk : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) (hs : ∀ n : ℤ, ∃ f : K, ν f = (n : WithTop ℤ))
    {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ G.pairData.chiNonnegPart₀) (hν : ValuationDominates ν (R₀ : Set K)) :
    ∃ R' ∈ G.mergeBlowup, ValuationDominates ν (R' : Set K) ∧ Dominates R' R₀ := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hJ₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.1
  obtain ⟨hW₀v, -⟩ := isFrameBlowupModel_isVariety_modif hWv (⟨_, hJ₀, rfl⟩ : IsFrameBlowupModel W β G.pairData.normalizedBlowup₀)
  have hVχo : IsOpenSubspace G.pairData.chiNonnegPart₀ G.pairData.normalizedBlowup₀ := GluingDivisorData.isOpenIn_chiNonnegPart₀ hX hF G.pairData
  have hVχv : IsNormalVariety G.pairData.chiNonnegPart₀ := (ChartProperties.normalVarietyProperties k).openVar K _ _ hW₀v hVχo ⟨R₀, hR₀⟩
  obtain ⟨haI, -, hanbl, -⟩ := G.mergeBlowupIsNormalizedBlowupOfChiPart
  have hV01eq : G.mergeBlowup = normalizedBlowup G.pairData.chiNonnegPart₀ G.mergeCentre := hanbl.symm
  have hmod := ((ChartProperties.normalizedBlowupChartDescription k).var hVχv haI).2.1
  obtain ⟨R', hR', hdO⟩ := hmod.2 (nonnegSubalgebraOfAddValuation ν hk) (mem_or_inv_mem_nonnegSubalgebraOfAddValuation ν hk)
    ⟨R₀, hR₀, nonnegSubalgebraOfAddValuation_dominates ν hk hν⟩
  have hνR' : ValuationDominates ν (R' : Set K) := valuationDominates_of_dominates'' (isNormalizedValuationOf_nonnegSubalgebraOfAddValuation ν hk hs) hdO
  obtain ⟨R₀', hR₀', hd'⟩ := hmod.1 R' hR'
  have heq : R₀' = R₀ := centre_unique_on_variety hVχv hk hνR' hν hR₀' hR₀ hd' ⟨le_rfl, subset_rfl⟩
  refine ⟨R', hV01eq ▸ hR', hνR', heq ▸ hd'⟩

end centre

end Foliation.Curves.GlobalStep
