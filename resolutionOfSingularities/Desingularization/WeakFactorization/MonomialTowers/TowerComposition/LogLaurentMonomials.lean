import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.Domination
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.TowerComposition
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def logLaurentMonomial {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (b : Fin C.r → ℤ) : K :=
  ((∏ i, C.e i ^ b i : Kˣ) : K)

theorem logLaurentMonomial_add {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (b c : Fin C.r → ℤ) :
    logLaurentMonomial C (b + c) = logLaurentMonomial C b * logLaurentMonomial C c := by
  simp only [logLaurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem logLaurentMonomial_nsmul {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (n : ℕ) (b : Fin C.r → ℤ) :
    logLaurentMonomial C (n • b) = logLaurentMonomial C b ^ n := by
  induction n with
  | zero => simp [logLaurentMonomial]
  | succ n ih => rw [succ_nsmul, logLaurentMonomial_add, ih, pow_succ]

theorem logMonomial_eq_logLaurentMonomial {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (a : Fin C.r → ℕ) :
    monomial C a = logLaurentMonomial C (fun i => (a i : ℤ)) := by
  simp [monomial, logLaurentMonomial, Units.coe_prod]

theorem logLaurentMonomial_ne_zero {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (b : Fin C.r → ℤ) : logLaurentMonomial C b ≠ 0 := by
  exact Units.ne_zero _

theorem logLaurentMonomial_mem {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C) (b : Fin C.r → ℤ)
    (hb : ∀ i, 0 ≤ b i) : logLaurentMonomial C b ∈ R := by
  unfold SncCoordinates at hC
  have hbQ : b ∈ C.Q := (hC b).mpr hb
  by_cases h0 : b = 0
  · subst h0
    simp [logLaurentMonomial]
  · have hnu : logLaurentMonomial C b ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inl ⟨b, hbQ, h0, rfl⟩)
    exact hnu.1

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

private theorem idealSheaf_subset_of_sncSpace {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X) :
    π R ⊆ (R : Set K) := by
  obtain ⟨hN, hCoh, -, -⟩ := hX
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hN
  have hR' := hR
  rw [hXs] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hR'
  have hsub : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXs]; exact Set.subset_biUnion_of_mem hA
  obtain ⟨S, -, hSA, -, hS⟩ := hCoh A (hs A hA) hsub
  obtain ⟨p, hp, hRp⟩ := hRA
  have hAR : (A : Set K) ⊆ R := by
    intro x hx
    rw [hRp]
    exact Algebra.subset_adjoin (Or.inl hx)
  rw [hS R ⟨p, hp, hRp⟩]
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hAR (hSA hy)
  | zero => exact R.zero_mem
  | add _ _ _ _ h1 h2 => exact R.add_mem h1 h2
  | smul r _ _ h =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem r.2 h

theorem logMonomial_mem_monomials {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hC : SncCoordinates C) (a : Fin C.r → ℕ) : monomial C a ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  have hπ : π R ⊆ (R : Set K) := idealSheaf_subset_of_sncSpace hX hR
  have hC' := hC
  unfold SncCoordinates at hC'
  set b : Fin C.r → ℤ := fun i => (a i : ℤ) with hbdef
  have hb : ∀ i, 0 ≤ b i := fun i => Int.natCast_nonneg _
  have hbQ : b ∈ C.Q := (hC' b).mpr hb
  rw [logMonomial_eq_logLaurentMonomial]
  refine ⟨logLaurentMonomial_mem C hC b hb, logLaurentMonomial_ne_zero C b, ?_⟩
  intro f hf
  obtain ⟨a₀, ha₀, hsub, hrad⟩ := C.bdry
  have hfr : f ∈ _root_.Desingularization.LogRegularModels.radical R (π R) :=
    ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hfr
  obtain ⟨-, N, hN⟩ := hfr
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hN
  obtain ⟨n, hn⟩ := hsub b hbQ
  have hnn : ∀ i, 0 ≤ (n • a₀ - b) i := (hC' _).mp hn
  have hu := logLaurentMonomial_mem C hC (n • a₀ - b) hnn
  have key : logLaurentMonomial C a₀ ^ n = logLaurentMonomial C (n • a₀ - b) * logLaurentMonomial C b := by
    rw [← logLaurentMonomial_nsmul, ← logLaurentMonomial_add, sub_add_cancel]
  have hr' : (r : K) * logLaurentMonomial C a₀ = f ^ N := hr
  refine ⟨hπ hf, N * n, Submodule.mem_span_singleton.mpr ⟨r ^ n * ⟨_, hu⟩, ?_⟩⟩
  rw [pow_mul, ← hr', mul_pow, key]
  show ((r ^ n * ⟨_, hu⟩ : R) : K) * _ = _
  push_cast
  ring

theorem isMonomialIdeal_of_eq_monomialHull {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P : LogMonomialPresentation π II R) (heq : II R = monomialHull π II R)
    (hE : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' (P.initialSize ∪ ⋃ j, P.size j))) : _root_.Desingularization.LogRegularModels.IsMonomialIdeal π II R := by
  set T := monomial P.coordinates '' (P.initialSize ∪ ⋃ j, P.size j) with hT
  have hII : II R = _root_.Desingularization.LogRegularModels.spanIn R T := heq.trans hE
  have h1 : T ⊆ II R ∩ _root_.Desingularization.LogRegularModels.monomials π R := by
    rintro x ⟨a, ha, rfl⟩
    refine ⟨?_, logMonomial_mem_monomials hX hR P.coordinates P.snc a⟩
    rw [hII]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  unfold _root_.Desingularization.LogRegularModels.IsMonomialIdeal
  apply Set.Subset.antisymm
  · intro x hx
    rw [hII] at hx
    exact Submodule.span_mono h1 hx
  · intro x hx
    have hle : Submodule.span R (II R ∩ _root_.Desingularization.LogRegularModels.monomials π R) ≤ Submodule.span R T :=
      Submodule.span_le.mpr (fun y hy => by
        have hy1 := hy.1
        rw [hII] at hy1
        exact hy1)
    rw [hII]
    exact hle hx

end Desingularization.WeakFactorization.MonomialTowers.TowerComposition
