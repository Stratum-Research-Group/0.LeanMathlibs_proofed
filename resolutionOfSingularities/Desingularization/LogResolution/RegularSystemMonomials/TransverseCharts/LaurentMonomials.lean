import Desingularization.LogResolution.RegularSystemMonomials.LogChartPredicates
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

namespace TransverseCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (a + b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ≠ 0 := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  exact Units.ne_zero _

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (a - b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b := by
  rw [eq_div_iff (laurentMonomial_ne_zero e b), ← laurentMonomial_add, sub_add_cancel]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e 0 = 1 := by
  simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (n • a) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_nsmul, pow_zero]; exact laurentMonomial_zero e
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

theorem laurentMonomial_mem_of_mem_monoid {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0
    rw [laurentMonomial_zero]
    exact R.one_mem
  · have hmem : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
    exact hmem.1

theorem mul_mem_spanIn_singleton {R : Subalgebra k K} {x m : K} (hx : x ∈ R) : x * m ∈ _root_.Desingularization.LogRegularModels.spanIn R {m} := by
  exact Submodule.mem_span_singleton.2 ⟨⟨x, hx⟩, rfl⟩

theorem isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x / y) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨?_, div_ne_zero hx2 hy2, ?_⟩
  · rw [div_eq_mul_inv]
    exact R.mul_mem hx1 hy3
  · rw [inv_div, div_eq_mul_inv]
    exact R.mul_mem hy1 hx3

theorem exists_eq_sub_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (a : Fin r → ℤ) : ∃ a1 ∈ Q, ∃ a2 ∈ Q, a = a1 - a2 := by
  have h : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by
    rw [hQ]
    exact AddSubgroup.mem_top a
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, (sub_zero x).symm⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, (sub_zero 0).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨x1, hx1, x2, hx2, rfl⟩ := hx
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := hy
    exact ⟨x1 + y1, Q.add_mem hx1 hy1, x2 + y2, Q.add_mem hx2 hy2, by abel⟩
  | neg x _ hx =>
    obtain ⟨x1, hx1, x2, hx2, rfl⟩ := hx
    exact ⟨x2, hx2, x1, hx1, (neg_sub x1 x2)⟩

theorem mem_monoid_of_laurentMonomial_mem (hMF : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) (hEI : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnitExponentZero k) {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R)
    (hπ : π R ⊆ R) (C : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) {b : Fin C.r → ℤ} (hb : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e b ∈ R) : b ∈ C.Q := by
  obtain ⟨a₀, _, hn, hrad⟩ := C.bdry
  obtain ⟨b1, hb1, b2, hb2, rfl⟩ := exists_eq_sub_of_closure_eq_top C.gen b
  have hmon : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (b1 - b2) ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
    refine ⟨hb, laurentMonomial_ne_zero _ _, ?_⟩
    intro f hf
    have hf' : f ∈ _root_.Desingularization.LogRegularModels.radical R (π R) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
    rw [hrad] at hf'
    obtain ⟨hfR, n, hn'⟩ := hf'
    obtain ⟨N, hN⟩ := hn b1 hb1
    obtain ⟨⟨r, hr⟩, hr'⟩ := Submodule.mem_span_singleton.1 hn'
    have hfn : f ^ n = r * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a₀ := hr'.symm
    refine ⟨hfR, n * N, ?_⟩
    have hexp : N • a₀ - b1 + b2 + (b1 - b2) = N • a₀ := by abel
    have heq : f ^ (n * N) = (r ^ N * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (N • a₀ - b1 + b2)) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (b1 - b2) := by
      rw [mul_assoc, ← laurentMonomial_add, hexp, laurentMonomial_nsmul, pow_mul, hfn, mul_pow]
    rw [heq]
    exact mul_mem_spanIn_singleton (R.mul_mem (R.pow_mem hr N) (laurentMonomial_mem_of_mem_monoid C (C.Q.add_mem hN hb2)))
  obtain ⟨a, haQ, hU⟩ := hMF K π R hR C _ hmon
  rw [← laurentMonomial_sub] at hU
  have h0 := hEI K π R hR C _ hU
  rw [sub_eq_zero.1 h0]
  exact haQ

theorem nonUnits_eq_spanIn (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {R ξ : Subalgebra k K} (hξ : ξ ∈ _root_.Desingularization.LogRegularModels.spec R) {S : Set K}
    (hcl : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R = _root_.Desingularization.LogRegularModels.spanIn R S) : _root_.Desingularization.LogRegularModels.nonUnits ξ = _root_.Desingularization.LogRegularModels.spanIn ξ S := by
  obtain ⟨hloc, hRξ, hfrac⟩ := hB.spec_iff.1 hξ
  have hcl' : ∀ f, f ∈ _root_.Desingularization.LogRegularModels.spanIn R S ↔ f ∈ R ∧ f ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := by
    intro f
    rw [← hcl]
    exact ⟨fun h => ⟨h.1, h.2 hRξ⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨a, haR, b, _, hbU, rfl⟩ := hfrac x hx.1
    have hna : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ a := fun haU => hx.2 (isUnitIn_div haU hbU)
    have haS : a ∈ _root_.Desingularization.LogRegularModels.spanIn R S := (hcl' a).2 ⟨haR, hRξ haR, hna⟩
    have haS' : a ∈ _root_.Desingularization.LogRegularModels.spanIn ξ S :=
      Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.spanIn_mono hRξ S haS
    rw [div_eq_inv_mul]
    exact Submodule.smul_mem (Submodule.span ξ S) (⟨b⁻¹, hbU.2.2⟩ : ξ) haS'
  · have h1 : _root_.Desingularization.LogRegularModels.spanIn ξ S ⊆ _root_.Desingularization.LogRegularModels.spanIn ξ (_root_.Desingularization.LogRegularModels.nonUnits ξ) :=
      Submodule.span_mono (fun s hs => ((hcl' s).1 (Submodule.subset_span hs)).2)
    rw [hB.nonU_add hloc] at h1
    exact h1

theorem spanIn_singleton_eq_of_associated {R : Subalgebra k K} {g m u : K} (hu : u ∈ R) (hu' : u⁻¹ ∈ R) (hu0 : u ≠ 0)
    (hg : g = u * m) : _root_.Desingularization.LogRegularModels.spanIn R {g} = _root_.Desingularization.LogRegularModels.spanIn R {m} := by
  subst hg
  show ((Submodule.span R {u * m} : Submodule R K) : Set K) = ((Submodule.span R {m} : Submodule R K) : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.mem_span_singleton.2 ⟨⟨u, hu⟩, rfl⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.mem_span_singleton.2 ⟨⟨u⁻¹, hu'⟩, ?_⟩
    show u⁻¹ * (u * m) = m
    rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]

end TransverseCharts
open TransverseCharts

theorem existsLogChartOfTransverseCut (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.LogResolution.RegularSystemMonomials.ExistsLogChartOfTransverseCut k := by
  intro K _ _ π ξ R c g hR hξ hg hg0 hπ hT
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hMF := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k
  have hEI := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialUnitExponentZero k
  have hNear := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsLogChartNearPoint k
  obtain ⟨C, b, hsnc, hcl⟩ := hT
  have hspanR : ∀ f ∈ _root_.Desingularization.LogRegularModels.spanIn R {g}, f ∈ R := by
    intro f hf
    obtain ⟨⟨r, hr⟩, rfl⟩ := Submodule.mem_span_singleton.1 hf
    exact R.mul_mem hr hg
  have hπR : π R ⊆ R := by
    rw [hπ]
    exact hspanR
  have hgmon : g ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
    refine ⟨hg, hg0, ?_⟩
    intro f hf
    exact ⟨hπR hf, 1, by rw [pow_one, ← hπ]; exact hf⟩
  obtain ⟨a, haQ, hu⟩ := hMF K π R hR C g hgmon
  generalize hu_def : g / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a = u at hu
  have hgu : g = u * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a := by
    rw [← hu_def, div_mul_cancel₀ _ (laurentMonomial_ne_zero C.e a)]
  obtain ⟨huR, hu0, huiR⟩ := hu
  obtain ⟨A0, hA0, hRA0⟩ := id hR
  have hTfin : ({g, u, u⁻¹} : Set K).Finite := Set.toFinite _
  have hTsub : ({g, u, u⁻¹} : Set K) ⊆ R := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hg
    · exact huR
    · exact huiR
  obtain ⟨s, hsA0, hsU, hTs⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isUnitIn_subset_away hRA0 hTfin hTsub
  obtain ⟨hA1, hspec1⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hA0 hsA0 hsU.2.1
  have hRA1 : R ∈ _root_.Desingularization.LogRegularModels.spec (away A0 s) := by
    rw [hspec1]
    exact ⟨hRA0, hsU⟩
  have hgA1 : g ∈ away A0 s := hTs (by simp)
  have huA1 : u ∈ away A0 s := hTs (by simp)
  have huiA1 : u⁻¹ ∈ away A0 s := hTs (by simp)
  have hπ' : π R = principalIdeal g R := hπ
  let C' : _root_.Desingularization.LogRegularModels.LogCoordinates R (principalIdeal g R) :=
    { C with bdry := by rw [← hπ']; exact C.bdry }
  obtain ⟨s2, hs2A1, hs2U, a₀₁, hchart⟩ := hNear K (principalIdeal g) (away A0 s) R hA1 hRA1
    ⟨{g}, Set.finite_singleton g, Set.singleton_subset_iff.2 hgA1, fun _ _ => rfl⟩ C'
  obtain ⟨hAff, hfg, hsat, hgen, het, hlin, _, hn01, hrad01⟩ := hchart
  obtain ⟨_, hspec2⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hA1 hs2A1 hs2U.2.1
  have hRA2 : R ∈ _root_.Desingularization.LogRegularModels.spec (away (away A0 s) s2) := by
    rw [hspec2]
    exact ⟨hRA1, hs2U⟩
  have hle12 : away A0 s ≤ away (away A0 s) s2 := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_away _ _
  have hleR' : ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec (away (away A0 s) s2), away (away A0 s) s2 ≤ R' :=
    fun R' hR' => (hB.spec_iff.1 hR').2.1
  have hrad_a : ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec (away (away A0 s) s2),
      _root_.Desingularization.LogRegularModels.radical R' (principalIdeal g R') = _root_.Desingularization.LogRegularModels.radical R' {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a} := by
    intro R' hR'
    have h1 : principalIdeal g R' = _root_.Desingularization.LogRegularModels.spanIn R' {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a} :=
      spanIn_singleton_eq_of_associated (hleR' R' hR' (hle12 huA1)) (hleR' R' hR' (hle12 huiA1)) hu0 hgu
    rw [h1]
    unfold _root_.Desingularization.LogRegularModels.radical _root_.Desingularization.LogRegularModels.spanIn
    rw [Submodule.span_eq]
  have hn_a : ∀ a' ∈ C.Q, ∃ n : ℕ, n • a - a' ∈ C.Q := by
    have hr := hrad01 R hRA2
    rw [hrad_a R hRA2] at hr
    have hlmR : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ R := laurentMonomial_mem_of_mem_monoid C haQ
    have hmem : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ _root_.Desingularization.LogRegularModels.radical R {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a} :=
      ⟨hlmR, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    rw [hr] at hmem
    obtain ⟨_, M, hM⟩ := hmem
    obtain ⟨⟨t, ht⟩, htM⟩ := Submodule.mem_span_singleton.1 hM
    have htM' : t * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a₀₁ = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ^ M := htM
    have hMQ : M • a - a₀₁ ∈ C.Q := by
      apply mem_monoid_of_laurentMonomial_mem hMF hEI hR hπR C
      rw [laurentMonomial_sub, laurentMonomial_nsmul, ← htM',
        mul_div_cancel_right₀ _ (laurentMonomial_ne_zero _ _)]
      exact ht
    intro a' ha'
    obtain ⟨n, hn⟩ := hn01 a' ha'
    refine ⟨n * M, ?_⟩
    have hsplit : (n * M) • a - a' = n • (M • a - a₀₁) + (n • a₀₁ - a') := by
      rw [mul_smul, smul_sub]
      abel
    rw [hsplit]
    exact C.Q.add_mem (AddSubmonoid.nsmul_mem _ hMQ n) hn
  refine ⟨away (away A0 s) s2, C.r, C.c, C.d, C.e, C.Q, C.y, C.W, a, b,
    ⟨hAff, hfg, hsat, hgen, het, hlin, haQ, hn_a, hrad_a⟩, hRA2, hsnc, ?_, hMF K π R hR C, hcl,
    nonUnits_eq_spanIn hB hξ hcl⟩
  rw [hu_def]
  exact ⟨hle12 huA1, hu0, hle12 huiA1⟩

end Desingularization.LogResolution.RegularSystemMonomials
