import Foliation.Compat.Resolution.PerfectBaseField
import Foliation.Compat.Algebra.TorusCharacters
open scoped BigOperators
namespace Foliation.Compat.Algebra
open Desingularization.LogRegularModels Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem mem_map_algEquiv_iff (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (x : K) :
    x ∈ R.map (σ : K →ₐ[k] K) ↔ σ.symm x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    show σ.symm (σ y) ∈ R
    rwa [AlgEquiv.symm_apply_apply]
  · intro h
    exact ⟨σ.symm x, h, σ.apply_symm_apply x⟩
theorem isUnitIn_map_algEquiv_iff (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (x : K) :
    IsUnitIn (R.map (σ : K →ₐ[k] K)) x ↔ IsUnitIn R (σ.symm x) := by
  show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [mem_map_algEquiv_iff, mem_map_algEquiv_iff, map_inv₀]
  have hz : x ≠ 0 ↔ σ.symm x ≠ 0 := by
    constructor
    · intro h h0
      apply h
      simpa using congrArg σ h0
    · intro h h0
      apply h
      rw [h0, map_zero]
  rw [hz]
theorem map_algEquiv_mem_spec (hB : SubalgebraSpectrumProperties k) (σ : K ≃ₐ[k] K) (A R : Subalgebra k K) (h1 : ∀ x ∈ A, σ x ∈ A)
    (h2 : ∀ x ∈ A, σ.symm x ∈ A) (hR : R ∈ spec A) : R.map (σ : K →ₐ[k] K) ∈ spec A := by
  obtain ⟨hloc, hAR, hfrac⟩ := hB.spec_iff.mp hR
  apply hB.spec_iff.mpr
  constructor
  · intro x hx
    have hx' : σ.symm x ∈ R := (mem_map_algEquiv_iff σ R x).mp hx
    rcases hloc _ hx' with h | h
    · exact Or.inl ((isUnitIn_map_algEquiv_iff σ R x).mpr h)
    · right
      apply (isUnitIn_map_algEquiv_iff σ R (1 - x)).mpr
      have e : σ.symm (1 - x) = 1 - σ.symm x := by rw [map_sub, map_one]
      rw [e]
      exact h
  · refine And.intro ?_ ?_
    · intro a ha
      exact (mem_map_algEquiv_iff σ R a).mpr (hAR (h2 a ha))
    · intro x hx
      obtain ⟨a, ha, b, hb, hbu, hab⟩ := hfrac _ ((mem_map_algEquiv_iff σ R x).mp hx)
      refine ⟨σ a, h1 a ha, σ b, h1 b hb, ?_, ?_⟩
      · apply (isUnitIn_map_algEquiv_iff σ R (σ b)).mpr
        rw [AlgEquiv.symm_apply_apply]
        exact hbu
      · calc x = σ (σ.symm x) := (σ.apply_symm_apply x).symm
          _ = σ (a / b) := by rw [hab]
          _ = σ a / σ b := map_div₀ σ a b
theorem torus_map_mem_of_invariant (hG : GradingProperties k) {j : ℕ} {G : TorusGrading k K j} {A : Subalgebra k K} (hA : G.IsInvariant A)
    (σ : K ≃ₐ[k] K) (t : Fin j → kˣ) (hσ : ∀ l, ∀ f ∈ G.pc l, σ f = algebraMap k K (torusCharacter t l) * f) :
    ∀ x ∈ A, σ x ∈ A ∧ σ.symm x ∈ A := by
  intro x hx
  obtain ⟨s, c, hc, rfl⟩ := hG.decomp hA hx
  have hsymm : ∀ l, σ.symm (c l) = algebraMap k K (torusCharacter t l)⁻¹ * c l := by
    intro l
    have hne : torusCharacter t l ≠ 0 := by
      show ((∏ i, t i ^ l i : kˣ) : k) ≠ 0
      exact Units.ne_zero _
    apply σ.injective
    rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.commutes, hσ l (c l) (hc l).1, ← mul_assoc,
      ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
  constructor
  · rw [map_sum]
    refine Subalgebra.sum_mem A (fun l _ => ?_)
    rw [hσ l (c l) (hc l).1]
    exact A.mul_mem (A.algebraMap_mem _) (hc l).2
  · rw [map_sum]
    refine Subalgebra.sum_mem A (fun l _ => ?_)
    rw [hsymm l]
    exact A.mul_mem (A.algebraMap_mem _) (hc l).2
theorem mem_nonUnitsIn_of_mem_span (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hl : IsLocalSubalgebra R) (S : Set K) (hS : S ⊆ nonUnits R) :
    ∀ x ∈ Submodule.span k S, x ∈ nonUnits R := by
  have hE := hB.nonU_add hl
  have key : ∀ y : K, y ∈ Submodule.span R (nonUnits R) → y ∈ nonUnits R := by
    intro y hy
    have h' : y ∈ spanIn R (nonUnits R) := hy
    rw [hE] at h'
    exact h'
  intro x hx
  apply key
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hS hy)
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : r • y = ((⟨algebraMap k K r, R.algebraMap_mem r⟩ : R) • y) := by
      rw [Algebra.smul_def, Subalgebra.smul_def, smul_eq_mul]
    rw [e]
    exact Submodule.smul_mem _ _ hy
end
open Algebra in
theorem existsHomogeneousBasicOpen (k : Type u) [Field k] [Desingularization.PerfectBaseField k] [Infinite k] (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hT : LogCharts.TorusActsByAutomorphisms k) :
    InvariantOpenCoveredByHomogeneousBasicOpens k := by
  intro K iK iA j G A U hA hGA hU hstab R hR
  obtain ⟨hUA, hUloc⟩ := hU
  have hRA : R ∈ spec A := hUA hR
  obtain ⟨A', hA', hRA', hA'U⟩ := hUloc R hR
  obtain ⟨f, hfA, g, hgA', hfR, hgR, heq⟩ := hB.refine hA hA' hRA hRA'
  have hDf : ∀ R' ∈ spec A, IsUnitIn R' f → R' ∈ U := by
    intro R' hR' hfR'
    have h1 : R' ∈ spec (away A f) :=
      (Set.ext_iff.mp (hB.away_chart hA hfA hfR.2.1).2 R').mpr ⟨hR', hfR'⟩
    rw [heq] at h1
    exact hA'U ((Set.ext_iff.mp (hB.away_chart hA' hgA' hgR.2.1).2 R').mp h1).1
  obtain ⟨s, c, hc, hfs⟩ := hG.decomp hGA hfA
  obtain ⟨hRloc, hAR, -⟩ := hB.spec_iff.mp hRA
  have hex : ∃ l0 ∈ s, IsUnitIn R (c l0) := by
    by_contra hno
    push Not at hno
    have hsub : (c '' (s : Set (Fin j → ℤ))) ⊆ nonUnits R := by
      rintro _ ⟨l, hl, rfl⟩
      exact And.intro (hAR (hc l).2) (hno l hl)
    have hmem : f ∈ Submodule.span k (c '' (s : Set (Fin j → ℤ))) := by
      rw [hfs]
      exact Submodule.sum_mem _
        (fun l hl => Submodule.subset_span (Set.mem_image_of_mem c (Finset.mem_coe.mpr hl)))
    exact (show f ∈ R ∧ ¬ IsUnitIn R f from mem_nonUnitsIn_of_mem_span hB hRloc _ hsub f hmem).2 hfR
  obtain ⟨l0, hl0s, hl0U⟩ := hex
  have hFσ : ∀ (t : Fin j → kˣ) (σ : K ≃ₐ[k] K),
      (∀ l, ∀ x ∈ G.pc l, σ x = algebraMap k K (torusCharacter t l) * x) → torusCharacterSum (k := k) s c t = σ f := by
    intro t σ hσ
    rw [hfs, map_sum]
    unfold torusCharacterSum
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hσ l (c l) (hc l).1, Algebra.smul_def]
  have hFA : ∀ t : Fin j → kˣ, torusCharacterSum (k := k) s c t ∈ A := by
    intro t
    obtain ⟨σ, hσ⟩ := hT K j G t
    rw [hFσ t σ hσ]
    exact (torus_map_mem_of_invariant hG hGA σ t hσ f hfA).1
  refine ⟨c l0, (hc l0).2, ⟨l0, (hc l0).1⟩, hl0U, ?_⟩
  intro R' hR'
  obtain ⟨hR'A, hsR'⟩ := (Set.ext_iff.mp (hB.away_chart hA (hc l0).2 hl0U.2.1).2 R').mp hR'
  obtain ⟨hR'loc, hAR', -⟩ := hB.spec_iff.mp hR'A
  have hkey : c l0 ∈ Submodule.span k (Set.range (torusCharacterSum (k := k) s c)) :=
    mem_span_range_torusCharacterSum (k := k) s.card s rfl c l0 hl0s
  have hexT : ∃ t : Fin j → kˣ, IsUnitIn R' (torusCharacterSum (k := k) s c t) := by
    by_contra hno
    push Not at hno
    have hsub : Set.range (torusCharacterSum (k := k) s c) ⊆ nonUnits R' := by
      rintro _ ⟨t, rfl⟩
      exact And.intro (hAR' (hFA t)) (hno t)
    exact (show c l0 ∈ R' ∧ ¬ IsUnitIn R' (c l0) from mem_nonUnitsIn_of_mem_span hB hR'loc _ hsub _ hkey).2 hsR'
  obtain ⟨t, htU⟩ := hexT
  obtain ⟨σ, hσ⟩ := hT K j G t
  have hAσ := torus_map_mem_of_invariant hG hGA σ t hσ
  have hσfU : IsUnitIn R' (σ f) := by
    rw [← hFσ t σ hσ]
    exact htU
  have hR''A : R'.map (σ.symm : K →ₐ[k] K) ∈ spec A := by
    refine map_algEquiv_mem_spec hB σ.symm A R' (fun x hx => (hAσ x hx).2) (fun x hx => ?_) hR'A
    rw [AlgEquiv.symm_symm]
    exact (hAσ x hx).1
  have hR''f : IsUnitIn (R'.map (σ.symm : K →ₐ[k] K)) f := by
    apply (isUnitIn_map_algEquiv_iff σ.symm R' f).mpr
    rw [AlgEquiv.symm_symm]
    exact hσfU
  have hR''U := hDf _ hR''A hR''f
  have hdiag : ∀ l, ∀ x ∈ G.pc l, ∃ a : k, σ x = algebraMap k K a * x :=
    fun l x hx => ⟨torusCharacter t l, hσ l x hx⟩
  have hback : (R'.map (σ.symm : K →ₐ[k] K)).map (σ : K →ₐ[k] K) = R' := by
    ext x
    rw [mem_map_algEquiv_iff, mem_map_algEquiv_iff, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]
  have hfin := hstab σ hdiag _ hR''U
  rwa [hback] at hfin
end Foliation.Compat.Algebra
