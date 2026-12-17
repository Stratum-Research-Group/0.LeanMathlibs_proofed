import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ResidueFieldToQuotient
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation IsLocalRing

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

def HasUnitOfEachUnitWeight {n : ℕ} (G : TorusGrading Λ K n) (B x : Subalgebra Λ K) : Prop :=
  ∀ (l : Fin n → ℤ) (a : K), a ∈ B → a ∈ G.pc l → IsUnitIn x a → ∃ u ∈ B, u ∈ G.pc l ∧ u ≠ 0 ∧ u⁻¹ ∈ B

theorem exists_isHomogeneous_away_hasUnitOfEachUnitWeight (hb : ChartAxioms Λ) (hg : GradingProperties Λ) {n : ℕ} (G : TorusGrading Λ K n) {A x : Subalgebra Λ K}
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAi : G.IsHomogeneous A) (hxA : x ∈ spec A) :
    ∃ P ∈ A, IsHomogeneous G P ∧ IsUnitIn x P ∧ HasUnitOfEachUnitWeight G (away A P) x := by
  classical
  obtain ⟨T, hTf, hTh, hAT⟩ := hg.gens hAi hA.1
  have hTA : T ⊆ A := fun g hg' => by rw [hAT]; exact Algebra.subset_adjoin hg'
  have hxl : IsLocalSubalgebra x := (hb.spec_iff.1 hxA).1
  set T' := hTf.toFinset.filter (fun g => IsUnitIn x g) with hT'
  set P : K := ∏ g ∈ T', g with hP
  have hPA : P ∈ A := A.prod_mem fun g hg' => hTA (hTf.mem_toFinset.1 (Finset.mem_filter.1 hg').1)
  have hPh : IsHomogeneous G P := Finset.prod_induction _ (IsHomogeneous G) (fun a b ha hb' => isHomogeneous_mul ha hb') ⟨0, G.one⟩
    (fun g hg' => hTh g (hTf.mem_toFinset.1 (Finset.mem_filter.1 hg').1))
  have hPu : IsUnitIn x P := Finset.prod_induction _ (IsUnitIn x) (fun a b ha hb' => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul ha hb')
    ⟨x.one_mem, one_ne_zero, by rw [inv_one]; exact x.one_mem⟩ (fun g hg' => (Finset.mem_filter.1 hg').2)
  have hP0 : P ≠ 0 := hPu.2.1
  refine ⟨P, hPA, hPh, hPu, ?_⟩
  intro l a ha hal hax
  set A' := away A P with hA'
  have hAA' : A ≤ A' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A P
  have hPi : P⁻¹ ∈ A' := Algebra.subset_adjoin (Or.inr rfl)
  have hxA' : x ∈ spec A' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hPA hP0 hxA hPu
  have hA'x : A' ≤ x := (hb.spec_iff.1 hxA').2.1
  have hΦ : ∀ m ∈ Submonoid.closure (T ∪ {P⁻¹}), m ∈ A' ∧ IsHomogeneous G m ∧ (¬ IsUnitIn x m ∨ (m ≠ 0 ∧ m⁻¹ ∈ A')) := by
    intro m hm
    induction hm using Submonoid.closure_induction with
    | mem m hm =>
      rcases hm with hmT | hmP
      · refine ⟨hAA' (hTA hmT), hTh m hmT, ?_⟩
        by_cases hu : IsUnitIn x m
        · right
          have hmT' : m ∈ T' := Finset.mem_filter.2 ⟨hTf.mem_toFinset.2 hmT, hu⟩
          refine ⟨hu.2.1, ?_⟩
          have hQ0 : (∏ g ∈ T'.erase m, g) ≠ 0 :=
            Finset.prod_ne_zero_iff.2 fun g hg' => (Finset.mem_filter.1 (Finset.mem_of_mem_erase hg')).2.2.1
          have hPm : P = m * ∏ g ∈ T'.erase m, g := by
            rw [hP, Finset.mul_prod_erase T' (fun g => g) hmT']
          have e : m⁻¹ = (∏ g ∈ T'.erase m, g) * P⁻¹ := by
            rw [hPm, mul_inv, mul_comm m⁻¹, ← mul_assoc, mul_inv_cancel₀ hQ0, one_mul]
          rw [e]
          exact A'.mul_mem (hAA' (A.prod_mem fun g hg' =>
            hTA (hTf.mem_toFinset.1 (Finset.mem_filter.1 (Finset.mem_of_mem_erase hg')).1))) hPi
        · left; exact hu
      · rw [Set.mem_singleton_iff.1 hmP]
        obtain ⟨wP, hwP⟩ := hPh
        refine ⟨hPi, ⟨-wP, G.inv _ _ hwP⟩, Or.inr ⟨inv_ne_zero hP0, by rw [inv_inv]; exact hAA' hPA⟩⟩
    | one => exact ⟨A'.one_mem, ⟨0, G.one⟩, Or.inr ⟨one_ne_zero, by rw [inv_one]; exact A'.one_mem⟩⟩
    | mul m1 m2 _ _ h1 h2 =>
      refine ⟨A'.mul_mem h1.1 h2.1, isHomogeneous_mul h1.2.1 h2.2.1, ?_⟩
      rcases h1.2.2 with h1' | h1'
      · left; intro hu
        exact h1' (isUnitIn_left_of_mul hu (hA'x h1.1) (hA'x h2.1))
      · rcases h2.2.2 with h2' | h2'
        · left; intro hu
          rw [mul_comm] at hu
          exact h2' (isUnitIn_left_of_mul hu (hA'x h2.1) (hA'x h1.1))
        · right
          exact ⟨mul_ne_zero h1'.1 h2'.1, by rw [mul_inv]; exact A'.mul_mem h1'.2 h2'.2⟩
  have haT : a ∈ Algebra.adjoin Λ (T ∪ {P⁻¹}) := by
    have hle : A' ≤ Algebra.adjoin Λ (T ∪ {P⁻¹}) := by
      rw [hA', away]
      refine Algebra.adjoin_le ?_
      rintro z (hz | hz)
      · have : A ≤ Algebra.adjoin Λ (T ∪ {P⁻¹}) := by
          rw [hAT]; exact Algebra.adjoin_mono Set.subset_union_left
        exact this hz
      · exact Algebra.subset_adjoin (Or.inr hz)
    exact hle ha
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submodule.mem_span_set'] at haT
  obtain ⟨N, f, g, hfg⟩ := haT
  have hg' : ∀ i, (g i : K) ∈ A' ∧ IsHomogeneous G (g i) ∧ (¬ IsUnitIn x (g i) ∨ ((g i : K) ≠ 0 ∧ (g i : K)⁻¹ ∈ A')) :=
    fun i => hΦ _ (g i).2
  choose w hw using fun i => (hg' i).2.1
  by_contra hno
  push_neg at hno
  have hsplit : a = ∑ i ∈ Finset.univ.filter (fun i => w i = l), f i • (g i : K) := by
    have hD : a - ∑ i ∈ Finset.univ.filter (fun i => w i = l), f i • (g i : K) =
        ∑ i ∈ Finset.univ.filter (fun i => w i ≠ l), f i • (g i : K) := by
      rw [← hfg, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => w i = l)]
      ring
    have h1 : a - ∑ i ∈ Finset.univ.filter (fun i => w i = l), f i • (g i : K) ∈ G.pc l := by
      refine Submodule.sub_mem _ hal (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_)
      rw [← (Finset.mem_filter.1 hi).2]; exact hw i
    have h2 : a - ∑ i ∈ Finset.univ.filter (fun i => w i = l), f i • (g i : K) ∈ ⨆ (m) (_ : m ≠ l), G.pc m := by
      rw [hD]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      exact (le_iSup₂ (f := fun m (_ : m ≠ l) => G.pc m) (w i) (Finset.mem_filter.1 hi).2) (hw i)
    have h3 := Submodule.disjoint_def.1 (G.indep l) _ h1 h2
    exact (sub_eq_zero.1 h3)
  have hnon : a ∈ nonUnitsIn x := by
    rw [hsplit]
    have e := hb.nonU_add hxl
    rw [← e]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hgi : (g i : K) ∈ nonUnitsIn x := by
      refine ⟨hA'x (hg' i).1, fun hu => ?_⟩
      rcases (hg' i).2.2 with h' | h'
      · exact h' hu
      · exact hno (g i) (hg' i).1 (by rw [← (Finset.mem_filter.1 hi).2]; exact hw i) h'.1 h'.2
    have hmem : f i • (g i : K) ∈ nonUnitsIn x := by
      rw [Algebra.smul_def]; exact mul_mem_nonUnitsIn hb hxl (x.algebraMap_mem _) hgi
    rw [← e] at hmem
    exact hmem
  exact hnon.2 hax

theorem hasUnitOfEachUnitWeight_away {n : ℕ} {G : TorusGrading Λ K n} {B x : Subalgebra Λ K} (hU : HasUnitOfEachUnitWeight G B x) {h : K} (hhB : h ∈ B)
    (hh : IsHomogeneous G h) (hhx : IsUnitIn x h) : HasUnitOfEachUnitWeight G (away B h) x := by
  intro l a ha hal hax
  have h0 : h ≠ 0 := hhx.2.1
  obtain ⟨k, hk⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hhB h0).1 ha
  obtain ⟨wh, hwh⟩ := hh
  have hkl : h ^ k * a ∈ G.pc (k • wh + l) := G.mul _ _ _ _ (pow_mem_piece G hwh k) hal
  obtain ⟨u, huB, hul, hu0, huB'⟩ := hU _ _ hk hkl (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_pow hhx k) hax)
  have hle : B ≤ away B h := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B h
  have hhi : h⁻¹ ∈ away B h := Algebra.subset_adjoin (Or.inr rfl)
  refine ⟨u * h⁻¹ ^ k, (away B h).mul_mem (hle huB) ((away B h).pow_mem hhi k), ?_,
    mul_ne_zero hu0 (pow_ne_zero _ (inv_ne_zero h0)), ?_⟩
  · have := G.mul _ _ _ _ hul (pow_mem_piece G (G.inv _ _ hwh) k)
    convert this using 1
    simp [smul_neg]
  · rw [mul_inv, inv_pow, inv_inv]
    exact (away B h).mul_mem (hle huB') ((away B h).pow_mem (hle hhB) k)
end

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
