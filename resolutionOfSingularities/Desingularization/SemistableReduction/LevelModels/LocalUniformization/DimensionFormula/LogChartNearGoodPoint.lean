import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoidGeneration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_span (R : Subalgebra vk.integer K) (X : Set K) : span R (span R X) = span R X := by
  unfold span
  rw [Submodule.span_eq]

theorem radical_span (R : Subalgebra vk.integer K) (X : Set K) : radical R (span R X) = radical R X := by
  simp only [radical, span_span]

theorem monomialTerm_pow {r : ℕ} (e : Fin r → Kˣ) (s : k × (Fin r → ℤ)) (n : ℕ) : monomialTerm e (s.1 ^ n, n • s.2) = monomialTerm e s ^ n := by
  induction n with
  | zero => simp [monomialTerm]
  | succ n ih => rw [pow_succ, succ_nsmul, pow_succ, ← ih]; exact monomialTerm_mul e (s.1 ^ n, n • s.2) s

theorem monomialTerm_mul_prod_pow {r : ℕ} (e : Fin r → Kˣ) (S : Finset (k × (Fin r → ℤ))) (n : k × (Fin r → ℤ) → ℕ) (c : k) :
    monomialTerm e (c * ∏ s ∈ S, s.1 ^ n s, ∑ s ∈ S, n s • s.2) = algebraMap k K c * ∏ s ∈ S, monomialTerm e s ^ n s := by
  classical
  refine Finset.induction_on S (by simp [monomialTerm]) ?_
  intro s S hs ih
  rw [Finset.prod_insert hs, Finset.sum_insert hs, Finset.prod_insert hs]
  have h := monomialTerm_mul e (s.1 ^ n s, n s • s.2) (c * ∏ x ∈ S, x.1 ^ n x, ∑ x ∈ S, n x • x.2)
  rw [monomialTerm_pow, ih] at h
  dsimp only at h
  calc _ = monomialTerm e (s.1 ^ n s * (c * ∏ x ∈ S, x.1 ^ n x), n s • s.2 + ∑ x ∈ S, n x • x.2) := by rw [mul_left_comm]
    _ = _ := by rw [h]; ring

theorem exists_finite_subset_forall_monomialTerm_mem (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) :
    ∃ G : Set K, G.Finite ∧ G ⊆ R ∧ ∀ B : Subalgebra vk.integer K, G ⊆ B → ∀ q ∈ C.monoid, monomialTerm C.e q ∈ B := by
  obtain ⟨ϖ, hϖ0, hϖ1, -⟩ := C.bdry
  by_cases hm : C.m = 0
  · obtain ⟨hr, hk⟩ := C.hor hm
    refine ⟨{algebraMap k K ϖ⁻¹}, Set.finite_singleton _, ?_, ?_⟩
    · intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hk _
    · intro B hB q _
      have hpi : algebraMap k K ϖ⁻¹ ∈ B := hB (Set.mem_singleton _)
      have : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
      have ht : monomialTerm C.e q = algebraMap k K q.1 := by simp [monomialTerm, Finset.univ_eq_empty]
      rw [ht]
      by_cases h0 : q.1 = 0
      · rw [h0, map_zero]; exact B.zero_mem
      have hv0 : vk q.1 ≠ 0 := (Valuation.ne_zero_iff vk).2 h0
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 hv0)) hϖ1
      have hc : vk (q.1 * ϖ ^ n) ≤ 1 := by
        rw [map_mul, map_pow]
        calc vk q.1 * vk ϖ ^ n ≤ vk q.1 * (vk q.1)⁻¹ := mul_le_mul_of_nonneg_left hn.le zero_le
          _ = 1 := mul_inv_cancel₀ hv0
      have he : algebraMap k K q.1 = algebraMap k K (q.1 * ϖ ^ n) * algebraMap k K ϖ⁻¹ ^ n := by
        rw [← map_pow, ← map_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ hϖ0, one_pow, mul_one]
      rw [he]
      exact B.mul_mem (B.algebraMap_mem (⟨_, hc⟩ : vk.integer)) (pow_mem hpi n)
  · obtain ⟨S, hS, hgen⟩ := hM1 k vk C.r C.m C.t (Nat.pos_of_ne_zero hm)
    refine ⟨monomialTerm C.e '' (S : Set (k × (Fin C.r → ℤ))), S.finite_toSet.image _, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩; exact monomialTerm_mem C (hS s hs).1
    · intro B hB q hq
      obtain ⟨n, c, hc, h1, h2⟩ := hgen q hq
      have hq' : q = (c * ∏ s ∈ S, s.1 ^ n s, ∑ s ∈ S, n s • s.2) := Prod.ext h1 h2
      rw [hq', monomialTerm_mul_prod_pow]
      exact B.mul_mem (B.algebraMap_mem (⟨c, hc⟩ : vk.integer))
        (Subalgebra.prod_mem _ fun s hs => pow_mem (hB ⟨s, hs, rfl⟩) _)

theorem exists_pow_div_mem_monoid_of_valuation_lt_one {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) {ϖ : k} (hϖ1 : vk ϖ < 1) :
    ∀ q ∈ C.monoid, q.1 ≠ 0 → ∃ n : ℕ, ((((ϖ, 0) : k × (Fin C.r → ℤ)).1 ^ n / q.1, n • ((ϖ, 0) : k × (Fin C.r → ℤ)).2 - q.2) :
      k × (Fin C.r → ℤ)) ∈ C.monoid := by
  intro q _ _
  obtain ⟨B, hBpos, hB⟩ : ∃ B : NNReal, 0 < B ∧ ∀ s, vk (q.1⁻¹ * ((∏ i, C.t s i ^ (-q.2) i : kˣ) : k)) ≤ B :=
    ⟨∑ s, vk (q.1⁻¹ * ((∏ i, C.t s i ^ (-q.2) i : kˣ) : k)) + 1, add_pos_of_nonneg_of_pos zero_le zero_lt_one,
      fun s => (Finset.single_le_sum (f := fun s => vk (q.1⁻¹ * ((∏ i, C.t s i ^ (-q.2) i : kˣ) : k)))
        (fun _ _ => zero_le) (Finset.mem_univ s)).trans le_self_add⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hBpos) hϖ1
  refine ⟨n, fun s => ?_⟩
  show vk (ϖ ^ n / q.1 * ((∏ i, C.t s i ^ (n • (0 : Fin C.r → ℤ) - q.2) i : kˣ) : k)) ≤ 1
  rw [smul_zero, zero_sub, div_eq_mul_inv, mul_assoc, map_mul, map_pow]
  calc vk ϖ ^ n * vk (q.1⁻¹ * ((∏ i, C.t s i ^ (-q.2) i : kˣ) : k)) ≤ B⁻¹ * B := mul_le_mul' hn.le (hB s)
    _ = 1 := inv_mul_cancel₀ hBpos.ne'

theorem exists_away_monoidTermAlgebra_le_radical_eq (hB : SpecLocalizationProperties vk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) {π : IdealSheaf vk K} {A R : Subalgebra vk.integer K} (hA : IsAffineChart A) (hR : R ∈ spec A)
    {S : Set K} (hSf : S.Finite) (hS : IsGeneratedOn A π S) (C : LogCoordinates R (π R)) {a₀ : k × (Fin C.r → ℤ)}
    (ha₀ : a₀ ∈ C.monoid) (hrad : radical R (π R) = radical R {monomialTerm C.e a₀}) :
    ∃ f ∈ A, IsUnitIn R f ∧ monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W ≤ away A f ∧
      ∀ R' ∈ spec (away A f), radical R' (π R') = radical R' {monomialTerm C.e a₀} := by
  have hAR : A ≤ R := le_of_mem_spec hB hR
  have hSR : S ⊆ R := fun x hx => hAR (hS.1 hx)
  have hm0 : monomialTerm C.e a₀ ∈ R := monomialTerm_mem C ha₀
  have hπR : π R = span R S := hS.2 R hR
  have h1 : ∀ s ∈ S, ∃ t ∈ R, ∃ n : ℕ, s ^ n = t * monomialTerm C.e a₀ := by
    intro s hs
    have : s ∈ radical R (π R) := ⟨hSR hs, 1, by rw [pow_one, hπR, span_span]; exact Submodule.subset_span hs⟩
    rw [hrad] at this
    obtain ⟨-, n, hn⟩ := this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
    exact ⟨a, a.2, n, by rw [← ha]; exact Subalgebra.smul_def a _⟩
  have h2 : monomialTerm C.e a₀ ∈ radical R (π R) := by
    rw [hrad]; exact ⟨hm0, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, N, hN⟩ := h2
  have hN2 : monomialTerm C.e a₀ ^ N ∈ span R S := by
    have := (congrArg (fun X => monomialTerm C.e a₀ ^ N ∈ span R X) hπR).mp hN
    rwa [span_span] at this
  have hN' : monomialTerm C.e a₀ ^ N ∈ Submodule.span R S := hN2
  obtain ⟨L, fc, g, hfg⟩ := Submodule.mem_span_set'.1 hN'
  choose! tt htt nn hnn using h1
  obtain ⟨G, hGf, hGR, hGB⟩ := exists_finite_subset_forall_monomialTerm_mem hM1 C
  let T : Set K := G ∪ Set.range C.y ∪ Set.range C.W ∪ {monomialTerm C.e a₀} ∪
    (tt '' S) ∪ Set.range (fun i => (fc i : K))
  have hTf : T.Finite :=
    (((hGf.union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_singleton _)).union (hSf.image _) |>.union (Set.finite_range _)
  have hTR : T ⊆ R := by
    rintro x (((((hg | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hx) | ⟨s, hs, rfl⟩) | ⟨i, rfl⟩)
    · exact hGR hg
    · exact freeParameters_mem C i
    · exact residueLifts_mem C i
    · rw [hx]; exact hm0
    · exact htt s hs
    · exact (fc i).2
  obtain ⟨f, hfA, hfU, hTf'⟩ := hB.spread hR hTf hTR
  refine ⟨f, hfA, hfU, ?_, ?_⟩
  · refine monoidTermAlgebra_le _ _ _ _ _ (hGB (away A f) fun g hg => hTf' ?_) (fun i => hTf' ?_)
      (fun i => hTf' ?_)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hg))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  · intro R' hR'
    have hf0 : f ≠ 0 := hfU.2.1
    have hR'A : R' ∈ spec A := by
      rw [(hB.away_chart hA hfA hf0).2] at hR'; exact hR'.1
    have hle : away A f ≤ R' := le_of_mem_spec hB hR'
    have hSR' : S ⊆ R' := fun x hx => hle (le_away A f (hS.1 hx))
    have hm0' : monomialTerm C.e a₀ ∈ R' := hle (hTf' (Or.inl (Or.inl (Or.inr rfl))))
    rw [hS.2 R' hR'A, radical_span]
    refine radical_eq_of_mem_radical hSR' (by simpa using hm0') ?_ ?_
    · intro s hs
      refine ⟨hSR' hs, nn s, Submodule.mem_span_singleton.2 ⟨⟨tt s, hle (hTf' ?_)⟩, ?_⟩⟩
      · exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
      · rw [Subalgebra.smul_def, hnn s hs]; rfl
    · intro x hx
      rw [Set.mem_singleton_iff] at hx; subst hx
      refine ⟨hm0', N, ?_⟩
      rw [← hfg]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hfi : (fc i : K) ∈ R' := hle (hTf' (Or.inr ⟨i, rfl⟩))
      have := Submodule.smul_mem (Submodule.span R' S) (⟨fc i, hfi⟩ : R') (Submodule.subset_span (g i).2)
      rw [Subalgebra.smul_def] at this ⊢
      exact this
end

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def ChartLogCoordinatesIndependent : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (A R : Subalgebra vk.integer K) (πR : Set K),
  IsAffineChart A → R ∈ spec A → ∀ C : LogCoordinates R πR, monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W ≤ A →
  LogMonomialsLinearIndependent (k := k) C.e C.monoid C.y C.W

def ChartEtaleOverLogCoordinates : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (A R : Subalgebra vk.integer K) (πR : Set K),
  IsAffineChart A → R ∈ spec A → ∀ C : LogCoordinates R πR, ∀ h : monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W ≤ A,
  LogMonomialsLinearIndependent (k := k) C.e C.monoid C.y C.W →
  ∃ t ∈ A, IsUnitIn R t ∧ IsEtaleInclusion (monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W) (away A t) (h.trans (le_away A t))

theorem logChartNearGoodPoint_of_etale_of_independent (hB : SpecLocalizationProperties vk) (hI : ChartLogCoordinatesIndependent vk) (hE : ChartEtaleOverLogCoordinates vk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) : LogChartNearGoodPoint vk := by
  intro K _ _ π A R hA hR ⟨S, hSf, hS⟩ C
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := C.bdry
  have ha₀ : ((ϖ, 0) : k × (Fin C.r → ℤ)) ∈ C.monoid := fun s => by simpa using hϖ1.le
  have hrad0 : radical R (π R) = radical R {monomialTerm C.e ((ϖ, 0) : k × (Fin C.r → ℤ))} := by rw [monomialTerm_const]; exact hrad
  obtain ⟨f, hfA, hfU, hP, hrad'⟩ := exists_away_monoidTermAlgebra_le_radical_eq hB hM1 hA hR hSf hS C ha₀ hrad0
  have hf0 : f ≠ 0 := hfU.2.1
  have hBc := hB.away_chart hA hfA hf0
  have hRB : R ∈ spec (away A f) := by rw [hBc.2]; exact ⟨hR, hfU⟩
  have hInd := hI K (away A f) R (π R) hBc.1 hRB C hP
  obtain ⟨t, htB, htU, hEt⟩ := hE K (away A f) R (π R) hBc.1 hRB C hP hInd
  obtain ⟨n, hn, heq⟩ := away_away_eq hB hfA hf0 htB htU.2.1
  refine ⟨f * (f ^ n * t), A.mul_mem hfA hn, isUnitIn_mul hfU (isUnitIn_mul (isUnitIn_pow hfU n) htU), ((ϖ, 0) : k × (Fin C.r → ℤ)), ?_⟩
  rw [← heq]
  have hBt := hB.away_chart hBc.1 htB htU.2.1
  refine ⟨hBt.1, ⟨C.m, C.t, fun h => (C.hor h).1, rfl⟩, ⟨_, hEt⟩, hInd, ha₀, hϖ0, exists_pow_div_mem_monoid_of_valuation_lt_one C hϖ1, fun R' hR' => ?_⟩
  rw [hBt.2] at hR'
  exact hrad' R' hR'.1
end

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
