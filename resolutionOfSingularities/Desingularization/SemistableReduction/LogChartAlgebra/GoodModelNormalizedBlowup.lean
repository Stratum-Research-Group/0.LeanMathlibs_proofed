import Desingularization.SemistableReduction.LogChartAlgebra.LocalToricStructure
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
namespace NormalizedBlowupCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : Desingularization.LogRegularModels.spanIn R A ⊆ Desingularization.LogRegularModels.spanIn S A := by
  intro x (hx' : x ∈ Submodule.span R A)
  show x ∈ Submodule.span S A
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span S A).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span S A).add_mem hx hy
  | smul r x _ hx => exact (Submodule.span S A).smul_mem (⟨r, h r.2⟩ : S) hx

theorem spanIn_subset_of_subset {R : Subalgebra k K} {A : Set K} (h : A ⊆ R) : Desingularization.LogRegularModels.spanIn R A ⊆ R := by
  intro x (hx' : x ∈ Submodule.span R A)
  induction hx' using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => simpa [Algebra.smul_def] using R.mul_mem r.2 hx

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates A B) (h2 : Desingularization.LogRegularModels.Dominates B C) : Desingularization.LogRegularModels.Dominates A C :=
  ⟨le_trans h2.1 h1.1, fun _ hx => h1.2 (h2.2 hx)⟩

theorem liesOver_trans {W W' W'' : Desingularization.LogRegularModels.Model k K} (h1 : LiesOver W W') (h2 : LiesOver W' W'') : LiesOver W W'' := by
  intro R hR
  obtain ⟨R', hR', h⟩ := h1 R hR
  obtain ⟨R'', hR'', h'⟩ := h2 R' hR'
  exact ⟨R'', hR'', dominates_trans h h'⟩

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  simp only [laurentMonomial, Pi.sub_apply, zpow_sub]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := by
  simp only [laurentMonomial]; exact Units.ne_zero _

theorem adjoin_union_le_of_forall_eq_mul (R : Subalgebra k K) {X Y : Set K} (h : ∀ x ∈ X, ∃ u ∈ R, ∃ y ∈ Y, x = u * y) :
    Algebra.adjoin k ((R : Set K) ∪ X) ≤ Algebra.adjoin k ((R : Set K) ∪ Y) := by
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · obtain ⟨u, hu, y, hy, rfl⟩ := h x hx
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hu)) (Algebra.subset_adjoin (Or.inr hy))

theorem div_mem_of_isUnitIn {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact R.mul_mem hx.1 hy.2.2

theorem normalizedBlowupChart_eq_normalize_adjoin {R : Subalgebra k K} {T : Set K} {s : K} {r : ℕ} (e : Fin r → Kˣ) (a : K → Fin r → ℤ)
    (hsT : s ∈ T) (hu : ∀ t ∈ T, Desingularization.LogRegularModels.IsUnitIn R (t / laurentMonomial e (a t))) (g : ℕ → K) (n : ℕ) (hg0 : g 0 = s)
    (hgT : ∀ i, g i ∈ T) (hTg : ∀ t ∈ T, ∃ i ∈ Set.Iic n, g i = t) :
    normalizedBlowupChart R T s = Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪
      (fun i => laurentMonomial e (a (g i) - a (g 0))) '' Set.Iic n)) := by
  unfold normalizedBlowupChart
  have hs := hu s hsT
  have hs0 : s ≠ 0 := by intro h; apply hs.2.1; rw [h, zero_div]
  congr 1
  apply le_antisymm
  · apply adjoin_union_le_of_forall_eq_mul
    rintro x ⟨t, ht, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hTg t ht
    have ht' := hu (g i) ht
    refine ⟨(g i / laurentMonomial e (a (g i))) / (s / laurentMonomial e (a s)), div_mem_of_isUnitIn ht' hs, _, ⟨i, hi, rfl⟩, ?_⟩
    simp only [hg0, laurentMonomial_sub]
    have h1 := laurentMonomial_ne_zero e (a (g i))
    have h2 := laurentMonomial_ne_zero e (a s)
    field_simp
  · apply adjoin_union_le_of_forall_eq_mul
    rintro x ⟨i, hi, rfl⟩
    have ht' := hu (g i) (hgT i)
    have hgi : g i ≠ 0 := by intro h; apply ht'.2.1; rw [h, zero_div]
    refine ⟨(s / laurentMonomial e (a s)) / (g i / laurentMonomial e (a (g i))), div_mem_of_isUnitIn hs ht', _, ⟨g i, hgT i, rfl⟩, ?_⟩
    simp only [hg0, laurentMonomial_sub]
    have h1 := laurentMonomial_ne_zero e (a (g i))
    have h2 := laurentMonomial_ne_zero e (a s)
    field_simp

theorem good_of_mem_normalizedBlowup (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hMonomialDivUnitTimesMonomial : MonomialDivisorUnitTimesMonomial k) (hLogBlowupReparam : LogBlowupPointReparametrization k)
    {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hπ₀ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀) (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hVX : LiesOver V X)
    (hgood : ∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback X π₀) R) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) (hJm : ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback X π₀) J R)
    {S : Subalgebra k K} (hS : S ∈ Desingularization.LogRegularModels.normalizedBlowup V J) : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback X π₀) S := by
  classical
  obtain ⟨hNv, hNmod, -, -⟩ := hN.var hVv hJ
  obtain ⟨R, hR, hSR⟩ := hNmod.1 S hS
  obtain ⟨R₀, hR₀, hRR₀⟩ := hVX R hR
  have hptR : IsPoint R := by obtain ⟨A, hA, hRA, -⟩ := hV.pt hVv hR; exact ⟨A, hA, hRA⟩
  have hptS : IsPoint S := by obtain ⟨A, hA, hSA, -⟩ := hV.pt hNv hS; exact ⟨A, hA, hSA⟩
  obtain ⟨hlocR, -, -, hnoeth, -⟩ := hB.pt hptR
  obtain ⟨hlocS, -⟩ := hB.pt hptS
  have hXo : Desingularization.LogRegularModels.IsOpenSubspace X X := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  have hπ₀R₀ : π₀ R₀ ⊆ R₀ := (hI.at_pt hXo hπ₀ hR₀).1
  have hpR : Desingularization.LogRegularModels.pullback X π₀ R = Desingularization.LogRegularModels.spanIn R (π₀ R₀) := hI.pull_at hX hR₀ hlocR hRR₀
  have hpS : Desingularization.LogRegularModels.pullback X π₀ S = Desingularization.LogRegularModels.spanIn S (π₀ R₀) := hI.pull_at hX hR₀ hlocS (dominates_trans hSR hRR₀)
  have h1 : Desingularization.LogRegularModels.pullback X π₀ R ⊆ R := by
    rw [hpR]; exact spanIn_subset_of_subset (fun x hx => hRR₀.1 (hπ₀R₀ hx))
  have h2 : ∀ f ∈ Desingularization.LogRegularModels.pullback X π₀ R, f ∈ Desingularization.LogRegularModels.pullback X π₀ S := by
    intro f hf; rw [hpR] at hf; rw [hpS]; exact spanIn_subset_spanIn_of_le hSR.1 _ hf
  have h3 : Desingularization.LogRegularModels.pullback X π₀ S ⊆ Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback X π₀ R) := by
    rw [hpS, hpR]; exact Submodule.span_mono Submodule.subset_span
  obtain ⟨T, hTsub, hTfin, hTspan⟩ :=
    hB.fin_span (A := R) (S := J R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R) hnoeth (fun x hx => hx.2.1)
  have hJT : J R = Desingularization.LogRegularModels.spanIn R T := (hJm R hR).trans hTspan.symm
  obtain ⟨s, hsT, -, hSs⟩ := (hN.at_pt hVv hJ hR hJT).1 ⟨hS, hSR.1⟩
  let C : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback X π₀ R) := (hgood R hR).some
  have hA : ∀ t : K, ∃ a : Fin C.r → ℤ, t ∈ T → a ∈ C.Q ∧ Desingularization.LogRegularModels.IsUnitIn R (t / laurentMonomial C.e a) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨a, ha, hu⟩ := hMonomialDivUnitTimesMonomial K (Desingularization.LogRegularModels.pullback X π₀) R hptR C t (hTsub ht).2
      exact ⟨a, fun _ => ⟨ha, hu⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose a ha using hA
  obtain ⟨n, f, hf⟩ := hTfin.fin_embedding
  let g : ℕ → K := fun i => if i = 0 then s else if h : i - 1 < n then f ⟨i - 1, h⟩ else s
  have hg0 : g 0 = s := by simp [g]
  have hgT : ∀ i, g i ∈ T := by
    intro i
    by_cases h0 : i = 0
    · simp [g, h0, hsT]
    · by_cases h : i - 1 < n
      · simp only [g, h0, h, if_false, dif_pos]; rw [← hf]; exact Set.mem_range_self _
      · simp [g, h0, h, hsT]
  have hTg : ∀ t ∈ T, ∃ i ∈ Set.Iic n, g i = t := by
    intro t ht
    rw [← hf] at ht
    obtain ⟨j, rfl⟩ := ht
    refine ⟨j.1 + 1, Set.mem_Iic.2 j.2, ?_⟩
    simp [g, j.2]
  have hblc := normalizedBlowupChart_eq_normalize_adjoin C.e a hsT (fun t ht => (ha t ht).2) g n hg0 hgT hTg
  rw [hblc] at hSs
  obtain ⟨C', -⟩ := hLogBlowupReparam K (Desingularization.LogRegularModels.pullback X π₀) R S hptR hptS h1 h2 h3 C (fun i => a (g i)) n
    (fun i => (ha (g i) (hgT i)).1) hSs
  exact ⟨C'⟩

end NormalizedBlowupCharts

universe u

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.NormalizedBlowupCharts in
theorem isGoodModelOver_normalizedBlowup (k : Type u) [Field k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k)
    (hMonomialDivUnitTimesMonomial : MonomialDivisorUnitTimesMonomial k) (hLogBlowupReparam : LogBlowupPointReparametrization k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K),
      IsGoodModelOver X π₀ V → Desingularization.LogRegularModels.IsCoherentIdeal V J → (∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback X π₀) J R) → IsGoodModelOver X π₀ (Desingularization.LogRegularModels.normalizedBlowup V J) := by
  intro K _ _ X π₀ V J hGS hJ hJm
  obtain ⟨hX, hπ₀, hVv, hVX, hgood⟩ := hGS
  obtain ⟨hNv, hNmod, -, -⟩ := hN.var hVv hJ
  exact ⟨hX, hπ₀, hNv, liesOver_trans hNmod.1 hVX,
    fun S hS => good_of_mem_normalizedBlowup hB hV hI hN hMonomialDivUnitTimesMonomial hLogBlowupReparam hX hπ₀ hVv hVX hgood hJ hJm hS⟩
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
