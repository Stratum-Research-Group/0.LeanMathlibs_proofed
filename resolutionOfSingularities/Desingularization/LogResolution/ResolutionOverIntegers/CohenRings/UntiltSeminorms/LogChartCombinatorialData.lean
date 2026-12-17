import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.WeightedOrderSum
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.StarIdealWeightedOrder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (LocalToricStructure)
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {T : EtaleChartStructure k}
  {X : PointSpace k K} {π₀ : IdealSheaf k K} {V : PointSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ} {mt : ℕ} {τ : Fin mt → k}

theorem nonempty_logChartCombinatorialData (hI : IdealSheafProperties k) (hL : LocalToricStructure k τ) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialEqUnitMulLogMonomial : MonomialEqUnitMulLogCoordMonomial k) (hCC : LogChartComponentsAreFacets k T)
    (hGS : IsGoodLogSetting X π₀ V) (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ)
    (hint : ∀ m ∈ boundaryMonoid (pullback X π₀) η, ∃ z : ℤ, weightedOrderSum V (pullback X π₀) η w m = z)
    (hcard : 2 ≤ (components V (pullback X π₀) η).ncard) {A : Subalgebra k K}
    {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
    {a₀ : Fin r → ℤ} (hch : IsToricLogChart T (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R : Subalgebra k K}
    (hRA : R ∈ spec A) (hRη : R ≤ η) (hpt : ∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0) :
    Nonempty (LogChartCombinatorialData V (pullback X π₀) η w e Q R) := by
  classical
  have hRV := hAV hRA
  obtain ⟨h1, -, h3, h4⟩ := hCC K (pullback X π₀) V A r c d e Q y W a₀ hGS.2.2.1 hch hAV R hRA
  choose φf hφf using h1
  have hfin := hL.fin K X π₀ V hGS hτ R hRV
  have : Finite (components V (pullback X π₀) R) := hfin.to_subtype
  let eqv := Finite.equivFin (components V (pullback X π₀) R)
  let f : Fin (Nat.card (components V (pullback X π₀) R)) → Subalgebra k K := fun i => (eqv.symm i).1
  have hfm : ∀ i, f i ∈ components V (pullback X π₀) R := fun i => (eqv.symm i).2
  have hfinj : Function.Injective f := fun i j h => eqv.symm.injective (Subtype.ext h)
  have hfs : ∀ ξ ∈ components V (pullback X π₀) R, ∃ i, f i = ξ := fun ξ hξ =>
    ⟨eqv ⟨ξ, hξ⟩, congrArg Subtype.val (eqv.symm_apply_apply ⟨ξ, hξ⟩)⟩
  let φ : Fin (Nat.card (components V (pullback X π₀) R)) → ((Fin r → ℤ) →+ ℤ) := fun i => φf (f i) (hfm i)
  have hφE : ∀ i a, ord (pullback X π₀) (f i) (laurentMonomial e a) = φ i a := fun i a => (hφf (f i) (hfm i)).2.2 a
  let wt : Fin (Nat.card (components V (pullback X π₀) R)) → ℚ := fun i =>
    if h : f i ∈ components V (pullback X π₀) η then w ⟨f i, h⟩ else 0
  have hwpos : ∀ i, 0 < wt i ↔ f i ∈ components V (pullback X π₀) η := by
    intro i
    by_cases h : f i ∈ components V (pullback X π₀) η
    · simp only [wt, dif_pos h, h, iff_true]; exact hw _
    · simp [wt, h]
  have hwnn : ∀ i, 0 ≤ wt i := by
    intro i
    by_cases h : f i ∈ components V (pullback X π₀) η
    · simp only [wt, dif_pos h]; exact (hw _).le
    · simp only [wt, dif_neg h, le_refl]
  have hcR : components V (pullback X π₀) η ⊆ components V (pullback X π₀) R := fun ξ hξ => ⟨hξ.1, hRη.trans hξ.2.1, hξ.2.2⟩
  have hsumE : ∀ a, weightedOrderSum V (pullback X π₀) η w (laurentMonomial e a) = ∑ i, wt i * (φ i a : ℚ) := by
    intro a
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.weightedOrderSum_eq_sum_fin w _ hcR f hfinj hfs]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : f i ∈ components V (pullback X π₀) η
    · simp only [wt, dif_pos h, hφE]
    · simp only [wt, dif_neg h, zero_mul]
  refine ⟨⟨Nat.card (components V (pullback X π₀) R), f, φ, wt, hfm, hfs, hφE, fun a _ => hsumE a, hwnn, hwpos, ?_, ?_,
    ?_, fun i => (hφf (f i) (hfm i)).1, ?_, ?_, ?_⟩⟩
  · intro a
    constructor
    · intro ha i; exact (hφf (f i) (hfm i)).1.1 a ha
    · intro hnn
      obtain ⟨a₁, ha₁, a₂, ha₂, hu₂, rfl⟩ := h4 a (fun ξ hξ => by
        obtain ⟨i, rfl⟩ := hfs ξ hξ
        rw [hφE]; exact hnn i)
      rw [hpt a₂ ha₂ hu₂, sub_zero]; exact ha₁
  · exact fun a ha hna => hpt a ha (isUnitIn_laurentMonomial_of_neg_mem hch hRA ha hna)
  · intro i j hij
    apply hfinj
    apply h3 (f i) (hfm i) (f j) (hfm j)
    intro a
    rw [hφE, hφE, hij]
  · have hset : {i | 0 < wt i} = {i | f i ∈ components V (pullback X π₀) η} := by
      ext i; exact hwpos i
    have himg : f '' {i | f i ∈ components V (pullback X π₀) η} = components V (pullback X π₀) η := by
      ext ξ
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hξ
        obtain ⟨i, rfl⟩ := hfs ξ (hcR hξ)
        exact ⟨i, hξ, rfl⟩
    rw [hset, ← Set.ncard_image_of_injective _ hfinj, himg]
    exact hcard
  · obtain ⟨⟨m, hm, -, hmc⟩, -⟩ := hL.gen K X π₀ V hGS hτ R hRV η hηV hRη
    obtain ⟨b, hb, hu⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.exists_isUnitIn_div_laurentMonomial hCG hMonomialEqUnitMulLogMonomial hch hRA hm
    refine ⟨b, hb, fun i => ?_⟩
    have hord : ord (pullback X π₀) (f i) (laurentMonomial e b) = ord (pullback X π₀) (f i) m := by
      have hsplit : m = (m / laurentMonomial e b) * laurentMonomial e b := by field_simp [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e b]
      conv_rhs => rw [hsplit]
      exact (ord_mul_of_isUnitIn hL (isChartPoint_of_mem hGS.2.2.1 (hfm i).1) (hfm i).2.2 (NormalAffineChart.IsUnitIn.mono (hfm i).2.1 hu) _).symm
    rw [← hφE, hord, hwpos, ← hmc (f i) (hfm i)]
    exact ⟨fun h => ⟨(hfm i).1, h, (hfm i).2.2⟩, fun h => h.2.1⟩
  · intro a
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := exists_eq_sub_of_closure_eq_top hch.2.2.2.1 a
    have hmη : ∀ b ∈ Q, laurentMonomial e b ∈ boundaryMonoid (pullback X π₀) η := fun b hb =>
      boundaryMonoid_pullback_subset_of_le hI hGS hRV hηV hRη (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_boundaryMonoid hch hRA (pullback_subset_of_isGoodLogSetting hGS _) hb)
    obtain ⟨z₁, hz₁⟩ := hint _ (hmη a₁ ha₁)
    obtain ⟨z₂, hz₂⟩ := hint _ (hmη a₂ ha₂)
    refine ⟨z₁ - z₂, ?_⟩
    have hs : ∑ i, wt i * (φ i (a₁ - a₂) : ℚ) = ∑ i, wt i * (φ i a₁ : ℚ) - ∑ i, wt i * (φ i a₂ : ℚ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sub]; push_cast; ring
    rw [hs, ← hsumE a₁, ← hsumE a₂, hz₁, hz₂]
    push_cast; ring
end

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ} {A : Subalgebra k K}
  {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
  {a₀ : Fin r → ℤ} {mt : ℕ} {τ : Fin mt → k}

theorem isGeneratedOn_starIdeal (hI : IdealSheafProperties k) (hL : LocalToricStructure k τ) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialEqUnitMulLogMonomial : MonomialEqUnitMulLogCoordMonomial k) (hGS : IsGoodLogSetting X π₀ V) (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R)
    (hηV : η ∈ V) (hηS : IsStratum (pullback X π₀) η) (hw : ∀ ξ, 0 < w ξ)
    (hch : IsToricLogChart T (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R : Subalgebra k K} (hRA : R ∈ spec A)
    (hRη : R ≤ η) (hU : ∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → R ≤ ρ) {N : ℕ}
    {Γ : Set (Fin r → ℤ)} (hΓ : ∀ g ∈ Γ, g ∈ Q ∧ (N : ℚ) ≤ weightedOrderSum V (pullback X π₀) η w (laurentMonomial e g))
    (hcov : ∀ a ∈ Q, (N : ℚ) ≤ weightedOrderSum V (pullback X π₀) η w (laurentMonomial e a) → ∃ g ∈ Γ, a - g ∈ Q) :
    IsGeneratedOn A (starIdeal V (pullback X π₀) η w N) (laurentMonomial e '' Γ) := by
  have hΓA : laurentMonomial e '' Γ ⊆ A := by rintro x ⟨g, hg, rfl⟩; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_of_isToricLogChart hch (hΓ g hg).1
  refine ⟨hΓA, fun R₁ hR₁ => ?_⟩
  have hAR₁ := le_of_mem_spec hR₁
  by_cases h : R₁ ≤ η
  · rw [starIdeal_eq_spanIn_weightAtLeastMonomials hL hCG hMonomialEqUnitMulLogMonomial hGS hτ hch hR₁ h N]
    apply Set.Subset.antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨a, ha, rfl, hN⟩
      obtain ⟨g, hg, hag⟩ := hcov a ha hN
      have : laurentMonomial e a = (⟨laurentMonomial e (a - g), hAR₁ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_of_isToricLogChart hch hag)⟩ : R₁) • laurentMonomial e g := by
        rw [Subalgebra.smul_def]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_eq_mul_sub e a g
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
    · apply Submodule.span_mono
      rintro x ⟨g, hg, rfl⟩
      exact ⟨g, (hΓ g hg).1, rfl, (hΓ g hg).2⟩
  · rw [starIdeal_of_not_le (pullback_subset_of_isGoodLogSetting hGS _) h]
    apply Set.Subset.antisymm
    · obtain ⟨a, ha, hua, hpos⟩ := exists_isUnitIn_weightedOrderSum_pos_of_not_le hL hI hCG hMonomialEqUnitMulLogMonomial hGS hτ hηV hηS hw hch hAV hRA hRη hU hR₁ h
      obtain ⟨n, hn⟩ := exists_natCast_le_weightedOrderSum_nsmul hL hI hGS hτ hηV (hAV hRA) hRη (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_boundaryMonoid hch hRA (pullback_subset_of_isGoodLogSetting hGS _) ha) hpos N
      have hna : n • a ∈ Q := AddSubmonoid.nsmul_mem _ ha n
      obtain ⟨g, hg, hng⟩ := hcov (n • a) hna hn
      have hu : IsUnitIn R₁ (laurentMonomial e (n • a)) := by rw [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_nsmul]; exact isUnitIn_pow hua n
      rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_eq_mul_sub e (n • a) g, mul_comm] at hu
      have hug := NormalAffineChart.IsUnitIn.of_mul_left hu (hAR₁ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_of_isToricLogChart hch (hΓ g hg).1)) (hAR₁ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_of_isToricLogChart hch hng))
      exact subset_spanIn_of_isUnitIn_mem (Submodule.subset_span ⟨g, hg, rfl⟩) hug
    · exact spanIn_subset_self (hΓA.trans hAR₁)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.StarIdealWeightedOrder
