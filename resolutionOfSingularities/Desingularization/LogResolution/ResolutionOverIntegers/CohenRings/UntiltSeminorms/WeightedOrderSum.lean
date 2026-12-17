import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.StarIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SimplicialStrata
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.StarIdealWeightedOrder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (LocalToricStructure)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {mt : ℕ} {τ : Fin mt → k}
  {π : IdealSheaf k K} {ξ : Subalgebra k K}

theorem ord_mul (hL : LocalToricStructure k τ) (hξ : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) {m m' : K} (hm : m ∈ boundaryMonoid π ξ)
    (hm' : m' ∈ boundaryMonoid π ξ) : ord π ξ (m * m') = ord π ξ m + ord π ξ m' :=
  ((hL.ordF K π ξ hξ hc).1 m hm m' hm').1

theorem ord_nonneg (hL : LocalToricStructure k τ) (hξ : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ boundaryMonoid π ξ) :
    0 ≤ ord π ξ m :=
  ((hL.ordF K π ξ hξ hc).1 m hm m hm).2.2.1

theorem ord_eq_zero_iff_isUnitIn (hL : LocalToricStructure k τ) (hξ : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ boundaryMonoid π ξ) :
    ord π ξ m = 0 ↔ IsUnitIn ξ m :=
  ((hL.ordF K π ξ hξ hc).1 m hm m hm).2.2.2

theorem ord_mul_of_isUnitIn (hL : LocalToricStructure k τ) (hξ : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) {u : K} (hu : IsUnitIn ξ u) (x : K) :
    ord π ξ (u * x) = ord π ξ x :=
  (hL.ordF K π ξ hξ hc).2 u hu x

theorem ord_pow (hL : LocalToricStructure k τ) (hξ : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) (hπ : π ξ ⊆ ξ) {m : K} (hm : m ∈ boundaryMonoid π ξ)
    (n : ℕ) : ord π ξ (m ^ n) = n * ord π ξ m := by
  induction n with
  | zero =>
    rw [pow_zero]
    have := (ord_eq_zero_iff_isUnitIn hL hξ hc (one_mem_boundaryMonoid hπ)).2 (NormalAffineChart.isUnitIn_one ξ)
    simp [this]
  | succ n ih =>
    rw [pow_succ, ord_mul hL hξ hc (pow_mem_boundaryMonoid hπ hm n) hm, ih]; push_cast; ring
end

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K} {mt : ℕ} {τ : Fin mt → k}

theorem ord_one (hL : LocalToricStructure k τ) (hGS : IsGoodLogSetting X π₀ V) (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) {ξ : Subalgebra k K} (hξV : ξ ∈ V)
    (hξc : IsBoundaryComponent (pullback X π₀) ξ) : ord (pullback X π₀) ξ 1 = 0 :=
  (ord_eq_zero_iff_isUnitIn hL (isChartPoint_of_mem hGS.2.2.1 hξV) hξc (one_mem_boundaryMonoid (pullback_subset_of_isGoodLogSetting hGS _))).2 (NormalAffineChart.isUnitIn_one ξ)

theorem unitFace_eq_zero_of_components_subset (hL : LocalToricStructure k τ) (hCC : LogChartComponentsAreFacets k T) (hGS : IsGoodLogSetting X π₀ V) (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) {A : Subalgebra k K}
    {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
    {a₀ : Fin r → ℤ} (hch : IsToricLogChart T (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R R₂ : Subalgebra k K}
    (hRA : R ∈ spec A) (hR₂A : R₂ ∈ spec A) (hpt : ∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0)
    (hc : components V (pullback X π₀) R ⊆ components V (pullback X π₀) R₂) :
    ∀ a ∈ Q, IsUnitIn R₂ (laurentMonomial e a) → a = 0 := by
  obtain ⟨h1, -, -, h4⟩ := hCC K (pullback X π₀) V A r c d e Q y W a₀ hGS.2.2.1 hch hAV R hRA
  intro a ha hu
  have hneg : ∀ ξ ∈ components V (pullback X π₀) R, 0 ≤ ord (pullback X π₀) ξ (laurentMonomial e (-a)) := by
    intro ξ hξ
    obtain ⟨φ, -, -, hφ⟩ := h1 ξ hξ
    have hξ2 := hc hξ
    have hu' : IsUnitIn ξ (laurentMonomial e a) := NormalAffineChart.IsUnitIn.mono hξ2.2.1 hu
    have h0 : ord (pullback X π₀) ξ (laurentMonomial e a) = 0 := by
      have := ord_mul_of_isUnitIn hL (isChartPoint_of_mem hGS.2.2.1 hξ.1) hξ.2.2 hu' 1
      rw [mul_one] at this
      rw [this, ord_one hL hGS hτ hξ.1 hξ.2.2]
    rw [hφ] at h0 ⊢
    rw [map_neg, h0, neg_zero]
  obtain ⟨a₁, ha₁, a₂, ha₂, hu₂, hdiff⟩ := h4 (-a) hneg
  have h20 := hpt a₂ ha₂ hu₂
  subst h20
  rw [sub_zero] at hdiff
  have hna : -a ∈ Q := hdiff ▸ ha₁
  exact hpt a ha (isUnitIn_laurentMonomial_of_neg_mem hch hRA ha hna)
end

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ} {mt : ℕ} {τ : Fin mt → k}

theorem weightedOrderSum_mul_of_isUnitIn (hL : LocalToricStructure k τ) (hGS : IsGoodLogSetting X π₀ V) (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) {R : Subalgebra k K} (hRη : R ≤ η) {u : K}
    (hu : IsUnitIn R u) (x : K) : weightedOrderSum V (pullback X π₀) η w (u * x) = weightedOrderSum V (pullback X π₀) η w x :=
  weightedOrderSum_congr fun ξ => ord_mul_of_isUnitIn hL (isChartPoint_of_mem hGS.2.2.1 ξ.2.1) ξ.2.2.2 (NormalAffineChart.IsUnitIn.mono (hRη.trans ξ.2.2.1) hu) x

theorem weightedOrderSum_pow (hL : LocalToricStructure k τ) (hI : IdealSheafProperties k) (hGS : IsGoodLogSetting X π₀ V) (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) (hηV : η ∈ V) {R : Subalgebra k K}
    (hR : R ∈ V) (hRη : R ≤ η) {m : K} (hm : m ∈ boundaryMonoid (pullback X π₀) R) (n : ℕ) :
    weightedOrderSum V (pullback X π₀) η w (m ^ n) = n * weightedOrderSum V (pullback X π₀) η w m :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder.weightedOrderSum_pow (hL.fin K X π₀ V hGS hτ η hηV) n fun ξ =>
    ord_pow hL (isChartPoint_of_mem hGS.2.2.1 ξ.2.1) ξ.2.2.2 (pullback_subset_of_isGoodLogSetting hGS _) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.mem_boundaryMonoid_of_mem_components hI hGS hR hRη hm ξ) n

theorem weightedOrderSum_pos_of_ord_ne_zero (hL : LocalToricStructure k τ) (hI : IdealSheafProperties k) (hGS : IsGoodLogSetting X π₀ V) (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ)
    {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η) {m : K} (hm : m ∈ boundaryMonoid (pullback X π₀) R)
    (hpos : ∃ ξ : components V (pullback X π₀) η, ord (pullback X π₀) ξ.1 m ≠ 0) : 0 < weightedOrderSum V (pullback X π₀) η w m := by
  have hnn : ∀ ξ : components V (pullback X π₀) η, 0 ≤ ord (pullback X π₀) ξ.1 m := fun ξ =>
    ord_nonneg hL (isChartPoint_of_mem hGS.2.2.1 ξ.2.1) ξ.2.2.2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.mem_boundaryMonoid_of_mem_components hI hGS hR hRη hm ξ)
  obtain ⟨ξ, hξ⟩ := hpos
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder.weightedOrderSum_pos (hL.fin K X π₀ V hGS hτ η hηV) hw hnn ⟨ξ, lt_of_le_of_ne (hnn ξ) (Ne.symm hξ)⟩

variable {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
  {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem starIdeal_eq_spanIn_weightAtLeastMonomials (hL : LocalToricStructure k τ) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialEqUnitMulLogMonomial : MonomialEqUnitMulLogCoordMonomial k) (hGS : IsGoodLogSetting X π₀ V) (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R)
    (hAch : IsToricLogChart T (pullback X π₀) A e Q y W a₀) {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ spec A) (hle : R₁ ≤ η) (N : ℕ) :
    starIdeal V (pullback X π₀) η w N R₁ = spanIn R₁ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.weightAtLeastMonomials V (pullback X π₀) η w N e Q) := by
  unfold starIdeal
  apply Set.Subset.antisymm
  · have : {m | m ∈ boundaryMonoid (pullback X π₀) R₁ ∧ (R₁ ≤ η → (N : ℚ) ≤ weightedOrderSum V (pullback X π₀) η w m)} ⊆
        (Submodule.span R₁ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.weightAtLeastMonomials V (pullback X π₀) η w N e Q) : Set K) := by
      rintro m ⟨hm, hcond⟩
      obtain ⟨a, ha, hu⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.exists_isUnitIn_div_laurentMonomial hCG hMonomialEqUnitMulLogMonomial hAch hR₁ hm
      have hsplit : m = (m / laurentMonomial e a) * laurentMonomial e a := by
        field_simp [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a]
      have hw' : weightedOrderSum V (pullback X π₀) η w m = weightedOrderSum V (pullback X π₀) η w (laurentMonomial e a) := by
        conv_lhs => rw [hsplit]
        exact weightedOrderSum_mul_of_isUnitIn hL hGS hτ hle hu _
      have hE : laurentMonomial e a ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.weightAtLeastMonomials V (pullback X π₀) η w N e Q := ⟨a, ha, rfl, hw' ▸ hcond hle⟩
      have : m = (⟨m / laurentMonomial e a, hu.1⟩ : R₁) • laurentMonomial e a := by
        rw [Subalgebra.smul_def]; exact hsplit
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hE)
    exact Submodule.span_le.mpr this
  · apply Submodule.span_mono
    rintro x ⟨a, ha, rfl, hN⟩
    exact ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_boundaryMonoid hAch hR₁ (pullback_subset_of_isGoodLogSetting hGS _) ha, fun _ => hN⟩

theorem exists_weightedOrderSum_laurentMonomial_pos (hB : ChartAxioms k) (hVar : VarietyProperties k) (hL : LocalToricStructure k τ) (hI : IdealSheafProperties k) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialEqUnitMulLogMonomial : MonomialEqUnitMulLogCoordMonomial k)
    (hGS : IsGoodLogSetting X π₀ V) (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ) (hAch : IsToricLogChart T (pullback X π₀) A e Q y W a₀)
    {R : Subalgebra k K} (hRA : R ∈ spec A) (hR : R ∈ V) (hRη : R ≤ η)
    (hne : (components V (pullback X π₀) η).Nonempty) : ∃ a ∈ Q, 0 < weightedOrderSum V (pullback X π₀) η w (laurentMonomial e a) := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  have hξ₀' := hξ₀
  obtain ⟨hξ₀V, hηξ₀, hcomp⟩ := hξ₀'
  have hξ₀A : ξ₀ ∈ spec A := mem_spec_of_le_of_mem hB hVar hGS.2.2.1 hRA hR hξ₀V (hRη.trans hηξ₀)
  obtain ⟨g, hg, hgnu, -⟩ := hcomp.2
  obtain ⟨a, ha, hu⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.exists_isUnitIn_div_laurentMonomial hCG hMonomialEqUnitMulLogMonomial hAch hξ₀A hg
  have hma := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_boundaryMonoid hAch hRA (pullback_subset_of_isGoodLogSetting hGS _) ha
  refine ⟨a, ha, weightedOrderSum_pos_of_ord_ne_zero hL hI hGS hτ hηV hw hR hRη hma ⟨⟨ξ₀, hξ₀⟩, fun h0 => hgnu ?_⟩⟩
  have hua : IsUnitIn ξ₀ (laurentMonomial e a) := (ord_eq_zero_iff_isUnitIn hL (isChartPoint_of_mem hGS.2.2.1 hξ₀V) hcomp
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.mem_boundaryMonoid_of_mem_components hI hGS hR hRη hma ⟨ξ₀, hξ₀⟩)).1 h0
  have : g = (g / laurentMonomial e a) * laurentMonomial e a := by field_simp [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a]
  rw [this]; exact NormalAffineChart.IsUnitIn.mul hu hua

theorem exists_isUnitIn_weightedOrderSum_pos_of_not_le (hL : LocalToricStructure k τ) (hI : IdealSheafProperties k) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialEqUnitMulLogMonomial : MonomialEqUnitMulLogCoordMonomial k)
    (hGS : IsGoodLogSetting X π₀ V) (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) (hηV : η ∈ V) (hηS : IsStratum (pullback X π₀) η) (hw : ∀ ξ, 0 < w ξ)
    (hAch : IsToricLogChart T (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V)
    {R : Subalgebra k K} (hRA : R ∈ spec A) (hRη : R ≤ η)
    (hU : ∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → R ≤ ρ)
    {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ spec A) (hn : ¬ R₁ ≤ η) :
    ∃ a ∈ Q, IsUnitIn R₁ (laurentMonomial e a) ∧ 0 < weightedOrderSum V (pullback X π₀) η w (laurentMonomial e a) := by
  have hRV := hAV hRA
  have hR₁V := hAV hR₁
  have hVv := hGS.2.2.1
  have hsub := pullback_subset_of_isGoodLogSetting hGS
  have h1 : (1 : K) ∈ boundaryMonoid (pullback X π₀) R₁ := one_mem_boundaryMonoid (hsub _)
  obtain ⟨ρ₁, hρ₁V, hR₁ρ₁, hρ₁S, -, hρ₁c⟩ := hL.face K X π₀ V hGS hτ R₁ hR₁V 1 h1
  have hord1 : ∀ ξ ∈ components V (pullback X π₀) R₁, ord (pullback X π₀) ξ 1 = 0 := fun ξ hξ =>
    (ord_eq_zero_iff_isUnitIn hL (isChartPoint_of_mem hVv hξ.1) hξ.2.2 (one_mem_boundaryMonoid (hsub _))).2 (NormalAffineChart.isUnitIn_one ξ)
  have hcR₁ : ∀ ξ ∈ components V (pullback X π₀) R₁, ρ₁ ≤ ξ := fun ξ hξ => (hρ₁c ξ hξ).2 (hord1 ξ hξ)
  have hRρ₁ : R ≤ ρ₁ := hU R₁ hR₁ ρ₁ ⟨hρ₁V, hρ₁S⟩ hR₁ρ₁
  obtain ⟨⟨m, hm, hmu, hmc⟩, -⟩ := hL.gen K X π₀ V hGS hτ R hRV ρ₁ hρ₁V hRρ₁
  have hclaim : ∃ ξ₀ ∈ components V (pullback X π₀) η, ¬ ρ₁ ≤ ξ₀ := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨mη, hmη, -, hmηc⟩, -⟩ := hL.gen K X π₀ V hGS hτ R hRV η hηV hRη
    have hmηρ : mη ∈ boundaryMonoid (pullback X π₀) ρ₁ := boundaryMonoid_pullback_subset_of_le hI hGS hRV hρ₁V hRρ₁ hmη
    obtain ⟨η'', hη''V, hρη'', hη''S, -, hη''c⟩ := hL.face K X π₀ V hGS hτ ρ₁ hρ₁V mη hmηρ
    have hceq : components V (pullback X π₀) η'' = components V (pullback X π₀) η := by
      ext ξ
      constructor
      · rintro ⟨hξV, hη''ξ, hξc⟩
        have hξρ : ξ ∈ components V (pullback X π₀) ρ₁ := ⟨hξV, hρη''.trans hη''ξ, hξc⟩
        have h0 := (hη''c ξ hξρ).1 hη''ξ
        have hξR : ξ ∈ components V (pullback X π₀) R := ⟨hξV, hRρ₁.trans (hρη''.trans hη''ξ), hξc⟩
        exact ⟨hξV, (hmηc ξ hξR).2 h0, hξc⟩
      · rintro ⟨hξV, hηξ, hξc⟩
        have hξρ : ξ ∈ components V (pullback X π₀) ρ₁ := ⟨hξV, hcon ξ ⟨hξV, hηξ, hξc⟩, hξc⟩
        have hξR : ξ ∈ components V (pullback X π₀) R := ⟨hξV, hRη.trans hηξ, hξc⟩
        exact ⟨hξV, (hη''c ξ hξρ).2 ((hmηc ξ hξR).1 hηξ), hξc⟩
    have heq := hL.uniq K X π₀ V hGS hτ R hRV η'' hη''V η hηV (hRρ₁.trans hρη'') hRη hη''S hηS hceq
    exact hn (hR₁ρ₁.trans (heq ▸ hρη''))
  obtain ⟨ξ₀, hξ₀, hnle⟩ := hclaim
  have hξ₀R : ξ₀ ∈ components V (pullback X π₀) R := ⟨hξ₀.1, hRη.trans hξ₀.2.1, hξ₀.2.2⟩
  have hord : ord (pullback X π₀) ξ₀ m ≠ 0 := fun h0 => hnle ((hmc ξ₀ hξ₀R).2 h0)
  obtain ⟨a, ha, hu⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.exists_isUnitIn_div_laurentMonomial hCG hMonomialEqUnitMulLogMonomial hAch hRA hm
  have hsplit : laurentMonomial e a = (m / laurentMonomial e a)⁻¹ * m := by
    field_simp [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a, hm.2.1]
  have hwe : weightedOrderSum V (pullback X π₀) η w (laurentMonomial e a) = weightedOrderSum V (pullback X π₀) η w m := by
    rw [hsplit]; exact weightedOrderSum_mul_of_isUnitIn hL hGS hτ hRη (NormalAffineChart.IsUnitIn.inv hu) m
  have hpos : 0 < weightedOrderSum V (pullback X π₀) η w (laurentMonomial e a) := by
    rw [hwe]; exact weightedOrderSum_pos_of_ord_ne_zero hL hI hGS hτ hηV hw hRV hRη hm ⟨⟨ξ₀, hξ₀⟩, hord⟩
  have huρ : IsUnitIn ρ₁ (laurentMonomial e a) := by
    rw [hsplit]; exact NormalAffineChart.IsUnitIn.mul (NormalAffineChart.IsUnitIn.mono hRρ₁ (NormalAffineChart.IsUnitIn.inv hu)) hmu
  have hmaR₁ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_boundaryMonoid hAch hR₁ (hsub _) ha
  have hmaρ₁ := boundaryMonoid_pullback_subset_of_le hI hGS hR₁V hρ₁V hR₁ρ₁ hmaR₁
  have hdivρ := (hL.div K X π₀ V hGS hτ ρ₁ hρ₁V (laurentMonomial e a) hmaρ₁ 1 (one_mem_boundaryMonoid (hsub _))).1
    (by rw [one_div]; exact huρ.2.2)
  have hdivR₁ := (hL.div K X π₀ V hGS hτ R₁ hR₁V (laurentMonomial e a) hmaR₁ 1 h1).2
    (fun ξ hξ => hdivρ ξ ⟨hξ.1, hcR₁ ξ hξ, hξ.2.2⟩)
  refine ⟨a, ha, ⟨hmaR₁.1, Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a, ?_⟩, hpos⟩
  rw [← one_div]; exact hdivR₁

theorem one_notMem_pull_of_le (hL : LocalToricStructure k τ) (hGS : IsGoodLogSetting X π₀ V) (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) {η R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    (hne : (components V (pullback X π₀) η).Nonempty) : (1 : K) ∉ pullback X π₀ R := by
  obtain ⟨ξ, hξV, hηξ, hc⟩ := hne
  obtain ⟨-, g, hg, hgu, -⟩ := hc
  intro h1
  obtain ⟨m, hm, hu⟩ := (hL.gen K X π₀ V hGS hτ R hR ξ hξV (hRη.trans hηξ)).2 g hg
  have hmR := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.isUnitIn_of_one_mem h1 hm
  have hle := hRη.trans hηξ
  apply hgu
  have h0 : m ≠ 0 := hmR.2.1
  have : g = (g / m) * m := by field_simp
  rw [this]; exact NormalAffineChart.IsUnitIn.mul hu ⟨hle hmR.1, hmR.2.1, hle hmR.2.2⟩

theorem exists_natCast_le_weightedOrderSum_nsmul (hL : LocalToricStructure k τ) (hI : IdealSheafProperties k) (hGS : IsGoodLogSetting X π₀ V) (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) (hηV : η ∈ V) {R : Subalgebra k K}
    (hR : R ∈ V) (hRη : R ≤ η) {r : ℕ} {e : Fin r → Kˣ} {a : Fin r → ℤ} (hm : laurentMonomial e a ∈ boundaryMonoid (pullback X π₀) R)
    (hpos : 0 < weightedOrderSum V (pullback X π₀) η w (laurentMonomial e a)) (N : ℕ) :
    ∃ n : ℕ, (N : ℚ) ≤ weightedOrderSum V (pullback X π₀) η w (laurentMonomial e (n • a)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((N : ℚ) / weightedOrderSum V (pullback X π₀) η w (laurentMonomial e a))
  refine ⟨n, ?_⟩
  rw [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_nsmul, weightedOrderSum_pow hL hI hGS hτ hηV hR hRη hm n]
  rwa [div_le_iff₀ hpos] at hn
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.StarIdealWeightedOrder
