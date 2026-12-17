import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StarSubdivisionOrdValuation
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {T : EtaleChartStructure k}

section
variable {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem laurentMonomial_mem_of_isToricLogChart (h : IsToricLogChart T π A e Q y W a₀) {a : Fin r → ℤ} (ha : a ∈ Q) : laurentMonomial e a ∈ A :=
  h.2.2.2.2.2.1 a ha

theorem laurentMonomial_mem_boundaryMonoid_of_isToricLogChart (h : IsToricLogChart T π A e Q y W a₀) {R : Subalgebra k K} (hR : R ∈ spec A) (hπ : π R ⊆ R)
    {a : Fin r → ℤ} (ha : a ∈ Q) : laurentMonomial e a ∈ boundaryMonoid π R := by
  have hAR := le_of_mem_spec hR
  have hc := h
  obtain ⟨-, -, -, -, -, -, -, hn, hrad⟩ := hc
  refine ⟨hAR (laurentMonomial_mem_of_isToricLogChart h ha), Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a, fun f hf => ?_⟩
  have hf' : f ∈ radicalIn R (π R) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad R hR] at hf'
  obtain ⟨hfR, n, hfn⟩ := hf'
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hfn
  obtain ⟨m, hm⟩ := hn a ha
  have hb : laurentMonomial e (m • a₀ - a) ∈ R := hAR (laurentMonomial_mem_of_isToricLogChart h hm)
  have hsplit : laurentMonomial e (m • a₀) = laurentMonomial e a * laurentMonomial e (m • a₀ - a) := by
    rw [← Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_add]; congr 1; abel
  refine ⟨hfR, n * m, ?_⟩
  refine Submodule.mem_span_singleton.mpr ⟨g ^ m * ⟨_, hb⟩, ?_⟩
  have hg' : (g : K) * laurentMonomial e a₀ = f ^ n := by
    rw [← hg]; rfl
  rw [pow_mul, ← hg']
  change ((g : K) ^ m * laurentMonomial e (m • a₀ - a)) * laurentMonomial e a = _
  rw [mul_pow, ← Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_nsmul, hsplit]
  ring

theorem exists_isUnitIn_div_laurentMonomial (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialUnitLogCoord : MonomialEqUnitMulLogCoordMonomial k) (h : IsToricLogChart T π A e Q y W a₀) {R : Subalgebra k K}
    (hR : R ∈ spec A) {m : K} (hm : m ∈ boundaryMonoid π R) : ∃ a ∈ Q, IsUnitIn R (m / laurentMonomial e a) := by
  have hpt : IsChartPoint R := ⟨A, h.1, hR⟩
  by_cases h1 : (1 : K) ∈ spanIn R (π R)
  · refine ⟨0, Q.zero_mem, ?_⟩
    rw [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_zero, div_one]
    obtain ⟨-, n, hn⟩ := spanIn_subset_radicalIn hm.2.2 h1
    rw [one_pow] at hn
    obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hn
    have hg' : (g : K) * m = 1 := hg
    refine ⟨hm.1, hm.2.1, ?_⟩
    have : m⁻¹ = (g : K) := by rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hm.2.1]; exact hg'
    rw [this]; exact g.2
  obtain ⟨C, φ, -, hCQ, -, hratio⟩ := hCG K π A r c d e Q y W a₀ h R hR h1
  obtain ⟨b, hb, hu⟩ := hMonomialUnitLogCoord K π R hpt C m hm
  rw [hCQ] at hb
  obtain ⟨a, ha, rfl⟩ := AddSubmonoid.mem_map.mp hb
  refine ⟨a, ha, ?_⟩
  have h1 := isUnitIn_div hu (hratio a)
  have hne1 : laurentMonomial C.e (φ a) ≠ 0 := Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero _ _
  have hne2 : laurentMonomial e a ≠ 0 := Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero _ _
  have : m / laurentMonomial C.e (φ a) / (laurentMonomial e a / laurentMonomial C.e (φ a)) = m / laurentMonomial e a := by
    field_simp
  rwa [this] at h1
end

def monomialsOfWeightGE {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (V : PointSpace k K) (π : IdealSheaf k K) (η : Subalgebra k K)
    (w : components V π η → ℚ) (N : ℕ) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) : Set K :=
  {x | ∃ a ∈ Q, x = laurentMonomial e a ∧ (N : ℚ) ≤ weightedOrderSum V π η w (laurentMonomial e a)}

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {πb : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K} {w : components V (πb) η → ℚ}

theorem mem_boundaryMonoid_component_of_le (hI : IdealSheafProperties k) (hGS : StarSubdivisionSetting T πb V η) {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    {m : K} (hm : m ∈ boundaryMonoid (πb) R) (ξ : components V (πb) η) : m ∈ boundaryMonoid (πb) ξ.1 :=
  boundaryMonoid_subset_of_le hI hGS hR ξ.2.1 (hRη.trans ξ.2.2.1) hm

theorem weightedOrderSum_unit_mul (hL : OrdIsMonoidValuation k) (hGS : StarSubdivisionSetting T πb V η) {R : Subalgebra k K} (hRη : R ≤ η) {u : K}
    (hu : IsUnitIn R u) (x : K) : weightedOrderSum V (πb) η w (u * x) = weightedOrderSum V (πb) η w x :=
  weightedOrderSum_congr fun ξ => ord_unit_mul hL (isChartPoint_of_mem hGS.var ξ.2.1) ξ.2.2.2 (NormalAffineChart.IsUnitIn.mono (hRη.trans ξ.2.2.1) hu) x

theorem weightedOrderSum_pow (hL : OrdIsMonoidValuation k) (hI : IdealSheafProperties k) (hGS : StarSubdivisionSetting T πb V η) (hηV : η ∈ V) {R : Subalgebra k K}
    (hR : R ∈ V) (hRη : R ≤ η) {m : K} (hm : m ∈ boundaryMonoid (πb) R) (n : ℕ) :
    weightedOrderSum V (πb) η w (m ^ n) = n * weightedOrderSum V (πb) η w m :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder.weightedOrderSum_pow (hGS.fin η hηV) n fun ξ =>
    ord_pow hL (isChartPoint_of_mem hGS.var ξ.2.1) ξ.2.2.2 (boundaryIdeal_subset hGS _) (mem_boundaryMonoid_component_of_le hI hGS hR hRη hm ξ) n

theorem weightedOrderSum_pos_of_ord_ne_zero (hL : OrdIsMonoidValuation k) (hI : IdealSheafProperties k) (hGS : StarSubdivisionSetting T πb V η) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ)
    {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η) {m : K} (hm : m ∈ boundaryMonoid (πb) R)
    (hpos : ∃ ξ : components V (πb) η, ord (πb) ξ.1 m ≠ 0) : 0 < weightedOrderSum V (πb) η w m := by
  have hnn : ∀ ξ : components V (πb) η, 0 ≤ ord (πb) ξ.1 m := fun ξ =>
    ord_nonneg hL (isChartPoint_of_mem hGS.var ξ.2.1) ξ.2.2.2 (mem_boundaryMonoid_component_of_le hI hGS hR hRη hm ξ)
  obtain ⟨ξ, hξ⟩ := hpos
  exact weightedOrderSum_pos (hGS.fin η hηV) hw hnn ⟨ξ, lt_of_le_of_ne (hnn ξ) (Ne.symm hξ)⟩

variable {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
  {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem starIdeal_eq_spanIn_monomialsOfWeightGE (hL : OrdIsMonoidValuation k) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialUnitLogCoord : MonomialEqUnitMulLogCoordMonomial k) (hGS : StarSubdivisionSetting T πb V η)
    (hAch : IsToricLogChart T (πb) A e Q y W a₀) {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ spec A) (hle : R₁ ≤ η) (N : ℕ) :
    starIdeal V (πb) η w N R₁ = spanIn R₁ (monomialsOfWeightGE V (πb) η w N e Q) := by
  unfold starIdeal
  apply Set.Subset.antisymm
  · have : {m | m ∈ boundaryMonoid (πb) R₁ ∧ (R₁ ≤ η → (N : ℚ) ≤ weightedOrderSum V (πb) η w m)} ⊆
        (Submodule.span R₁ (monomialsOfWeightGE V (πb) η w N e Q) : Set K) := by
      rintro m ⟨hm, hcond⟩
      obtain ⟨a, ha, hu⟩ := exists_isUnitIn_div_laurentMonomial hCG hMonomialUnitLogCoord hAch hR₁ hm
      have hsplit : m = (m / laurentMonomial e a) * laurentMonomial e a := by
        field_simp [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a]
      have hw' : weightedOrderSum V (πb) η w m = weightedOrderSum V (πb) η w (laurentMonomial e a) := by
        conv_lhs => rw [hsplit]
        exact weightedOrderSum_unit_mul hL hGS hle hu _
      have hE : laurentMonomial e a ∈ monomialsOfWeightGE V (πb) η w N e Q := ⟨a, ha, rfl, hw' ▸ hcond hle⟩
      have : m = (⟨m / laurentMonomial e a, hu.1⟩ : R₁) • laurentMonomial e a := by
        rw [Subalgebra.smul_def]; exact hsplit
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hE)
    exact Submodule.span_le.mpr this
  · apply Submodule.span_mono
    rintro x ⟨a, ha, rfl, hN⟩
    exact ⟨laurentMonomial_mem_boundaryMonoid_of_isToricLogChart hAch hR₁ (boundaryIdeal_subset hGS _) ha, fun _ => hN⟩

theorem exists_weightedOrderSum_laurentMonomial_pos (hB : ChartAxioms k) (hVar : VarietyProperties k) (hL : OrdIsMonoidValuation k) (hI : IdealSheafProperties k) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialUnitLogCoord : MonomialEqUnitMulLogCoordMonomial k)
    (hGS : StarSubdivisionSetting T πb V η) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ) (hAch : IsToricLogChart T (πb) A e Q y W a₀)
    {R : Subalgebra k K} (hRA : R ∈ spec A) (hR : R ∈ V) (hRη : R ≤ η)
    (hne : (components V (πb) η).Nonempty) : ∃ a ∈ Q, 0 < weightedOrderSum V (πb) η w (laurentMonomial e a) := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  have hξ₀' := hξ₀
  obtain ⟨hξ₀V, hηξ₀, hcomp⟩ := hξ₀'
  have hξ₀A : ξ₀ ∈ spec A := mem_spec_of_le_of_mem hB hVar hGS.var hRA hR hξ₀V (hRη.trans hηξ₀)
  obtain ⟨g, hg, hgnu, -⟩ := hcomp.2
  obtain ⟨a, ha, hu⟩ := exists_isUnitIn_div_laurentMonomial hCG hMonomialUnitLogCoord hAch hξ₀A hg
  have hma := laurentMonomial_mem_boundaryMonoid_of_isToricLogChart hAch hRA (boundaryIdeal_subset hGS _) ha
  refine ⟨a, ha, weightedOrderSum_pos_of_ord_ne_zero hL hI hGS hηV hw hR hRη hma ⟨⟨ξ₀, hξ₀⟩, fun h0 => hgnu ?_⟩⟩
  have hua : IsUnitIn ξ₀ (laurentMonomial e a) := (ord_eq_zero_iff_isUnitIn hL (isChartPoint_of_mem hGS.var hξ₀V) hcomp
    (mem_boundaryMonoid_component_of_le hI hGS hR hRη hma ⟨ξ₀, hξ₀⟩)).1 h0
  have : g = (g / laurentMonomial e a) * laurentMonomial e a := by field_simp [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a]
  rw [this]; exact NormalAffineChart.IsUnitIn.mul hu hua
end

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {πb : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K} {w : components V (πb) η → ℚ}
  {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
  {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem exists_isUnitIn_weightedOrderSum_pos_of_not_le (hL : OrdIsMonoidValuation k) (hI : IdealSheafProperties k) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialUnitLogCoord : MonomialEqUnitMulLogCoordMonomial k)
    (hGS : StarSubdivisionSetting T πb V η) (hηV : η ∈ V) (hηS : IsStratum (πb) η) (hw : ∀ ξ, 0 < w ξ)
    (hAch : IsToricLogChart T (πb) A e Q y W a₀) (hAV : spec A ⊆ V)
    {R : Subalgebra k K} (hRA : R ∈ spec A) (hRη : R ≤ η)
    (hU : ∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (πb), R₁ ≤ ρ → R ≤ ρ)
    {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ spec A) (hn : ¬ R₁ ≤ η) :
    ∃ a ∈ Q, IsUnitIn R₁ (laurentMonomial e a) ∧ 0 < weightedOrderSum V (πb) η w (laurentMonomial e a) := by
  have hRV := hAV hRA
  have hR₁V := hAV hR₁
  have hVv := hGS.var
  have hsub := boundaryIdeal_subset hGS
  have h1 : (1 : K) ∈ boundaryMonoid (πb) R₁ := one_mem_boundaryMonoid (hsub _)
  obtain ⟨ρ₁, hρ₁V, hR₁ρ₁, hρ₁S, -, hρ₁c⟩ := hGS.face R₁ hR₁V 1 h1
  have hord1 : ∀ ξ ∈ components V (πb) R₁, ord (πb) ξ 1 = 0 := fun ξ hξ =>
    (ord_eq_zero_iff_isUnitIn hL (isChartPoint_of_mem hVv hξ.1) hξ.2.2 (one_mem_boundaryMonoid (hsub _))).2 (NormalAffineChart.isUnitIn_one ξ)
  have hcR₁ : ∀ ξ ∈ components V (πb) R₁, ρ₁ ≤ ξ := fun ξ hξ => (hρ₁c ξ hξ).2 (hord1 ξ hξ)
  have hRρ₁ : R ≤ ρ₁ := hU R₁ hR₁ ρ₁ ⟨hρ₁V, hρ₁S⟩ hR₁ρ₁
  obtain ⟨⟨m, hm, hmu, hmc⟩, -⟩ := hGS.gen R hRV ρ₁ hρ₁V hRρ₁
  have hclaim : ∃ ξ₀ ∈ components V (πb) η, ¬ ρ₁ ≤ ξ₀ := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨mη, hmη, -, hmηc⟩, -⟩ := hGS.gen R hRV η hηV hRη
    have hmηρ : mη ∈ boundaryMonoid (πb) ρ₁ := boundaryMonoid_subset_of_le hI hGS hRV hρ₁V hRρ₁ hmη
    obtain ⟨η'', hη''V, hρη'', hη''S, -, hη''c⟩ := hGS.face ρ₁ hρ₁V mη hmηρ
    have hceq : components V (πb) η'' = components V (πb) η := by
      ext ξ
      constructor
      · rintro ⟨hξV, hη''ξ, hξc⟩
        have hξρ : ξ ∈ components V (πb) ρ₁ := ⟨hξV, hρη''.trans hη''ξ, hξc⟩
        have h0 := (hη''c ξ hξρ).1 hη''ξ
        have hξR : ξ ∈ components V (πb) R := ⟨hξV, hRρ₁.trans (hρη''.trans hη''ξ), hξc⟩
        exact ⟨hξV, (hmηc ξ hξR).2 h0, hξc⟩
      · rintro ⟨hξV, hηξ, hξc⟩
        have hξρ : ξ ∈ components V (πb) ρ₁ := ⟨hξV, hcon ξ ⟨hξV, hηξ, hξc⟩, hξc⟩
        have hξR : ξ ∈ components V (πb) R := ⟨hξV, hRη.trans hηξ, hξc⟩
        exact ⟨hξV, (hη''c ξ hξρ).2 ((hmηc ξ hξR).1 hηξ), hξc⟩
    have heq := hGS.uniq R hRV η'' hη''V η hηV (hRρ₁.trans hρη'') hRη hη''S hηS hceq
    exact hn (hR₁ρ₁.trans (heq ▸ hρη''))
  obtain ⟨ξ₀, hξ₀, hnle⟩ := hclaim
  have hξ₀R : ξ₀ ∈ components V (πb) R := ⟨hξ₀.1, hRη.trans hξ₀.2.1, hξ₀.2.2⟩
  have hord : ord (πb) ξ₀ m ≠ 0 := fun h0 => hnle ((hmc ξ₀ hξ₀R).2 h0)
  obtain ⟨a, ha, hu⟩ := exists_isUnitIn_div_laurentMonomial hCG hMonomialUnitLogCoord hAch hRA hm
  have hsplit : laurentMonomial e a = (m / laurentMonomial e a)⁻¹ * m := by
    field_simp [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a, hm.2.1]
  have hwe : weightedOrderSum V (πb) η w (laurentMonomial e a) = weightedOrderSum V (πb) η w m := by
    rw [hsplit]; exact weightedOrderSum_unit_mul hL hGS hRη (NormalAffineChart.IsUnitIn.inv hu) m
  have hpos : 0 < weightedOrderSum V (πb) η w (laurentMonomial e a) := by
    rw [hwe]; exact weightedOrderSum_pos_of_ord_ne_zero hL hI hGS hηV hw hRV hRη hm ⟨⟨ξ₀, hξ₀⟩, hord⟩
  have huρ : IsUnitIn ρ₁ (laurentMonomial e a) := by
    rw [hsplit]; exact NormalAffineChart.IsUnitIn.mul (NormalAffineChart.IsUnitIn.mono hRρ₁ (NormalAffineChart.IsUnitIn.inv hu)) hmu
  have hmaR₁ := laurentMonomial_mem_boundaryMonoid_of_isToricLogChart hAch hR₁ (hsub _) ha
  have hmaρ₁ := boundaryMonoid_subset_of_le hI hGS hR₁V hρ₁V hR₁ρ₁ hmaR₁
  have hdivρ := (hGS.div ρ₁ hρ₁V (laurentMonomial e a) hmaρ₁ 1 (one_mem_boundaryMonoid (hsub _))).1
    (by rw [one_div]; exact huρ.2.2)
  have hdivR₁ := (hGS.div R₁ hR₁V (laurentMonomial e a) hmaR₁ 1 h1).2
    (fun ξ hξ => hdivρ ξ ⟨hξ.1, hcR₁ ξ hξ, hξ.2.2⟩)
  refine ⟨a, ha, ⟨hmaR₁.1, Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a, ?_⟩, hpos⟩
  rw [← one_div]; exact hdivR₁
end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
