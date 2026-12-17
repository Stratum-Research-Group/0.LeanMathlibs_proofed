import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StarIdealCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {T : EtaleChartStructure k}

theorem inv_laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : (laurentMonomial e a)⁻¹ = laurentMonomial e (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_add, add_neg_cancel, Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_zero]

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [sub_eq_add_neg, Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_add, ← inv_laurentMonomial, div_eq_mul_inv]

variable {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem isUnitIn_laurentMonomial_of_neg_mem (h : IsToricLogChart T π A e Q y W a₀) {R : Subalgebra k K} (hR : R ∈ spec A) {a : Fin r → ℤ}
    (ha : a ∈ Q) (hna : -a ∈ Q) : IsUnitIn R (laurentMonomial e a) :=
  ⟨le_of_mem_spec hR (laurentMonomial_mem_of_isToricLogChart h ha), Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a, by
    rw [inv_laurentMonomial]; exact le_of_mem_spec hR (laurentMonomial_mem_of_isToricLogChart h hna)⟩
end

structure LogChartData {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (V : PointSpace k K) (π : IdealSheaf k K) (η : Subalgebra k K)
    (w : components V π η → ℚ) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (R : Subalgebra k K) where
  n : ℕ
  f : Fin n → Subalgebra k K
  φ : Fin n → ((Fin r → ℤ) →+ ℤ)
  wt : Fin n → ℚ
  mem : ∀ i, f i ∈ components V π R
  surj : ∀ ξ ∈ components V π R, ∃ i, f i = ξ
  ordE : ∀ i a, ord π (f i) (laurentMonomial e a) = φ i a
  wsumE : ∀ a ∈ Q, weightedOrderSum V π η w (laurentMonomial e a) = ∑ i, wt i * (φ i a : ℚ)
  wnn : ∀ i, 0 ≤ wt i
  wpos : ∀ i, 0 < wt i ↔ f i ∈ components V π η
  memQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ φ i a
  pointed : ∀ a ∈ Q, -a ∈ Q → a = 0
  inj : Function.Injective φ
  facet : ∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)
  two : 2 ≤ {i | 0 < wt i}.ncard
  face : ∃ b ∈ Q, ∀ i, φ i b = 0 ↔ 0 < wt i
  integ : ∀ a, ∃ z : ℤ, ∑ i, wt i * (φ i a : ℚ) = z

def LogChartData.ofComponentsEq {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {V : PointSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K}
    {w : components V π η → ℚ} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {R R₂ : Subalgebra k K}
    (D : LogChartData V π η w e Q R) (h : components V π R₂ = components V π R) : LogChartData V π η w e Q R₂ :=
  { D with mem := fun i => h ▸ D.mem i, surj := fun ξ hξ => D.surj ξ (h ▸ hξ) }

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {πb : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K}

theorem ord_one (hL : OrdIsMonoidValuation k) (hGS : StarSubdivisionSetting T πb V η) {ξ : Subalgebra k K} (hξV : ξ ∈ V)
    (hξc : IsBoundaryComponent (πb) ξ) : ord (πb) ξ 1 = 0 :=
  (ord_eq_zero_iff_isUnitIn hL (isChartPoint_of_mem hGS.var hξV) hξc (one_mem_boundaryMonoid (boundaryIdeal_subset hGS _))).2 (NormalAffineChart.isUnitIn_one ξ)

theorem eq_zero_of_isUnitIn_of_components_subset (hL : OrdIsMonoidValuation k) (hCC : LogChartComponentsAreFacets k T) (hGS : StarSubdivisionSetting T πb V η) {A : Subalgebra k K}
    {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
    {a₀ : Fin r → ℤ} (hch : IsToricLogChart T (πb) A e Q y W a₀) (hAV : spec A ⊆ V) {R R₂ : Subalgebra k K}
    (hRA : R ∈ spec A) (hR₂A : R₂ ∈ spec A) (hpt : ∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0)
    (hc : components V (πb) R ⊆ components V (πb) R₂) :
    ∀ a ∈ Q, IsUnitIn R₂ (laurentMonomial e a) → a = 0 := by
  obtain ⟨h1, -, -, h4⟩ := hCC K (πb) V A r c d e Q y W a₀ hGS.var hch hAV R hRA
  intro a ha hu
  have hneg : ∀ ξ ∈ components V (πb) R, 0 ≤ ord (πb) ξ (laurentMonomial e (-a)) := by
    intro ξ hξ
    obtain ⟨φ, -, -, hφ⟩ := h1 ξ hξ
    have hξ2 := hc hξ
    have hu' : IsUnitIn ξ (laurentMonomial e a) := NormalAffineChart.IsUnitIn.mono hξ2.2.1 hu
    have h0 : ord (πb) ξ (laurentMonomial e a) = 0 := by
      have := ord_unit_mul hL (isChartPoint_of_mem hGS.var hξ.1) hξ.2.2 hu' 1
      rw [mul_one] at this
      rw [this, ord_one hL hGS hξ.1 hξ.2.2]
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
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {T : EtaleChartStructure k}

open Classical in
theorem weightedOrderSum_eq_sum_fin {V : PointSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K} (w : components V π η → ℚ) (x : K)
    {S : Set (Subalgebra k K)} (hsub : components V π η ⊆ S) {n : ℕ} (f : Fin n → Subalgebra k K)
    (hinj : Function.Injective f) (hsurj : ∀ ξ ∈ S, ∃ i, f i = ξ) :
    weightedOrderSum V π η w x = ∑ i, (if h : f i ∈ components V π η then w ⟨f i, h⟩ * (ord π (f i) x : ℚ) else 0) := by
  classical
  let G : Subalgebra k K → ℚ := fun ξ => if h : ξ ∈ components V π η then w ⟨ξ, h⟩ * (ord π ξ x : ℚ) else 0
  have e1 : weightedOrderSum V π η w x = ∑ᶠ ξ ∈ components V π η, G ξ := by
    unfold weightedOrderSum
    rw [← finsum_set_coe_eq_finsum_mem]
    exact finsum_congr fun ξ => by simp [G, ξ.2]
  have e2 : ∑ᶠ ξ ∈ components V π η, G ξ = ∑ᶠ ξ ∈ Set.range f, G ξ := by
    apply finsum_mem_inter_support_eq
    ext ξ
    simp only [Set.mem_inter_iff, Function.mem_support]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hsurj ξ (hsub h1), h2⟩
    · rintro ⟨-, h2⟩
      refine ⟨?_, h2⟩
      by_contra h
      exact h2 (by simp [G, h])
  rw [e1, e2, finsum_mem_range hinj, finsum_eq_sum_of_fintype]

variable {πb : IdealSheaf k K} {V : PointSpace k K} {η : Subalgebra k K} {w : components V (πb) η → ℚ}

theorem logChartData_nonempty (hI : IdealSheafProperties k) (hL : OrdIsMonoidValuation k) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialUnitLogCoord : MonomialEqUnitMulLogCoordMonomial k) (hCC : LogChartComponentsAreFacets k T)
    (hGS : StarSubdivisionSetting T πb V η) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ)
    (hint : ∀ m ∈ boundaryMonoid (πb) η, ∃ z : ℤ, weightedOrderSum V (πb) η w m = z)
    (hcard : 2 ≤ (components V (πb) η).ncard) {A : Subalgebra k K}
    {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
    {a₀ : Fin r → ℤ} (hch : IsToricLogChart T (πb) A e Q y W a₀) (hAV : spec A ⊆ V) {R : Subalgebra k K}
    (hRA : R ∈ spec A) (hRη : R ≤ η) (hpt : ∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0) :
    Nonempty (LogChartData V (πb) η w e Q R) := by
  classical
  have hRV := hAV hRA
  obtain ⟨h1, -, h3, h4⟩ := hCC K (πb) V A r c d e Q y W a₀ hGS.var hch hAV R hRA
  choose φf hφf using h1
  have hfin := hGS.fin R hRV
  have : Finite (components V (πb) R) := hfin.to_subtype
  let eqv := Finite.equivFin (components V (πb) R)
  let f : Fin (Nat.card (components V (πb) R)) → Subalgebra k K := fun i => (eqv.symm i).1
  have hfm : ∀ i, f i ∈ components V (πb) R := fun i => (eqv.symm i).2
  have hfinj : Function.Injective f := fun i j h => eqv.symm.injective (Subtype.ext h)
  have hfs : ∀ ξ ∈ components V (πb) R, ∃ i, f i = ξ := fun ξ hξ =>
    ⟨eqv ⟨ξ, hξ⟩, congrArg Subtype.val (eqv.symm_apply_apply ⟨ξ, hξ⟩)⟩
  let φ : Fin (Nat.card (components V (πb) R)) → ((Fin r → ℤ) →+ ℤ) := fun i => φf (f i) (hfm i)
  have hφE : ∀ i a, ord (πb) (f i) (laurentMonomial e a) = φ i a := fun i a => (hφf (f i) (hfm i)).2.2 a
  let wt : Fin (Nat.card (components V (πb) R)) → ℚ := fun i =>
    if h : f i ∈ components V (πb) η then w ⟨f i, h⟩ else 0
  have hwpos : ∀ i, 0 < wt i ↔ f i ∈ components V (πb) η := by
    intro i
    by_cases h : f i ∈ components V (πb) η
    · simp only [wt, dif_pos h, h, iff_true]; exact hw _
    · simp [wt, h]
  have hwnn : ∀ i, 0 ≤ wt i := by
    intro i
    by_cases h : f i ∈ components V (πb) η
    · simp only [wt, dif_pos h]; exact (hw _).le
    · simp only [wt, dif_neg h, le_refl]
  have hcR : components V (πb) η ⊆ components V (πb) R := fun ξ hξ => ⟨hξ.1, hRη.trans hξ.2.1, hξ.2.2⟩
  have hsumE : ∀ a, weightedOrderSum V (πb) η w (laurentMonomial e a) = ∑ i, wt i * (φ i a : ℚ) := by
    intro a
    rw [weightedOrderSum_eq_sum_fin w _ hcR f hfinj hfs]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : f i ∈ components V (πb) η
    · simp only [wt, dif_pos h, hφE]
    · simp only [wt, dif_neg h, zero_mul]
  refine ⟨⟨Nat.card (components V (πb) R), f, φ, wt, hfm, hfs, hφE, fun a _ => hsumE a, hwnn, hwpos, ?_, ?_,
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
  · have hset : {i | 0 < wt i} = {i | f i ∈ components V (πb) η} := by
      ext i; exact hwpos i
    have himg : f '' {i | f i ∈ components V (πb) η} = components V (πb) η := by
      ext ξ
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hξ
        obtain ⟨i, rfl⟩ := hfs ξ (hcR hξ)
        exact ⟨i, hξ, rfl⟩
    rw [hset, ← Set.ncard_image_of_injective _ hfinj, himg]
    exact hcard
  · obtain ⟨⟨m, hm, -, hmc⟩, -⟩ := hGS.gen R hRV η hηV hRη
    obtain ⟨b, hb, hu⟩ := exists_isUnitIn_div_laurentMonomial hCG hMonomialUnitLogCoord hch hRA hm
    refine ⟨b, hb, fun i => ?_⟩
    have hord : ord (πb) (f i) (laurentMonomial e b) = ord (πb) (f i) m := by
      have hsplit : m = (m / laurentMonomial e b) * laurentMonomial e b := by field_simp [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e b]
      conv_rhs => rw [hsplit]
      exact (ord_unit_mul hL (isChartPoint_of_mem hGS.var (hfm i).1) (hfm i).2.2 (NormalAffineChart.IsUnitIn.mono (hfm i).2.1 hu) _).symm
    rw [← hφE, hord, hwpos, ← hmc (f i) (hfm i)]
    exact ⟨fun h => ⟨(hfm i).1, h, (hfm i).2.2⟩, fun h => h.2.1⟩
  · intro a
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := exists_eq_sub_of_closure_eq_top hch.2.2.2.1 a
    have hmη : ∀ b ∈ Q, laurentMonomial e b ∈ boundaryMonoid (πb) η := fun b hb =>
      boundaryMonoid_subset_of_le hI hGS hRV hηV hRη (laurentMonomial_mem_boundaryMonoid_of_isToricLogChart hch hRA (boundaryIdeal_subset hGS _) hb)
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

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
