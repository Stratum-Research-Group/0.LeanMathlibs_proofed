import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartData
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

open Classical in
theorem weightedOrder_eq_sum_fin {V : BirationalSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K} (w : components V π η → ℚ) (x : K)
    {S : Set (Subalgebra k K)} (hsub : components V π η ⊆ S) {n : ℕ} (f : Fin n → Subalgebra k K)
    (hinj : Function.Injective f) (hsurj : ∀ ξ ∈ S, ∃ i, f i = ξ) :
    weightedOrder V π η w x = ∑ i, (if h : f i ∈ components V π η then w ⟨f i, h⟩ * (ord π (f i) x : ℚ) else 0) := by
  classical
  let G : Subalgebra k K → ℚ := fun ξ => if h : ξ ∈ components V π η then w ⟨ξ, h⟩ * (ord π ξ x : ℚ) else 0
  have e1 : weightedOrder V π η w x = ∑ᶠ ξ ∈ components V π η, G ξ := by
    unfold weightedOrder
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

variable {X : BirationalSpace k K} {π₀ : IdealSheaf k K} {V : BirationalSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ}

theorem logChartData_nonempty (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hCC : ComponentsEqChartFacets k)
    (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ)
    (hint : ∀ m ∈ monomials (pullback X π₀) η, ∃ z : ℤ, weightedOrder V (pullback X π₀) η w m = z)
    (hcard : 2 ≤ (components V (pullback X π₀) η).ncard) {A : Subalgebra k K}
    {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
    {a₀ : Fin r → ℤ} (hch : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R : Subalgebra k K}
    (hRA : R ∈ spec A) (hRη : R ≤ η) (hpt : ∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0) :
    Nonempty (LogChartData V (pullback X π₀) η w e Q R) := by
  classical
  have hRV := hAV hRA
  obtain ⟨h1, -, h3, h4⟩ := hCC K X π₀ V A r c d e Q y W a₀ hGS hch hAV R hRA
  choose φf hφf using h1
  have hfin := hL.fin K X π₀ V hGS R hRV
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
  have hsumE : ∀ a, weightedOrder V (pullback X π₀) η w (laurentMonomial e a) = ∑ i, wt i * (φ i a : ℚ) := by
    intro a
    rw [weightedOrder_eq_sum_fin w _ hcR f hfinj hfs]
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
  · obtain ⟨⟨m, hm, -, hmc⟩, -⟩ := hL.gen K X π₀ V hGS R hRV η hηV hRη
    obtain ⟨b, hb, hu⟩ := exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorEqUnitMulMonomial hch hRA hm
    refine ⟨b, hb, fun i => ?_⟩
    have hord : ord (pullback X π₀) (f i) (laurentMonomial e b) = ord (pullback X π₀) (f i) m := by
      have hsplit : m = (m / laurentMonomial e b) * laurentMonomial e b := by field_simp [MonomialNonUnits.laurentMonomial_ne_zero e b]
      conv_rhs => rw [hsplit]
      exact (ord_unit_mul hL (isPoint_of_mem hGS.2.2.1 (hfm i).1) (hfm i).2.2 (LocalSubalgebras.IsUnitIn.mono (hfm i).2.1 hu) _).symm
    rw [← hφE, hord, hwpos, ← hmc (f i) (hfm i)]
    exact ⟨fun h => ⟨(hfm i).1, h, (hfm i).2.2⟩, fun h => h.2.1⟩
  · intro a
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := exists_sub_eq_of_closure_eq_top hch.2.2.2.1 a
    have hmη : ∀ b ∈ Q, laurentMonomial e b ∈ monomials (pullback X π₀) η := fun b hb =>
      monomials_pullback_subset_of_le hI hGS hRV hηV hRη (laurentMonomial_mem_monomials_of_isLogChart hch hRA (pullback_subset_of_isGoodOver hGS _) hb)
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

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
