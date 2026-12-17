import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HomogeneousPullbackGenerators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open scoped Pointwise
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_image_spanIn_singleton (i : K →ₐ[k] K') (φ : K → K') (x : K) {R₀ : Subalgebra k K} {O : Subalgebra k K'}
    (hR : ∀ r ∈ R₀, i r ∈ O) (hφ : ∀ r, φ (r * x) = i r * φ x) :
    spanIn O (φ '' spanIn R₀ {x}) = spanIn O {φ x} := by
  apply Set.Subset.antisymm
  · apply spanIn_le
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hy
    rw [hφ]; exact mul_mem_spanIn (hR r hr) (subset_spanIn _ _ rfl)
  · apply spanIn_mono
    rintro _ rfl
    exact ⟨x, mem_spanIn_singleton.2 ⟨1, one_mem _, (one_mul x).symm⟩, rfl⟩

theorem spanIn_singleton_unit_mul {O : Subalgebra k K} {v y : K} (hv : IsUnitIn O v) : spanIn O {v * y} = spanIn O {y} := by
  apply Set.Subset.antisymm
  · apply spanIn_le; rintro _ rfl; exact mul_mem_spanIn hv.1 (subset_spanIn _ _ rfl)
  · apply spanIn_le; intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    have e : v⁻¹ * (v * y) = y := by field_simp [hv.2.1]
    have h := mul_mem_spanIn hv.2.2 (subset_spanIn O {v * y} (Set.mem_singleton _))
    rwa [e] at h

theorem isUnitIn_of_spanIn_eq_spanIn_mul {O : Subalgebra k K} {v y : K} (hy : y ≠ 0) (hv : v ≠ 0)
    (h : spanIn O {y} = spanIn O {v * y}) : IsUnitIn O v := by
  have h1 : y ∈ spanIn O {v * y} := by rw [← h]; exact subset_spanIn _ _ rfl
  have h2 : v * y ∈ spanIn O {y} := by rw [h]; exact subset_spanIn _ _ rfl
  obtain ⟨r, hr, hr'⟩ := mem_spanIn_singleton.1 h1
  obtain ⟨s, hs, hs'⟩ := mem_spanIn_singleton.1 h2
  have e1 : v = s := mul_right_cancel₀ hy hs'
  have e2 : v⁻¹ = r := by
    have : y * 1 = y * (r * v) := by rw [mul_one]; nth_rewrite 1 [hr']; ring
    have := mul_left_cancel₀ hy this
    field_simp; linear_combination this
  exact ⟨e1 ▸ hs, hv, e2 ▸ hr⟩

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem mem_wallValuationRings_iff (hB : SubalgebraSpecProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K}
    (hc : IsCubeOneVariable A B i μ N) {D R₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ spec D) {f g : A.K} (hf : f ≠ 0) (hg : g ≠ 0)
    (ha : pullback A.space a R₀ = spanIn R₀ {f}) (hb : pullback A.space b R₀ = spanIn R₀ {g}) (O : Subalgebra k B.K) :
    O ∈ DescentIdeals.wallValuationRings A B i μ M a b R₀ ↔ IsValuationSubalgebra O ∧ adjoinInvUnitImages i D R₀ (normalizedAdjoinUnitAndElem i D (μ ^ M * i (g / f)) μ) ≤ O := by
  set w := μ ^ M * i (g / f) with hw
  have hμ0 : μ ≠ 0 := ne_zero_of_isCubeOneVariable hc
  have hif : i f ≠ 0 := (map_ne_zero i).2 hf
  have hig : i g ≠ 0 := (map_ne_zero i).2 hg
  have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ0) ((map_ne_zero i).2 (div_ne_zero hg hf))
  have hwf : μ ^ M * i g = w * i f := by rw [hw, map_div₀]; field_simp
  have hDR : D ≤ R₀ := ((hB.spec_iff.mp hR₀).2).1
  have hφ : ∀ r, (fun y => μ ^ M * i y) (r * g) = i r * (fun y => μ ^ M * i y) g := fun r => by
    simp only [map_mul]; ring
  constructor
  · rintro ⟨hO, hRO, hμO, hsp⟩
    have hR : ∀ r ∈ R₀, i r ∈ O := fun r hr => hRO hr
    rw [ha, hb, spanIn_image_spanIn_singleton i i f hR (fun r => map_mul i r f), spanIn_image_spanIn_singleton i _ g hR hφ] at hsp
    rw [hwf] at hsp
    have hu := isUnitIn_of_spanIn_eq_spanIn_mul hif hw0 hsp
    refine ⟨hO, Algebra.adjoin_le ?_⟩
    rintro x (hx | ⟨t, ht, htu, rfl⟩)
    · exact normalizedAdjoinUnitAndElem_le_of_isValuationSubalgebra i D w μ hB hO (fun d hd => hR d (hDR hd)) hu.1 hu.2.2 hμO hx
    · rw [← map_inv₀]; exact hR _ htu.2.2
  · rintro ⟨hO, hle⟩
    have hR : ∀ r ∈ R₀, i r ∈ O := fun r hr => hle (map_mem_adjoinInvUnitImages hB i hR₀ (fun d hd => map_mem_normalizedAdjoinUnitAndElem i D w μ hd) hr)
    have hwO : IsUnitIn O w := ⟨hle (le_adjoinInvUnitImages _ _ _ _ (unit_mem_normalizedAdjoinUnitAndElem i D w μ)), hw0, hle (le_adjoinInvUnitImages _ _ _ _ (inv_unit_mem_normalizedAdjoinUnitAndElem i D w μ))⟩
    refine ⟨hO, fun r hr => hR r hr, hle (le_adjoinInvUnitImages _ _ _ _ (elem_mem_normalizedAdjoinUnitAndElem i D w μ)), ?_⟩
    rw [ha, hb, spanIn_image_spanIn_singleton i i f hR (fun r => map_mul i r f), spanIn_image_spanIn_singleton i _ g hR hφ]
    rw [hwf, spanIn_singleton_unit_mul hwO]

theorem exists_ne_zero_map_mem_integralClosureIdeal_pow (hIc : IntegralClosureProperties k) (hB : SubalgebraSpecProperties k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {i : K →ₐ[k] K'} {μ : K'} {G : TorusGrading k K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {D : Subalgebra k K} {M : ℕ} {c : K} (hc0 : c ≠ 0)
    (hμ0 : μ ≠ 0) {S : Set K'} (hSSubset : S ⊆ normalizedAdjoinUnitAndElem i D (μ ^ M * i c) μ)
    (hEc : ∀ y, i y ∈ normalizedAdjoinUnitAndElem i D (μ ^ M * i c) μ → y ∈ D) {s0 : K'} (hs0 : s0 ∈ S) (hs00 : s0 ≠ 0)
    (hsh : IsHomogeneous G s0) : ∃ d, d ≠ 0 ∧ d ∈ D ∧ i d ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (normalizedAdjoinUnitAndElem i D (μ ^ M * i c) μ) (S ^ M) := by
  set E := normalizedAdjoinUnitAndElem i D (μ ^ M * i c) μ
  obtain ⟨e, y, hy⟩ := exists_hasWeight_of_isHomogeneous hG hsh
  have hy0 : y ≠ 0 := by rintro rfl; apply hs00; rw [hy]; simp
  have hic : i c ≠ 0 := (map_ne_zero i).2 hc0
  refine ⟨y ^ M * c ^ (-e), mul_ne_zero (pow_ne_zero _ hy0) (zpow_ne_zero _ hc0), ?_⟩
  have hval : i (y ^ M * c ^ (-e)) = (μ ^ M * i c) ^ (-e) * s0 ^ M := by
    rw [hy, map_mul, map_pow, map_zpow₀, mul_zpow, mul_pow]
    have h1 : ((μ ^ M) ^ (-e) : K') * (μ ^ e) ^ M = 1 := by
      rw [← zpow_natCast, ← zpow_natCast (μ ^ e), ← zpow_mul, ← zpow_mul, ← zpow_add₀ hμ0]
      ring_nf; simp
    rw [show ((μ ^ M) ^ (-e) * i c ^ (-e) * (i y ^ M * (μ ^ e) ^ M) : K') =
      i y ^ M * i c ^ (-e) * ((μ ^ M) ^ (-e) * (μ ^ e) ^ M) by ring, h1, mul_one]
  have hmem : i (y ^ M * c ^ (-e)) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal E (S ^ M) := by
    rw [hval]
    apply hIc.span.2.2.1
    exact mul_mem_spanIn (unit_zpow_mem_normalizedAdjoinUnitAndElem i D _ μ (-e)) (subset_spanIn _ _ (Set.pow_mem_pow hs0))
  refine ⟨hEc _ ?_, hmem⟩
  exact (hIc.sub (isNormal_normalizedAdjoinUnitAndElem i D _ μ hB) (pow_subset_of_subset hSSubset M) hmem).1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
