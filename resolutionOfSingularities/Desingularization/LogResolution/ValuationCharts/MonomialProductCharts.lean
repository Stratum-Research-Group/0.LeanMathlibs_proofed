import Desingularization.LogResolution.ValuationCharts.EvalAt
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.ProductChart
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization.AdjoinFractions

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
variable {κg : Subfield Ω}

theorem exists_isDominatedBy_isMonomial_productChartSubalgebra (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hG : IsGaussTuple w K.val a 1)
    (hE : HasLocalMonomialization κg w K) (C : ValuationChart w K) (hC : C.IsCenterOfFiniteType κg) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ψ ∈ adjoinRange K a ∧ ψ ≠ 0) :
    ∃ C' : ValuationChart w K, C'.IsCenterOfFiniteType κg ∧ C.IsDominatedBy C' ∧ ∀ ψ ∈ Ψ, (w ψ ≤ 1 → ψ ∈ productChartSubalgebra C' a) ∧
      ∃ u ∈ productChartSubalgebra C' a, w u = 1 ∧ ∃ m : Fin C'.r → ℤ, ψ = u * laurentMonomial C'.x m := by
  classical
  have key : ∀ ψ ∈ Ψ, ∃ P Q : MvPolynomial (Fin N) K, P ≠ 0 ∧ Q ≠ 0 ∧ ψ = evalAt K a P / evalAt K a Q := by
    intro ψ hψ
    obtain ⟨P, Q, hPQ⟩ := exists_eq_evalAt_div_evalAt_of_mem_adjoinRange (hΨ ψ hψ).1
    refine ⟨P, Q, ?_, ?_, hPQ⟩
    · rintro rfl; apply (hΨ ψ hψ).2; rw [hPQ]; simp [evalAt]
    · rintro rfl; apply (hΨ ψ hψ).2; rw [hPQ]; simp [evalAt]
  choose! P Q hP0 hQ0 hPQ using key
  choose! dP hdP hmP using fun ψ (hψ : ψ ∈ Ψ) => exists_coeff_valuation_max (w := w) (P ψ) (hP0 ψ hψ)
  choose! dQ hdQ hmQ using fun ψ (hψ : ψ ∈ Ψ) => exists_coeff_valuation_max (w := w) (Q ψ) (hQ0 ψ hψ)
  let rat : MvPolynomial (Fin N) K → (Fin N →₀ ℕ) → Finset Ω := fun p d0 =>
    p.support.image fun d => ((p.coeff d : K) : Ω) / ((p.coeff d0 : K) : Ω)
  let Ψ' : Finset Ω := Finset.univ.image C.x ∪ Ψ.biUnion fun ψ =>
    rat (P ψ) (dP ψ) ∪ rat (Q ψ) (dQ ψ) ∪ {(((P ψ).coeff (dP ψ) : K) : Ω) / (((Q ψ).coeff (dQ ψ) : K) : Ω)}
  have hrat : ∀ p d0, p.coeff d0 ≠ 0 → ∀ z ∈ rat p d0, z ∈ K ∧ z ≠ 0 := by
    intro p d0 h0 z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hz
    refine ⟨div_mem (p.coeff d).2 (p.coeff d0).2, div_ne_zero ?_ ?_⟩
    · simpa using (MvPolynomial.mem_support_iff).1 hd
    · simpa using h0
  have hΨ' : ∀ z ∈ Ψ', z ∈ K ∧ z ≠ 0 := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨C.mem_of_mem_centerRing (C.x_mem l).1, C.monomialCoords_ne_zero l⟩
    · obtain ⟨ψ, hψ, hz⟩ := Finset.mem_biUnion.1 hz
      rcases Finset.mem_union.1 hz with hz | hz
      · rcases Finset.mem_union.1 hz with hz | hz
        · exact hrat _ _ (hdP ψ hψ) z hz
        · exact hrat _ _ (hdQ ψ hψ) z hz
      · rw [Finset.mem_singleton.1 hz]
        refine ⟨div_mem (Subtype.prop _) (Subtype.prop _), div_ne_zero ?_ ?_⟩
        · simpa using hdP ψ hψ
        · simpa using hdQ ψ hψ
  obtain ⟨B, hB, hR'⟩ := hC
  have hR : C.R = centerSubalgebra w B := SetLike.coe_injective (hR'.trans (coe_centerSubalgebra (w := w) B).symm)
  obtain ⟨C', hG', hden, hsee⟩ := hE B hB Ψ' hΨ'
  have hRR : C.R ≤ C'.R := by rw [hR, ← C'.centerSubalgebra_centerRing]; exact centerSubalgebra_mono hden.1
  have hLE : C.IsDominatedBy C' := ⟨hden.mono (by rw [hR]; exact le_centerSubalgebra B) hRR,
    fun l => (hsee _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))).1⟩
  refine ⟨C', hG', hLE, fun ψ hψ => ?_⟩
  have hin : ∀ z, z ∈ rat (P ψ) (dP ψ) ∪ rat (Q ψ) (dQ ψ) ∪
      {(((P ψ).coeff (dP ψ) : K) : Ω) / (((Q ψ).coeff (dQ ψ) : K) : Ω)} → C'.IsAdaptedMonomial z :=
    fun z hz => hsee z (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨ψ, hψ, hz⟩))
  obtain ⟨UP, hUP, hUP1, hP⟩ := exists_evalAt_eq_coeff_mul_unit hw hG C' (P ψ) (dP ψ) (hdP ψ hψ) (hmP ψ hψ)
    fun d hd => hin _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)))
  obtain ⟨UQ, hUQ, hUQ1, hQ⟩ := exists_evalAt_eq_coeff_mul_unit hw hG C' (Q ψ) (dQ ψ) (hdQ ψ hψ) (hmQ ψ hψ)
    fun d hd => hin _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)))
  have hs := hin _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  set cP : Ω := (((P ψ).coeff (dP ψ) : K) : Ω)
  set cQ : Ω := (((Q ψ).coeff (dQ ψ) : K) : Ω)
  have hUQ0 : UQ ≠ 0 := by intro h; rw [h, map_zero] at hUQ1; exact zero_ne_one hUQ1
  have hcQ0 : cQ ≠ 0 := by simpa [cQ] using hdQ ψ hψ
  have hψe : ψ = cP / cQ * (UP * UQ⁻¹) := by
    rw [hPQ ψ hψ, hP, hQ]; field_simp
  have hUQi : UQ⁻¹ ∈ productChartSubalgebra C' a := inv_mem_centerSubalgebra (sup_adjoin_le_productChartSubalgebra C' hUQ) hUQ1
  have hwψ : w ψ = w (cP / cQ) := by
    rw [hψe, map_mul, map_mul, map_inv₀, hUP1, hUQ1]; simp
  refine ⟨fun h1 => ?_, ?_⟩
  · rw [hψe]
    exact mul_mem (centerRing_le_productChartSubalgebra C' (hs.2.1 (hwψ ▸ h1))) (mul_mem (sup_adjoin_le_productChartSubalgebra C' hUP) hUQi)
  · obtain ⟨e, he, he1, m, hm⟩ := (C'.isMonomial_iff).1 hs.1
    refine ⟨e * (UP * UQ⁻¹), mul_mem (centerRing_le_productChartSubalgebra C' he) (mul_mem (sup_adjoin_le_productChartSubalgebra C' hUP) hUQi), ?_, m, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, he1, hUP1, hUQ1]; simp
    · rw [hψe, hm]; ring

end Desingularization.LogResolution.LocalUniformizationCharts.ProductChart
