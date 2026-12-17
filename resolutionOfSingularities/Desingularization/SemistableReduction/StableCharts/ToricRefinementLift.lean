import Desingularization.SemistableReduction.StableCharts.ToricRefinementStability
import Desingularization.SemistableReduction.ChartsOfValuations.ChartMonomialProperties
import Desingularization.SemistableReduction.ChartsOfValuations.ToricAdjoinChart
import Desingularization.SemistableReduction.ChartsOfValuations.ToricChartRefinement
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra Desingularization.SemistableReduction.Charts
namespace LocalHenselizationToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem laurentMonomial_laurentMonomial {ι κ : Type} [Fintype ι] [Fintype κ] {u : ι → Ω} (hu : ∀ i, u i ≠ 0) (c : κ → ι → ℤ)
    (β : κ → ℤ) : laurentMonomial (fun j => laurentMonomial u (c j)) β = laurentMonomial u (∑ j, β j • c j) := by
  rw [Desingularization.SemistableReduction.Charts.MonomialDivisibility.laurentMonomial_sum hu]
  simp only [laurentMonomial_zsmul]; rfl

theorem exists_isToricRefinement_lift (hE : ChartExtendsSameResidueField k Ω w) (hCP : CoordinateIdealsPrime k Ω w) (C : MonomialChart w K) {L : IntermediateField k Ω}
    (Ĉ Ĉ' : MonomialChart w L) (hxy : Ĉ.HasParameters C.x C.y) (hT : IsToricRefinement Ĉ Ĉ') :
    ∃ C' : MonomialChart w K, IsToricRefinement C C' ∧ ∀ j, Ĉ'.x j ∈ C'.R := by
  classical
  obtain ⟨hr, hc, hx, hy⟩ := hxy
  have hx0 := C.monomialCoordinates_ne_zero
  choose b hb using hT.2.1
  set c : Fin Ĉ'.r → Fin C.r → ℤ := fun j i => b j (Fin.cast hr.symm i) with hcdef
  have hxc : ∀ j, Ĉ'.x j = laurentMonomial C.x (c j) := by
    intro j
    rw [hb j, ← Desingularization.SemistableReduction.Charts.TranscendentalAdjunction.laurentMonomial_cast hr C.x (c j)]
    congr 1
    funext i; exact hx i
  set x' : Fin Ĉ'.r → Ω := Ĉ'.x with hx'def
  have hx'K : ∀ j, x' j ∈ K := fun j =>
    (hxc j).symm ▸ Desingularization.SemistableReduction.Charts.TranscendentalAdjunction.laurentMonomial_mem_intermediateField K (fun i => C.mem_field_of_mem_localRing (C.x_mem i).1) _
  obtain ⟨e, A, he, hA0, hA⟩ := Desingularization.SemistableReduction.Charts.MonomialDivisibility.exists_eq_unit_mul_laurentMonomial_of_isDominatedBy hCP hT.1
  have hxA : ∀ i : Fin C.r, C.x i = laurentMonomial x' (A (Fin.cast hr.symm i)) := by
    intro i
    set i' := Fin.cast hr.symm i
    have hxi : Ĉ.x i' = C.x i := by rw [hx]; simp [i']
    have hm : laurentMonomial x' (A i') = laurentMonomial C.x (∑ j, A i' j • c j) := by
      rw [hx'def, show Ĉ'.x = fun j => laurentMonomial C.x (c j) from funext hxc, laurentMonomial_laurentMonomial hx0]
    have he1 : e i' = laurentMonomial C.x (Pi.single i 1 - ∑ j, A i' j • c j) := by
      have h2 := hA i'
      rw [hxi, ← hx'def, hm] at h2
      rw [sub_eq_add_neg, laurentMonomial_add hx0, laurentMonomial_neg, laurentMonomial_single, h2, mul_assoc,
        mul_inv_cancel₀ (laurentMonomial_ne_zero hx0 _), mul_one]
    have hz : Pi.single i 1 - ∑ j, A i' j • c j = 0 := by
      apply C.valIndep.2
      rw [← Desingularization.SemistableReduction.Charts.ToricMonomials.valuation_laurentMonomial, ← he1, (he i').2]
    have h3 : Pi.single i 1 = ∑ j, A i' j • c j := sub_eq_zero.1 hz
    rw [hm, ← h3, laurentMonomial_single]
  have hA1 : ∀ i : Fin C.r, ∃ j0, 0 < A (Fin.cast hr.symm i) j0 := by
    intro i
    by_contra hne
    push Not at hne
    have h0 : A (Fin.cast hr.symm i) = 0 := funext fun j => le_antisymm (hne j) (hA0 _ j)
    have := (C.x_mem i).2
    rw [hxA i, h0, laurentMonomial_zero, map_one] at this
    exact lt_irrefl _ this
  let s : Finset Ω := Finset.univ.image x'
  have hs_coe : (s : Set Ω) = Set.range x' := by simp [s]
  have hKs : K = K ⊔ IntermediateField.adjoin k (s : Set Ω) := by
    refine le_antisymm le_sup_left (sup_le le_rfl ?_)
    rw [IntermediateField.adjoin_le_iff, hs_coe]
    rintro _ ⟨j, rfl⟩; exact hx'K j
  set R' := localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (s : Set Ω)) with hR'def
  have hx'R' : ∀ j, x' j ∈ R' := fun j => le_localizationAtCenterSubalgebra _
    ((le_sup_right : Algebra.adjoin k (s : Set Ω) ≤ _) (Algebra.subset_adjoin (by rw [hs_coe]; exact ⟨j, rfl⟩)))
  have hCR' : C.R ≤ R' := le_sup_left.trans (le_localizationAtCenterSubalgebra _)
  have hx'0 : ∀ j, x' j ≠ 0 := Ĉ'.monomialCoordinates_ne_zero
  have hrr : Ĉ'.r = C.r := by rw [Ĉ'.r_eq, ← Ĉ.r_eq, hr]
  obtain ⟨C', hC'R, hC'xy, hC'W⟩ := hE K K C s Ĉ'.r C.c x' C.y R' hKs rfl
    (by intro z hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz; exact (Ĉ'.x_mem j).2.le)
    (fun j => ⟨hx'R' j, (Ĉ'.x_mem j).2⟩) (fun j => ⟨hCR' (C.y_mem j).1, (C.y_mem j).2⟩)
    (by
      intro z hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨0, zero_mem _, by rw [sub_zero]; exact MemIdealSpan.self (Sum.inl j)⟩)
    (by
      rintro (i|j)
      · obtain ⟨j0, hj0⟩ := hA1 i
        have hmem : laurentMonomial x' (A (Fin.cast hr.symm i) - Pi.single j0 1) ∈ R' := laurentMonomial_mem hx'R' (fun j => by
          have := hA0 (Fin.cast hr.symm i) j
          by_cases h : j = j0
          · subst h; simp; omega
          · simp [h]; omega)
        have : C.params (.inl i) = laurentMonomial x' (A (Fin.cast hr.symm i) - Pi.single j0 1) * Sum.elim x' C.y (.inl j0) := by
          simp only [MonomialChart.params, Sum.elim_inl]
          rw [hxA i, ← laurentMonomial_single (u := x') j0, ← laurentMonomial_add hx'0, sub_add_cancel]
        rw [this]; exact (MemIdealSpan.self _).mul_left hmem
      · exact MemIdealSpan.self (Sum.inr j))
    Ĉ'.valIndep (hrr.trans C.r_eq) C.s_eq (by rw [hrr]; exact C.dim_eq)
  have hCRC' : C.R ≤ C'.R := hC'R ▸ hCR'
  have hx'R : ∀ j, x' j ∈ C'.R := fun j => hC'R ▸ hx'R' j
  have hmx : ∀ i, C'.IsMonomial (C.x i) := fun i =>
    hC'xy.isMonomial_iff.2 ⟨1, one_mem _, map_one _, _, by rw [one_mul, hxA i]⟩
  have hmonC' : ∀ a', C'.IsMonomial (laurentMonomial C.x a') := fun a' =>
    MonomialChart.IsMonomial.prod (C := C') Finset.univ fun i _ => (hmx i).zpow _
  obtain ⟨hr', hc', hxe, hye⟩ := hC'xy
  refine ⟨C', ⟨⟨?_, hmx⟩, fun i => ⟨c (Fin.cast hr' i), by rw [hxe, ← hxc]⟩,
    ⟨rfl, hc', fun i => rfl, hye⟩, hC'W, ?_⟩, hx'R⟩
  · obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_hasMonomialDenominator_iff C.R
    refine C'.hasMonomialDenominatorsOver_of_localRing_eq hC'R hCRC' (fun g hg => (hD g).1 ?_)
    refine (sup_le hAD ?_ : C.R ⊔ Algebra.adjoin k (s : Set Ω) ≤ D) hg
    rw [Algebra.adjoin_le_iff, hs_coe]
    rintro _ ⟨j, rfl⟩
    refine (hD _).2 ⟨laurentMonomial C.x (fun i => max (-(c j i)) 0), laurentMonomial_mem (fun i => (C.x_mem i).1)
      (fun i => le_max_right _ _), hmonC' _, ?_⟩
    change x' j * _ ∈ C.R
    rw [hxc, ← laurentMonomial_add hx0]
    exact laurentMonomial_mem (fun i => (C.x_mem i).1) (fun i => by simp only [Pi.add_apply]; omega)
  · rw [hC'R, hR'def, hs_coe]
    congr 3
    ext z; constructor
    · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hr'.symm j, by rw [hxe]; simp⟩
    · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hr' i, (hxe i).symm⟩

end LocalHenselizationToricRefinement
end Desingularization.SemistableReduction.FormalFlows
