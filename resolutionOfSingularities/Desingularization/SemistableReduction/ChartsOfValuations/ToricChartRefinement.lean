import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.SameResidueFieldExtension
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace ToricMonomials
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem valuation_laurentMonomial (w : Valuation Ω ℝ≥0) {ι : Type} [Fintype ι] (u : ι → Ω) (a : ι → ℤ) :
    w (laurentMonomial u a) = ∏ i, w (u i) ^ a i := by
  simp [laurentMonomial, map_prod, map_zpow₀]

theorem laurentMonomial_div_prod_mem {ι : Type} [Fintype ι] {u : ι → Ω} {R : Subalgebra k Ω} (hu0 : ∀ i, u i ≠ 0)
    (hu : ∀ i, u i ∈ R) {n : ι → ℤ} (hn : ∀ i, 0 < n i) : laurentMonomial u n / ∏ i, u i ∈ R := by
  have h1 : laurentMonomial u (n - 1) * laurentMonomial u 1 = laurentMonomial u n := by rw [← laurentMonomial_add hu0, sub_add_cancel]
  have m1 : laurentMonomial u 1 = ∏ i, u i := by simp [laurentMonomial]
  have hp : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hu0 i)
  rw [← h1, m1, mul_div_assoc, div_self hp, mul_one]
  exact laurentMonomial_mem hu (fun i => by simp only [Pi.sub_apply, Pi.one_apply]; linarith [hn i])

theorem exists_laurentMonomial_eq_mul {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Ω} {R : Subalgebra k Ω}
    (hu0 : ∀ i, u i ≠ 0) (hu : ∀ i, u i ∈ R) {n : ι → ℤ} (hn : ∀ i, 0 < n i) (j : ι) :
    ∃ q ∈ R, laurentMonomial u n = q * u j := by
  refine ⟨laurentMonomial u (n - Pi.single j 1), laurentMonomial_mem hu (fun i => ?_), ?_⟩
  · have := hn i
    by_cases h : i = j
    · subst h; simp; omega
    · simp [h]; omega
  · rw [← laurentMonomial_single (u := u) j, ← laurentMonomial_add hu0, sub_add_cancel]

end ToricMonomials

theorem existsToricRefinement_of_perronMultiplicative {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hP : PerronMultiplicative Ω w) (hE : ChartExtendsSameResidueField k Ω w) : ExistsToricRefinement k Ω w := by
  classical
  intro K C Ψ hΨ
  have hex : ∀ ψ : Ψ, ∃ e ∈ C.R, w e = 1 ∧ ∃ a : Fin C.r → ℤ, (ψ : Ω) = e * laurentMonomial C.x a :=
    fun ψ => hΨ ψ ψ.2
  choose e he he1 a ha using hex
  let S0 : Finset (Fin C.r → ℤ) := Finset.univ.image a ∪
    (Finset.univ ×ˢ Finset.univ).image (fun p : Ψ × Ψ => a p.1 - a p.2) ∪
    Finset.univ.image (fun i => Pi.single i 1)
  let S := S0.filter (fun b => w (laurentMonomial C.x b) < 1)
  obtain ⟨r'', c'', b, hrc, hvi, hlt, hker, hpos, -, hmon⟩ :=
    hP (Fin C.r) C.x C.monomialCoordinates_ne_zero S (fun a ha => (Finset.mem_filter.mp ha).2)
  have hc0 : c'' = 0 := by
    by_contra hne
    obtain ⟨l⟩ : Nonempty (Fin c'') := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
    exact b.ne_zero (.inr l) (C.valIndep.2 _ (by rw [← ToricMonomials.valuation_laurentMonomial]; exact hker l))
  subst hc0
  have hr : r'' = C.r := by simpa using hrc
  have hdec : ∀ a', laurentMonomial C.x a' = laurentMonomial (fun j => laurentMonomial C.x (b (.inl j))) (fun j => b.repr a' (.inl j)) := by
    intro a'; rw [hmon a']; simp [laurentMonomial, Fintype.prod_sum_type]
  set x' : Fin r'' → Ω := fun j => laurentMonomial C.x (b (.inl j)) with hx'def
  have hx'0 : ∀ j, x' j ≠ 0 := fun j => laurentMonomial_ne_zero C.monomialCoordinates_ne_zero _
  have hx'K : ∀ j, x' j ∈ K := fun j =>
    prod_mem (fun i _ => zpow_mem (C.mem_field_of_mem_localRing (C.x_mem i).1) _)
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
  have hmemS : ∀ a', a' ∈ S0 → w (laurentMonomial C.x a') < 1 → a' ∈ S := fun a' h1 h2 =>
    Finset.mem_filter.mpr ⟨h1, h2⟩
  have hsing : ∀ i, ∀ j, 0 < b.repr (Pi.single i 1) (.inl j) := fun i => hpos _ (hmemS _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    (by rw [laurentMonomial_single]; exact (C.x_mem i).2))
  obtain ⟨C', hC'R, hC'xy, hC'W⟩ := hE K K C s r'' C.c x' C.y R' hKs rfl
    (by intro z hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz; exact (hlt j).le)
    (fun j => ⟨hx'R' j, hlt j⟩) (fun j => ⟨hCR' (C.y_mem j).1, (C.y_mem j).2⟩)
    (by
      intro z hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨0, zero_mem _, by rw [sub_zero]; exact MemIdealSpan.self (Sum.inl j)⟩)
    (by
      rintro (i|j)
      · have h0 : 0 < r'' := hr ▸ (Fin.pos i)
        obtain ⟨q, hq, hqe⟩ := ToricMonomials.exists_laurentMonomial_eq_mul hx'0 hx'R' (hsing i) ⟨0, h0⟩
        have : C.params (.inl i) = q * Sum.elim x' C.y (.inl ⟨0, h0⟩) := by
          simp only [MonomialChart.params, Sum.elim_inl]; rw [← laurentMonomial_single (u := C.x) i, hdec, hqe]
        rw [this]; exact (MemIdealSpan.self _).mul_left hq
      · exact MemIdealSpan.self (Sum.inr j))
    hvi (hr.trans C.r_eq) C.s_eq (by rw [hr]; exact C.dim_eq)
  have hCRC' : C.R ≤ C'.R := hC'R ▸ hCR'
  have hx'R : ∀ j, x' j ∈ C'.R := fun j => hC'R ▸ hx'R' j
  have hmonC' : ∀ a', C'.IsMonomial (laurentMonomial C.x a') := fun a' =>
    hC'xy.isMonomial_iff.2 ⟨1, one_mem _, map_one _, _, by rw [one_mul, hdec a']⟩
  have hsees : ∀ (e0 : Ω) (a' : Fin C.r → ℤ), e0 ∈ C.R → w e0 = 1 →
      (w (laurentMonomial C.x a') < 1 → a' ∈ S) → C'.IsAdaptedMonomial (e0 * laurentMonomial C.x a') := by
    intro e0 a' he0 he01 hS
    have hw' : w (e0 * laurentMonomial C.x a') = w (laurentMonomial C.x a') := by rw [map_mul, he01, one_mul]
    have hm : C'.IsMonomial (e0 * laurentMonomial C.x a') := (C'.isMonomial_of_valuation_eq_one (hCRC' he0) he01).mul (hmonC' a')
    refine ⟨hm, fun h1 => ?_, fun h1 => ?_⟩
    · rcases h1.lt_or_eq with h | h
      · rw [hw'] at h
        exact mul_mem (hCRC' he0) (by rw [hdec a']; exact laurentMonomial_mem hx'R (fun j => (hpos a' (hS h) j).le))
      · exact hm.mem_localRing_of_valuation_eq_one h
    · rw [hw'] at h1
      rw [hC'xy.isMultipleOfFullMonomial_iff, mul_div_assoc]
      exact mul_mem (hCRC' he0) (by rw [hdec a']; exact ToricMonomials.laurentMonomial_div_prod_mem hx'0 hx'R (hpos a' (hS h1)))
  obtain ⟨hr', hc', hxe, hye⟩ := hC'xy
  refine ⟨C', ⟨?_, fun i => ?_⟩, fun ψ hψ => ?_, fun ψ hψ φ hφ => ?_, fun i => ⟨b (.inl (Fin.cast hr' i)), hxe i⟩,
    ⟨rfl, hc', fun i => rfl, hye⟩, hC'W, ?_⟩
  · obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_hasMonomialDenominator_iff C.R
    refine C'.hasMonomialDenominatorsOver_of_localRing_eq hC'R hCRC' (fun g hg => (hD g).1 ?_)
    refine (sup_le hAD ?_ : C.R ⊔ Algebra.adjoin k (s : Set Ω) ≤ D) hg
    rw [Algebra.adjoin_le_iff, hs_coe]
    rintro _ ⟨j, rfl⟩
    refine (hD _).2 ⟨laurentMonomial C.x (fun i => max (-(b (.inl j) i)) 0), laurentMonomial_mem (fun i => (C.x_mem i).1)
      (fun i => le_max_right _ _), hmonC' _, ?_⟩
    rw [hx'def]; dsimp only; rw [← laurentMonomial_add C.monomialCoordinates_ne_zero]
    exact laurentMonomial_mem (fun i => (C.x_mem i).1) (fun i => by simp only [Pi.add_apply]; omega)
  · rw [← laurentMonomial_single (u := C.x) i]; exact hmonC' _
  · have := hsees (e ⟨ψ, hψ⟩) (a ⟨ψ, hψ⟩) (he _) (he1 _) (fun h => hmemS _
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨ψ, hψ⟩, Finset.mem_univ _, rfl⟩))) h)
    rwa [← ha ⟨ψ, hψ⟩] at this
  · have he0 : e ⟨ψ, hψ⟩ * (e ⟨φ, hφ⟩)⁻¹ ∈ C.R := mul_mem (he _) (C.inv_mem (he _) (he1 _))
    have he01 : w (e ⟨ψ, hψ⟩ * (e ⟨φ, hφ⟩)⁻¹) = 1 := by rw [map_mul, map_inv₀, he1, he1, inv_one, mul_one]
    have := hsees _ (a ⟨ψ, hψ⟩ - a ⟨φ, hφ⟩) he0 he01 (fun h => hmemS _
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(⟨ψ, hψ⟩, ⟨φ, hφ⟩), Finset.mem_univ _, rfl⟩))) h)
    have hq : ψ / φ = e ⟨ψ, hψ⟩ * (e ⟨φ, hφ⟩)⁻¹ * laurentMonomial C.x (a ⟨ψ, hψ⟩ - a ⟨φ, hφ⟩) := by
      rw [sub_eq_add_neg, laurentMonomial_add C.monomialCoordinates_ne_zero, laurentMonomial_neg]
      conv_lhs => rw [show ψ = ((⟨ψ, hψ⟩ : Ψ) : Ω) from rfl, ha, show φ = ((⟨φ, hφ⟩ : Ψ) : Ω) from rfl, ha]
      rw [div_eq_mul_inv, mul_inv]; ring
    rw [hq]; exact this
  · rw [hC'R, hR'def, hs_coe]
    congr 3
    ext z; constructor
    · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hr'.symm j, by rw [hxe]; simp⟩
    · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hr' i, (hxe i).symm⟩

end Desingularization.SemistableReduction.Charts
