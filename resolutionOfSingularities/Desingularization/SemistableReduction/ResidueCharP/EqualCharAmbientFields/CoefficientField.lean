import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.HahnEmbeddingExistence
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MixedCharHahnEmbedding
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace CoefficientField

variable {kk : Type u} [Field kk] (g : RankOneBase kk)

def IsInValuationRing (K : Subfield g.Eb) : Prop := ∀ x ∈ K, g.vE x ≤ 1

theorem isInValuationRing_sSup_of_isChain (c : Set (Subfield g.Eb)) (hc : c ⊆ {K | IsInValuationRing g K}) (hch : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    IsInValuationRing g (sSup c) := by
  intro x hx
  obtain ⟨K, hK, hxK⟩ := (Subfield.mem_sSup_of_directedOn hne hch.directedOn).1 hx
  exact hc hK x hxK

noncomputable def subfieldToInteger (M : Subfield g.Eb) (hM : IsInValuationRing g M) : M →+* g.vE.integer :=
  (M.subtype).codRestrict g.vE.integer (fun m => hM m m.2)

theorem valuation_le_one_of_isIntegral (M : Subfield g.Eb) (hM : IsInValuationRing g M) (a : g.Eb) (ha : IsIntegral M a) : g.vE a ≤ 1 := by
  obtain ⟨f, hm, hf⟩ := ha
  have e : (algebraMap g.vE.integer g.Eb).comp (subfieldToInteger g M hM) = algebraMap M g.Eb := by ext; rfl
  have hint : IsIntegral g.vE.integer a := ⟨f.map (subfieldToInteger g M hM), hm.map _, by rw [eval₂_map, e]; exact hf⟩
  have := Valuation.Integers.mem_of_integral (Valuation.integer.integers g.vE) hint
  exact_mod_cast this

section
variable (M : Subfield g.Eb) (hM : IsInValuationRing g M) (hmax : ∀ ⦃K : Subfield g.Eb⦄, IsInValuationRing g K → M ≤ K → K ≤ M)
include hM hmax

theorem mem_of_isIntegral (a : g.Eb) (ha : IsIntegral M a) : a ∈ M := by
  have haO := valuation_le_one_of_isIntegral g M hM a ha
  have hT : (IntermediateField.adjoin M ({a} : Set g.Eb)).toSubalgebra = Algebra.adjoin M {a} :=
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha.isAlgebraic
  have hTO : IsInValuationRing g (IntermediateField.adjoin M ({a} : Set g.Eb)).toSubfield := by
    intro x hx
    have hx' : x ∈ Algebra.adjoin M ({a} : Set g.Eb) := by rw [← hT]; exact hx
    clear hx
    induction hx' using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact haO
    | algebraMap r => exact hM _ r.2
    | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy
  have hle : M ≤ (IntermediateField.adjoin M ({a} : Set g.Eb)).toSubfield := fun m hm =>
    (IntermediateField.adjoin M ({a} : Set g.Eb)).algebraMap_mem ⟨m, hm⟩
  exact hmax hTO hle (IntermediateField.mem_adjoin_simple_self M a)

theorem isAlgClosed_of_maximal : IsAlgClosed M := by
  have hac : IsAlgClosed g.Eb := g.ground.1
  refine IsAlgClosed.of_exists_root M fun f hm hirr => ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (f.map (algebraMap M g.Eb))
    (by rw [degree_map]; exact (degree_pos_of_irreducible hirr).ne')
  have hint : IsIntegral M x := ⟨f, hm, by rw [← eval_map]; exact hx⟩
  have hxM := mem_of_isIntegral g M hM hmax x hint
  have h2 : algebraMap M g.Eb (f.eval ⟨x, hxM⟩) = 0 := by
    rw [← eval₂_at_apply, ← eval_map]; exact hx
  exact ⟨⟨x, hxM⟩, (algebraMap M g.Eb).injective (by rw [h2, map_zero])⟩

noncomputable def subfieldResidueMap : M →+* kk := g.ρ.comp (subfieldToInteger g M hM)

theorem subfieldResidueMap_surjective : Function.Surjective (subfieldResidueMap g M hM) := by
  set φ := subfieldResidueMap g M hM with hφ
  have hMac : IsAlgClosed M := isAlgClosed_of_maximal g M hM hmax
  have hK : IsAlgClosed φ.fieldRange := MixedCharHahnEmbedding.isAlgClosed_fieldRange φ
  intro c
  by_cases halg : IsAlgebraic φ.fieldRange c
  · have hdeg := IsAlgClosed.degree_eq_one_of_irreducible φ.fieldRange (minpoly.irreducible halg.isIntegral)
    obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one φ.fieldRange c hdeg
    obtain ⟨m, hm⟩ := RingHom.mem_fieldRange.1 r.2
    exact ⟨m, hm.trans hr⟩
  · exfalso
    obtain ⟨u, hu⟩ := g.ρ_surj c
    have hpoly : ∀ y ∈ Subring.closure (insert (u : g.Eb) (M : Set g.Eb)),
        ∃ P : M[X], y = ((P.eval₂ (subfieldToInteger g M hM) u : g.vE.integer) : g.Eb) := by
      intro y hy
      induction hy using Subring.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨X, by rw [eval₂_X]⟩
        · exact ⟨C ⟨x, hx⟩, by rw [eval₂_C]; rfl⟩
      | zero => exact ⟨0, by rw [eval₂_zero]; rfl⟩
      | one => exact ⟨1, by rw [eval₂_one]; rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨P, rfl⟩ := hx
        obtain ⟨Q, rfl⟩ := hy
        exact ⟨P + Q, by rw [eval₂_add]; rfl⟩
      | neg x _ hx =>
        obtain ⟨P, rfl⟩ := hx
        exact ⟨-P, by rw [eval₂_neg]; rfl⟩
      | mul x y _ _ hx hy =>
        obtain ⟨P, rfl⟩ := hx
        obtain ⟨Q, rfl⟩ := hy
        exact ⟨P * Q, by rw [eval₂_mul]; rfl⟩
    have hunit : ∀ y ∈ Subring.closure (insert (u : g.Eb) (M : Set g.Eb)), g.vE y ≤ 1 ∧ (y ≠ 0 → g.vE y = 1) := by
      intro y hy
      obtain ⟨P, rfl⟩ := hpoly y hy
      refine ⟨(P.eval₂ (subfieldToInteger g M hM) u).2, fun hne => ?_⟩
      have hP : P ≠ 0 := by rintro rfl; apply hne; rw [eval₂_zero]; rfl
      have hres : g.ρ (P.eval₂ (subfieldToInteger g M hM) u) ≠ 0 := by
        rw [hom_eval₂, hu]
        intro h0
        apply halg
        refine ⟨P.map φ.rangeRestrictField, (Polynomial.map_ne_zero_iff φ.rangeRestrictField.injective).2 hP, ?_⟩
        rw [aeval_def, eval₂_map]
        exact h0
      have hlt : ¬ g.vE ((P.eval₂ (subfieldToInteger g M hM) u : g.vE.integer) : g.Eb) < 1 := fun h => hres ((g.ρ_ker _).2 h)
      exact le_antisymm (P.eval₂ (subfieldToInteger g M hM) u).2 (not_lt.1 hlt)
    have hS : IsInValuationRing g (Subfield.closure (insert (u : g.Eb) (M : Set g.Eb))) := by
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
      by_cases hz0 : z = 0
      · rw [hz0, div_zero, map_zero]; exact zero_le_one
      · rw [map_div₀, (hunit z hz).2 hz0, div_one]; exact (hunit y hy).1
    have hle : M ≤ Subfield.closure (insert (u : g.Eb) (M : Set g.Eb)) := fun m hm =>
      Subfield.subset_closure (Set.mem_insert_of_mem _ hm)
    have huM : (u : g.Eb) ∈ M := hmax hS hle (Subfield.subset_closure (Set.mem_insert _ _))
    apply halg
    have hc : c ∈ φ.fieldRange := ⟨⟨u, huM⟩, by rw [← hu]; rfl⟩
    exact isAlgebraic_algebraMap (⟨c, hc⟩ : φ.fieldRange)

end

theorem isInValuationRing_primeField (p : ℕ) [Fact p.Prime] [CharP g.Eb p] : IsInValuationRing g (ZMod.castHom (dvd_refl p) g.Eb).fieldRange := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro x hx
  obtain ⟨z, rfl⟩ := RingHom.mem_fieldRange.1 hx
  have hz : ZMod.castHom (dvd_refl p) g.Eb z = ((z.val : ℕ) : g.Eb) := by rw [ZMod.castHom_apply, ZMod.natCast_val]
  rw [hz]
  have h : ((z.val : g.vE.integer) : g.Eb) ∈ g.vE.integer := (z.val : g.vE.integer).2
  rw [Valuation.mem_integer_iff] at h
  exact_mod_cast h

theorem coefficientFieldExists : CoefficientFieldExists.{u} := by
  intro kk _ _ g p _ _ _
  obtain ⟨M, -, hMm⟩ := zorn_le_nonempty₀ {K : Subfield g.Eb | IsInValuationRing g K}
    (fun c hc hch y hy => ⟨sSup c, isInValuationRing_sSup_of_isChain g c hc hch ⟨y, hy⟩, fun z hz => le_sSup hz⟩)
    (ZMod.castHom (dvd_refl p) g.Eb).fieldRange (isInValuationRing_primeField g p)
  have hM : IsInValuationRing g M := hMm.1
  have hmax : ∀ ⦃K : Subfield g.Eb⦄, IsInValuationRing g K → M ≤ K → K ≤ M := fun K hK hle => hMm.2 hK hle
  let e : M ≃+* kk := RingEquiv.ofBijective (subfieldResidueMap g M hM) ⟨(subfieldResidueMap g M hM).injective, subfieldResidueMap_surjective g M hM hmax⟩
  refine ⟨⟨M.subtype.comp (e.symm : kk →+* M), fun c => hM _ (e.symm c).2, fun c => ?_⟩⟩
  exact e.apply_symm_apply c

end CoefficientField
end Desingularization.SemistableReduction.LevelIdeals
