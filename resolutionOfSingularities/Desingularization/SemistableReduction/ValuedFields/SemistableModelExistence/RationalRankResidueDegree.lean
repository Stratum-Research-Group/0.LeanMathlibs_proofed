import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RefinedStandardForm
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.MinpolyDegree
open IntermediateField Polynomial
open scoped NNReal Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.AbhyankarInequality
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

theorem trdeg_le_of_adjoin_eq_top {F K : Type*} [Field F] [Field K] [Algebra F K] (s : Set K)
    (h : IntermediateField.adjoin F s = ⊤) : Algebra.trdeg F K ≤ Cardinal.mk s := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F s) K := by
    constructor
    intro x
    have hx : x ∈ IntermediateField.adjoin F s := by rw [h]; trivial
    exact isAlgebraic_algebraMap (R := IntermediateField.adjoin F s) (A := K) ⟨x, hx⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin F s) K :=
    (IntermediateField.isAlgebraic_adjoin_iff_top (F := F) (E := K) (S := K)).1 this
  exact Algebra.IsAlgebraic.trdeg_le_cardinalMk F s

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem trdeg_sup_transcendental {l : IntermediateField k Ω} {T : Ω} (hT : Transcendental l T) :
    Algebra.trdeg k (l ⊔ k⟮T⟯ : IntermediateField k Ω) = Algebra.trdeg k l + 1 := by
  set E : IntermediateField k Ω := l ⊔ k⟮T⟯ with hE
  have hle : l ≤ E := le_sup_left
  let : Algebra l E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k l E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower l E Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hTE : T ∈ E := (le_sup_right : k⟮T⟯ ≤ E) (mem_adjoin_simple_self k T)
  set T' : E := ⟨T, hTE⟩ with hT'
  have h1 : Algebra.trdeg l E = 1 := by
    apply le_antisymm
    · have htop : IntermediateField.adjoin l ({T'} : Set E) = ⊤ := by
        rw [eq_top_iff]; intro y _
        have hy : (y : Ω) ∈ (l⟮T⟯).restrictScalars k := by
          rw [restrictScalars_adjoin_eq_sup]; exact y.2
        rw [mem_restrictScalars] at hy
        have hmap := IntermediateField.adjoin_map l ({T'} : Set E) (IsScalarTower.toAlgHom l E Ω)
        rw [Set.image_singleton] at hmap
        have hT0 : (IsScalarTower.toAlgHom l E Ω) T' = T := rfl
        rw [hT0] at hmap
        rw [← hmap] at hy
        obtain ⟨y', hy', he⟩ := (IntermediateField.mem_map _).1 hy
        have : y' = y := Subtype.ext he
        rwa [← this]
      have := trdeg_le_of_adjoin_eq_top ({T'} : Set E) htop
      simpa using this
    · have hind : AlgebraicIndependent l (fun _ : PUnit.{u+1} => T') := by
        rw [algebraicIndependent_unique_type_iff]
        exact (transcendental_algebraMap_iff (algebraMap E Ω).injective).1 hT
      have := hind.cardinalMk_le_trdeg
      simpa using this
  have : FaithfulSMul l E := (faithfulSMul_iff_algebraMap_injective l E).2 (algebraMap l E).injective
  have : FaithfulSMul k l := (faithfulSMul_iff_algebraMap_injective k l).2 (algebraMap k l).injective
  have := trdeg_add_eq k l (A := E)
  rw [h1] at this
  exact this.symm

theorem trdeg_le_card {l' : IntermediateField k Ω} {ι : Type} [Fintype ι] (z : ι → Ω)
    (hz : ∀ i, z i ∈ l') (hint : ∀ a ∈ l', IsIntegral (adjoin k (Set.range z)) a) :
    Algebra.trdeg k l' ≤ Fintype.card ι := by
  classical
  set F : IntermediateField k Ω := adjoin k (Set.range z) with hF
  have hFl : F ≤ l' := adjoin_le_iff.2 (Set.range_subset_iff.2 hz)
  rw [PotentialDecrease.trdeg_eq hFl hint]
  set s : Set F := Subtype.val ⁻¹' Set.range z with hs
  have htop : IntermediateField.adjoin k s = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hmap := IntermediateField.adjoin_map k s F.val
    have himg : (F.val : F → Ω) '' s = Set.range z := by
      apply Set.image_preimage_eq_of_subset
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨z i, subset_adjoin k _ ⟨i, rfl⟩⟩, rfl⟩
    have hy : (y : Ω) ∈ IntermediateField.map F.val (IntermediateField.adjoin k s) := by
      rw [hmap]
      have : (⇑F.val '' s) = Set.range z := himg
      rw [this]; exact y.2
    obtain ⟨y', hy', he⟩ := (IntermediateField.mem_map _).1 hy
    have : y' = y := Subtype.ext he
    rwa [← this]
  refine (trdeg_le_of_adjoin_eq_top s htop).trans ?_
  refine (Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective).trans ?_
  have : Set.range z = ((Finset.univ.image z : Finset Ω) : Set Ω) := by simp
  rw [this, Cardinal.mk_fintype]
  norm_cast
  simp only [Fintype.card_coe]
  exact Finset.card_image_le.trans (by simp)

variable {w : Valuation Ω ℝ≥0}

theorem restrict_apply (K : IntermediateField k Ω) (a : K) : restrict w K a = w (a : Ω) := rfl

theorem aeval_coe {K : IntermediateField k Ω} {m : ℕ} (W : Fin m → K) (P : MvPolynomial (Fin m) k) :
    MvPolynomial.aeval (fun i => (W i : Ω)) P = ((MvPolynomial.aeval W P : K) : Ω) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq, AddMemClass.coe_add]
  | mul_X p n hp => simp only [map_mul, MvPolynomial.aeval_X, hp, MulMemClass.coe_mul]

theorem valuationIndependent_restrict_iff {K : IntermediateField k Ω} {m : ℕ} (x : Fin m → K) :
    IsValueIndependent k (restrict w K) x ↔ IsValueIndependent k w (fun i => (x i : Ω)) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun i h => h1 i (Subtype.ext h), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun i h => h1 i (congrArg Subtype.val h), h2⟩

theorem residuallyIndependent_restrict_iff {K : IntermediateField k Ω} {m : ℕ} (W : Fin m → K) :
    IsResidueAlgIndependent k (restrict w K) W ↔ IsResidueAlgIndependent k w (fun i => (W i : Ω)) := by
  constructor
  · intro h P h1 h2; rw [aeval_coe]; exact h P h1 h2
  · intro h P h1 h2; have := h P h1 h2; rw [aeval_coe] at this; exact this

theorem le_rationalRank (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hA : LocalUniformization.IsAbhyankar k Ω w) {K : IntermediateField k Ω}
    (hK : Algebra.EssFiniteType k K) {m : ℕ} {x : Fin m → Ω} (hx : ∀ i, x i ∈ K) (h : IsValueIndependent k w x) :
    m ≤ rationalRank k (restrict w K) :=
  le_csSup (hA K hK hw).1 ⟨fun i => ⟨x i, hx i⟩, (valuationIndependent_restrict_iff _).2 h⟩

theorem le_residueTrdeg (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hA : LocalUniformization.IsAbhyankar k Ω w) {K : IntermediateField k Ω}
    (hK : Algebra.EssFiniteType k K) {m : ℕ} {W : Fin m → Ω} (hW : ∀ i, W i ∈ K) (h : IsResidueAlgIndependent k w W) :
    m ≤ residueTranscendenceDegree k (restrict w K) :=
  le_csSup (hA K hK hw).2.1 ⟨fun i => ⟨W i, hW i⟩, (residuallyIndependent_restrict_iff _).2 h⟩

theorem eq_of_isIntegral (hRS : ValuedFieldExtensions.RationalRankResidueTranscendenceDegreeBounds k Ω w) {l L : IntermediateField k Ω} (hle : l ≤ L)
    (h : ∀ a ∈ L, IsIntegral l a) : HasSameRationalRankAndResidueTranscendenceDegree w l L :=
  (hRS l L hle).1 fun a ha ha0 => ⟨a, h a ha, by
    rw [sub_self, map_zero]; exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha0)⟩

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.AbhyankarInequality

namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion.AbhyankarInequality

theorem rationalRank_add_trdeg_le {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hRS : ValuedFieldExtensions.RationalRankResidueTranscendenceDegreeBounds k Ω w) (hA : LocalUniformization.IsAbhyankar k Ω w) : RefinedStandardForm k Ω w := by
  intro l l' L U U' S z x W hl hU hSU hl' hz hint hlL hl'L hL hx hxi hW hWi
  have hdim := S.dim_eq
  have hcard : Fintype.card S.Index = S.r + S.c + S.s := by simp [MonomialChart.Index, add_assoc]
  have h1 : Algebra.trdeg k l' ≤ ((S.r + S.c + S.s : ℕ) : Cardinal) := hcard ▸ trdeg_le_card z hz hint
  have h2 : Algebra.trdeg k L = ((S.r + S.c + S.s : ℕ) : Cardinal) + 1 := by
    rw [PotentialDecrease.trdeg_eq hlL (fun a ha => (hL a ha).1), trdeg_sup_transcendental hU, hdim]
  have h3 : Algebra.trdeg k L = Algebra.trdeg k (l' ⊔ k⟮U'⟯ : IntermediateField k Ω) :=
    PotentialDecrease.trdeg_eq hl'L (fun a ha => (hL a ha).2)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Algebra.trdeg k l' = m :=
    Cardinal.lt_aleph0.1 (h1.trans_lt (Cardinal.natCast_lt_aleph0))
  rw [hm] at h1
  have hmn : m ≤ S.r + S.c + S.s := by exact_mod_cast h1
  have hT : Transcendental l' U' := by
    intro halg
    have hi : IsIntegral l' U' := halg.isIntegral
    have e0 := PotentialDecrease.trdeg_eq (le_sup_left : l' ≤ l' ⊔ k⟮U'⟯) (PotentialDecrease.isIntegral_sup hi)
    have e : ((S.r + S.c + S.s : ℕ) : Cardinal) + 1 = (m : Cardinal) := by rw [← h2, h3, e0, hm]
    have : S.r + S.c + S.s + 1 = m := by exact_mod_cast e
    omega
  have htr : m = S.r + S.c + S.s := by
    have e : ((S.r + S.c + S.s : ℕ) : Cardinal) + 1 = (m : Cardinal) + 1 := by
      rw [← h2, h3, trdeg_sup_transcendental hT, hm]
    have : S.r + S.c + S.s + 1 = m + 1 := by exact_mod_cast e
    omega
  have hEFT' : Algebra.EssFiniteType k (l' ⊔ k⟮U'⟯ : IntermediateField k Ω) := PotentialDecrease.essFiniteType_sup hl' U'
  have s1 := eq_of_isIntegral hRS hlL (fun a ha => (hL a ha).1)
  have s2 := eq_of_isIntegral hRS hl'L (fun a ha => (hL a ha).2)
  have hmono := (hRS l' _ le_sup_left).2.1 hEFT'
  have hr1 : S.r ≤ rationalRank k (restrict w l') := le_rationalRank hw hA hl' hx hxi
  have hs1 : S.s ≤ residueTranscendenceDegree k (restrict w l') := le_residueTrdeg hw hA hl' hW hWi
  obtain ⟨t, ht0, ht1⟩ := hl.2.1.2.1
  refine ⟨?_, ⟨hl', hl.2.1, ⟨algebraMap k l' t, ht0, ht1⟩⟩, hT, ?_, ?_⟩
  · rw [hm, htr, hdim]
  · refine le_antisymm hmono.1 ?_
    rw [s2.1, ← s1.1, ← hSU.1, ← S.r_eq]; exact hr1
  · refine le_antisymm hmono.2 ?_
    rw [s2.2, ← s1.2, ← hSU.2, ← S.s_eq]; exact hs1

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
