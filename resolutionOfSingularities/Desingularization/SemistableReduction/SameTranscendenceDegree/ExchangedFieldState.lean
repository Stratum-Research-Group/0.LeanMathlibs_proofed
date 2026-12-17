import Desingularization.SemistableReduction.SameTranscendenceDegree.RootCountAndDescentPrinciples
import Desingularization.SemistableReduction.SameTranscendenceDegree.MinpolyDegreeAdjoin
open IntermediateField Polynomial
open scoped NNReal Cardinal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.RationalRankAndResidueDegree
open Desingularization.SemistableReduction.LocalMonomialization

theorem trdeg_le_cardinalMk_of_adjoin_eq_top {F K : Type*} [Field F] [Field K] [Algebra F K] (s : Set K)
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

theorem trdeg_sup_adjoin_of_transcendental {l : IntermediateField k Ω} {T : Ω} (hT : Transcendental l T) :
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
      have := trdeg_le_cardinalMk_of_adjoin_eq_top ({T'} : Set E) htop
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

theorem trdeg_le_card_of_isIntegral_adjoin {l' : IntermediateField k Ω} {ι : Type} [Fintype ι] (z : ι → Ω)
    (hz : ∀ i, z i ∈ l') (hint : ∀ a ∈ l', IsIntegral (adjoin k (Set.range z)) a) :
    Algebra.trdeg k l' ≤ Fintype.card ι := by
  classical
  set F : IntermediateField k Ω := adjoin k (Set.range z) with hF
  have hFl : F ≤ l' := adjoin_le_iff.2 (Set.range_subset_iff.2 hz)
  rw [PotentialDecrease.trdeg_eq_of_forall_isIntegral hFl hint]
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
  refine (trdeg_le_cardinalMk_of_adjoin_eq_top s htop).trans ?_
  refine (Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective).trans ?_
  have : Set.range z = ((Finset.univ.image z : Finset Ω) : Set Ω) := by simp
  rw [this, Cardinal.mk_fintype]
  norm_cast
  simp only [Fintype.card_coe]
  exact Finset.card_image_le.trans (by simp)

variable {w : Valuation Ω ℝ≥0}

theorem restrict_apply (K : IntermediateField k Ω) (a : K) : Desingularization.restrict w K a = w (a : Ω) := rfl

theorem aeval_coe {K : IntermediateField k Ω} {m : ℕ} (W : Fin m → K) (P : MvPolynomial (Fin m) k) :
    MvPolynomial.aeval (fun i => (W i : Ω)) P = ((MvPolynomial.aeval W P : K) : Ω) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq, AddMemClass.coe_add]
  | mul_X p n hp => simp only [map_mul, MvPolynomial.aeval_X, hp, MulMemClass.coe_mul]

theorem multiplicativelyIndependentValues_restrict_iff {K : IntermediateField k Ω} {m : ℕ} (x : Fin m → K) :
    Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x ↔ Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω)) := by
  simp only [Desingularization.MultiplicativelyIndependentValues, restrict_apply, ne_eq, ZeroMemClass.coe_eq_zero]

theorem algebraicIndependentResidues_restrict_iff {K : IntermediateField k Ω} {m : ℕ} (W : Fin m → K) :
    Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w K) W ↔ Desingularization.AlgebraicIndependentResidues k w (fun i => (W i : Ω)) := by
  simp only [Desingularization.AlgebraicIndependentResidues, restrict_apply, aeval_coe]

theorem le_rationalRank_of_multiplicativelyIndependentValues (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hA : LocalMonomialization.AbhyankarInequality k Ω w) {K : IntermediateField k Ω}
    (hK : Algebra.EssFiniteType k K) {m : ℕ} {x : Fin m → Ω} (hx : ∀ i, x i ∈ K) (h : Desingularization.MultiplicativelyIndependentValues w x) :
    m ≤ Desingularization.rationalRank (Desingularization.restrict w K) :=
  le_csSup (hA K hK hw).1 ⟨fun i => ⟨x i, hx i⟩, (multiplicativelyIndependentValues_restrict_iff _).2 h⟩

theorem le_residueTrdeg_of_algebraicIndependentResidues (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hA : LocalMonomialization.AbhyankarInequality k Ω w) {K : IntermediateField k Ω}
    (hK : Algebra.EssFiniteType k K) {m : ℕ} {W : Fin m → Ω} (hW : ∀ i, W i ∈ K) (h : Desingularization.AlgebraicIndependentResidues k w W) :
    m ≤ Desingularization.residueTrdeg k (Desingularization.restrict w K) :=
  le_csSup (hA K hK hw).2.1 ⟨fun i => ⟨W i, hW i⟩, (algebraicIndependentResidues_restrict_iff _).2 h⟩

theorem one_le_rationalRank (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hA : LocalMonomialization.AbhyankarInequality k Ω w) {l : IntermediateField k Ω}
    (hl : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w l)) : 1 ≤ Desingularization.rationalRank (Desingularization.restrict w l) := by
  obtain ⟨hK, -, a, ha0, ha1⟩ := hl
  have hv : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w l) (fun _ : Fin 1 => a) := by
    refine ⟨fun _ h => ha0 (by simp only at h; rw [h, map_zero]), fun b hb => ?_⟩
    rw [Fin.prod_univ_one, zpow_eq_one_iff_right₀ zero_le ha1] at hb
    funext i
    rw [Subsingleton.elim i 0]
    exact hb
  exact le_csSup (hA l hK hw).1 ⟨_, hv⟩

theorem sameRatRankResTrdeg_of_isIntegral (hRS : ImmediateExtensions.RatRankResTrdegImmediateAndMonotone k Ω w) {l L : IntermediateField k Ω} (hle : l ≤ L)
    (h : ∀ a ∈ L, IsIntegral l a) : SameRatRankResTrdeg w l L :=
  (hRS l L hle).1 fun a ha ha0 => ⟨a, h a ha, by
    rw [sub_self, map_zero]; exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha0)⟩

end Desingularization.SemistableReduction.GoodCharts.RationalRankAndResidueDegree

namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.RationalRankAndResidueDegree

theorem exchangedFieldIsState_of_abhyankarInequality {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hRS : ImmediateExtensions.RatRankResTrdegImmediateAndMonotone k Ω w) (hA : LocalMonomialization.AbhyankarInequality k Ω w) : ExchangedFieldIsState k Ω w := by
  intro l l' L U U' S z x W hl hU hSU hl' hz hint hlL hl'L hL hx hxi hW hWi
  have hdim := S.dim_eq
  have hcard : Fintype.card S.CoordinateIndex = S.r + S.c + S.s := by simp [MonomialChart.CoordinateIndex, add_assoc]
  have h1 : Algebra.trdeg k l' ≤ ((S.r + S.c + S.s : ℕ) : Cardinal) := hcard ▸ trdeg_le_card_of_isIntegral_adjoin z hz hint
  have h2 : Algebra.trdeg k L = ((S.r + S.c + S.s : ℕ) : Cardinal) + 1 := by
    rw [PotentialDecrease.trdeg_eq_of_forall_isIntegral hlL (fun a ha => (hL a ha).1), trdeg_sup_adjoin_of_transcendental hU, hdim]
  have h3 : Algebra.trdeg k L = Algebra.trdeg k (l' ⊔ k⟮U'⟯ : IntermediateField k Ω) :=
    PotentialDecrease.trdeg_eq_of_forall_isIntegral hl'L (fun a ha => (hL a ha).2)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Algebra.trdeg k l' = m :=
    Cardinal.lt_aleph0.1 (h1.trans_lt (Cardinal.natCast_lt_aleph0))
  rw [hm] at h1
  have hmn : m ≤ S.r + S.c + S.s := by exact_mod_cast h1
  have hT : Transcendental l' U' := by
    intro halg
    have hi : IsIntegral l' U' := halg.isIntegral
    have e0 := PotentialDecrease.trdeg_eq_of_forall_isIntegral (le_sup_left : l' ≤ l' ⊔ k⟮U'⟯) (PotentialDecrease.isIntegral_of_mem_sup_adjoin hi)
    have e : ((S.r + S.c + S.s : ℕ) : Cardinal) + 1 = (m : Cardinal) := by rw [← h2, h3, e0, hm]
    have : S.r + S.c + S.s + 1 = m := by exact_mod_cast e
    omega
  have htr : m = S.r + S.c + S.s := by
    have e : ((S.r + S.c + S.s : ℕ) : Cardinal) + 1 = (m : Cardinal) + 1 := by
      rw [← h2, h3, trdeg_sup_adjoin_of_transcendental hT, hm]
    have : S.r + S.c + S.s + 1 = m + 1 := by exact_mod_cast e
    omega
  have hEFT' : Algebra.EssFiniteType k (l' ⊔ k⟮U'⟯ : IntermediateField k Ω) := PotentialDecrease.essFiniteType_sup_adjoin hl' U'
  have s1 := sameRatRankResTrdeg_of_isIntegral hRS hlL (fun a ha => (hL a ha).1)
  have s2 := sameRatRankResTrdeg_of_isIntegral hRS hl'L (fun a ha => (hL a ha).2)
  have hmono := (hRS l' _ le_sup_left).2.1 hEFT'
  have hr1 : S.r ≤ Desingularization.rationalRank (Desingularization.restrict w l') := le_rationalRank_of_multiplicativelyIndependentValues hw hA hl' hx hxi
  have hs1 : S.s ≤ Desingularization.residueTrdeg k (Desingularization.restrict w l') := le_residueTrdeg_of_algebraicIndependentResidues hw hA hl' hW hWi
  have hr0 : 0 < S.r := S.r_eq ▸ one_le_rationalRank hw hA hl
  refine ⟨?_, ⟨hl', ?_, ⟨⟨x ⟨0, hr0⟩, hx _⟩, ?_, ?_⟩⟩, hT, ?_, ?_⟩
  · rw [hm, htr, hdim]
  · intro c hc
    show w (algebraMap l' Ω (algebraMap k l' c)) = 1
    rw [← IsScalarTower.algebraMap_apply k l' Ω]; exact hw c hc
  · show w (x _) ≠ 0
    exact (Valuation.ne_zero_iff w).2 (hxi.1 _)
  · show w (x _) ≠ 1
    intro h1'
    have := hxi.2 (Pi.single ⟨0, hr0⟩ 1) (by
      rw [Fintype.prod_eq_single ⟨0, hr0⟩ (fun i hi => by simp [Pi.single_eq_of_ne hi])]
      simp [h1'])
    simpa using congrFun this ⟨0, hr0⟩
  · refine le_antisymm hmono.1 ?_
    rw [s2.1, ← s1.1, ← hSU.1, ← S.r_eq]; exact hr1
  · refine le_antisymm hmono.2 ?_
    rw [s2.2, ← s1.2, ← hSU.2, ← S.s_eq]; exact hs1

end Desingularization.SemistableReduction.GoodCharts
