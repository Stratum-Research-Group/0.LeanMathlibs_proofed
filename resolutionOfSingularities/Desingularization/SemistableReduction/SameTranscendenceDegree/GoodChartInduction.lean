import Desingularization.SemistableReduction.SameTranscendenceDegree.GoodCharts
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.InductionOnRank
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem coeffsMem_mono {l l' : IntermediateField k Ω} (h : l ≤ l') {ψ : Polynomial Ω} (hψ : CoeffsMem l ψ) :
    CoeffsMem l' ψ := fun i => h (hψ i)

theorem isIntegral_of_eval_eq_zero {l : IntermediateField k Ω} {f : Polynomial Ω} {x : Ω} (hf : CoeffsMem l f)
    (h0 : f ≠ 0) (hx : f.eval x = 0) : IsIntegral l x := by
  have hl : f ∈ Polynomial.lifts (algebraMap l Ω) :=
    (lifts_iff_coeff_lifts f).2 fun n => ⟨⟨f.coeff n, hf n⟩, rfl⟩
  obtain ⟨g, hg⟩ := (mem_lifts f).1 hl
  refine IsAlgebraic.isIntegral ⟨g, ?_, ?_⟩
  · rintro rfl; exact h0 (by simp [← hg])
  · rw [aeval_def, eval₂_eq_eval_map, hg, hx]

theorem coeffsMem_taylor {l : IntermediateField k Ω} {ψ : Polynomial Ω} {a : Ω} (hψ : CoeffsMem l ψ) (ha : a ∈ l) :
    CoeffsMem l (taylor a ψ) := by
  intro n
  rw [taylor_coeff, eval_eq_sum_range]
  refine sum_mem fun i _ => mul_mem ?_ (pow_mem ha _)
  rw [hasseDeriv_coeff]
  exact mul_mem (_root_.natCast_mem _ _) (hψ _)

theorem infDist_le (U : Ω) {E : IntermediateField k Ω} {c : Ω} (hc : c ∈ E) : infDist w U E ≤ w (U - c) :=
  ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : E)

theorem le_infDist (U : Ω) {E : IntermediateField k Ω} {r : ℝ≥0} (h : ∀ c ∈ E, r ≤ w (U - c)) :
    r ≤ infDist w U E :=
  le_ciInf fun c => h c c.2

theorem localMonomializationSameTrdeg_of_trdeg_eq {l l' : IntermediateField k Ω} (h : LocalMonomializationSameTrdeg k Ω w l)
    (ht : Algebra.trdeg k l' = Algebra.trdeg k l) : LocalMonomializationSameTrdeg k Ω w l' :=
  fun l'' hv ht' => h l'' hv (ht'.trans ht)

noncomputable def inductionRank (w : Valuation Ω ℝ≥0) (l : IntermediateField k Ω) (U : Ω) (ψ : Polynomial Ω) : ℕ :=
  2 * potential w l U ψ + if w U = 1 then 1 else 0

variable {p : ℕ}

theorem infDist_le_valuation_of_isAdmissibleState {l : IntermediateField k Ω} {U : Ω} (hst : IsAdmissibleState w l U) :
    w U ≤ 1 ∧ infDist w U l ≤ w U ∧ (w U = 1 → infDist w U l = 1) := by
  have hU1 : w U ≤ 1 := by rcases hst.2.2.2 with h | ⟨h, _⟩ <;> [exact h.le; exact h.le]
  have hρU : infDist w U l ≤ w U := by simpa using infDist_le (w := w) U (zero_mem l)
  refine ⟨hU1, hρU, fun h => le_antisymm (h ▸ hρU) (le_infDist U fun c hc => ?_)⟩
  exact (hst.2.2.2.resolve_left (not_lt.2 h.ge)).2 c hc

theorem exists_valuation_eq_sub_of_valuation_eq_one {l : IntermediateField k Ω} {U : Ω} (hst : IsAdmissibleState w l U) (h : w U = 1) :
    ∀ c ∈ l, ∃ b ∈ l, w b = w (U - c) := by
  intro c hc
  rcases lt_or_ge 1 (w c) with h1 | h1
  · exact ⟨c, hc, (Valuation.map_sub_eq_of_lt_right w (h ▸ h1)).symm⟩
  · refine ⟨1, one_mem l, ?_⟩
    have h2 := (hst.2.2.2.resolve_left (not_lt.2 h.ge)).2 c hc
    rw [map_one]
    exact le_antisymm h2 (Valuation.map_sub_le w h.le h1)

theorem existsGoodChartSmall_of_lt_inductionRank [hp : Fact p.Prime] (hGoodChartOfPotentialZero : GoodChartOfPotentialZero k Ω w) (hMultChartValueOutsideGroup : MultipleChartOfValueOutsideGroup k Ω w p) (h34 : MultipleChartOfSameValueGroup k Ω w p)
    (hH : SmallFactorAndRecentring k Ω w p) (hC : ExistsFarRootApprox k Ω w p) (hD : DescentFromAdjoin k Ω w) (hP : PotentialProgress k Ω w)
    {l : IntermediateField k Ω} {U : Ω} {ψ : Polynomial Ω} (hE : LocalMonomializationSameTrdeg k Ω w l) (hst : IsAdmissibleState w l U)
    (hψ : ψ ≠ 0) (hcf : CoeffsMem l ψ)
    (ih1 : ∀ (l' : IntermediateField k Ω) (U' : Ω) (ψ' : Polynomial Ω),
      Algebra.trdeg k l' = Algebra.trdeg k l → IsAdmissibleState w l' U' → ψ' ≠ 0 → CoeffsMem l' ψ' →
      inductionRank w l' U' ψ' < inductionRank w l U ψ → ExistsGoodChartSmall w l' U' ψ')
    (ih2 : ∀ (l' : IntermediateField k Ω) (U' : Ω) (ψ' : Polynomial Ω),
      Algebra.trdeg k l' = Algebra.trdeg k l → IsAdmissibleState w l' U' → ψ' ≠ 0 → CoeffsMem l' ψ' →
      inductionRank w l' U' ψ' = inductionRank w l U ψ → rootDegreeSum w l' ψ' < rootDegreeSum w l ψ → ExistsGoodChartSmall w l' U' ψ') :
    ExistsGoodChartSmall w l U ψ := by
  classical
  have hE' : HasLocalMonomialization w l := hE l hst.1 rfl
  obtain ⟨hU1, hρU, hρeq⟩ := infDist_le_valuation_of_isAdmissibleState hst
  have hρ1 : infDist w U l ≤ 1 := hρU.trans hU1
  have h2p : 2 ≤ p := hp.out.two_le
  by_cases h0 : inductionRank w l U ψ = 0
  · have hpot : potential w l U ψ = 0 := by unfold inductionRank at h0; omega
    have hne : w U ≠ 1 := by intro h; unfold inductionRank at h0; rw [if_pos h] at h0; omega
    have hlt : w U < 1 := lt_of_le_of_ne hU1 hne
    exact (hH l U ψ).1 hlt (hGoodChartOfPotentialZero l U ψ hE' hst hψ hcf hlt hpot)
  obtain ⟨τ, hτi, hτ⟩ : ∃ τ, IsIntegral l τ ∧ w (U - τ) ≤ infDist w U l := by
    by_cases hp0 : potential w l U ψ = 0
    · have h1 : w U = 1 := by
        by_contra hne; unfold inductionRank at h0; rw [if_neg hne] at h0; omega
      exact ⟨0, isIntegral_zero, by rw [sub_zero, h1, hρeq h1]⟩
    · unfold potential at hp0
      obtain ⟨τ, hτ⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.pos_of_ne_zero hp0)
      rw [Multiset.mem_filter] at hτ
      refine ⟨τ, isIntegral_of_eval_eq_zero hcf hψ ((mem_roots hψ).1 hτ.1), le_infDist U fun c hc => (hτ.2 c hc).le⟩
  obtain ⟨τ', hτ'i, hτ'⟩ := (hP l U hst).1 τ hτi hτ
  obtain ⟨j, a, f, hfc, hfar, had, hhf⟩ := hC l U τ' hτ'i hτ'
  have hf0 : f ≠ 0 := by rintro rfl; exact hfar.2.1 (by simp)
  have hai : IsIntegral l a := isIntegral_of_eval_eq_zero hfc hf0 hfar.1
  obtain ⟨htr', hvff', hdist', hsta', hpots⟩ := (hP l U hst).2 a hai
  have hal' : a ∈ l ⊔ k⟮a⟯ := had.1
  have hE2 : LocalMonomializationSameTrdeg k Ω w (l ⊔ k⟮a⟯) := localMonomializationSameTrdeg_of_trdeg_eq hE htr'
  have hE2' : HasLocalMonomialization w (l ⊔ k⟮a⟯) := hE2 _ hvff' rfl
  have hcf' : CoeffsMem (l ⊔ k⟮a⟯) ψ := coeffsMem_mono le_sup_left hcf
  have hor : w U < 1 ∨ (w U = 1 ∧ infDist w U l = 1) := by
    rcases lt_or_eq_of_le hU1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hρeq h⟩
  obtain ⟨hpotle, hpoteq, hsd⟩ := hpots ψ hψ hcf
  have fin : ExistsGoodChartMemMultiple w (l ⊔ k⟮a⟯) U ψ (U ^ p ^ j - a) (infDist w U l ^ p ^ j) → ExistsGoodChartSmall w l U ψ := fun hA =>
    hD l U a (p ^ j) (infDist w U l ^ p ^ j) f ψ hE' hst hcf hfc (pow_le_one₀ zero_le hρ1) hfar had.2.1
      ((hH _ U ψ).2.1 a j _ hρ1 had hor hA)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hlt : w (U - a) < infDist w U l := by simpa using had.2.1
    have hUa1 : w (U - a) < 1 := hlt.trans_le hρ1
    have hst2 := hsta' hUa1
    have hcf2 : CoeffsMem (l ⊔ k⟮a⟯) (taylor a ψ) := coeffsMem_taylor hcf' hal'
    have hψ2 : taylor a ψ ≠ 0 := by rwa [Ne, taylor_eq_zero]
    have hr2 : inductionRank w (l ⊔ k⟮a⟯) (U - a) (taylor a ψ) = 2 * potential w (l ⊔ k⟮a⟯) U ψ := by
      simp [inductionRank, hUa1.ne, hpoteq]
    have hout : ExistsGoodChartSmall w (l ⊔ k⟮a⟯) (U - a) (taylor a ψ) := by
      rcases lt_or_eq_of_le (show inductionRank w _ (U - a) (taylor a ψ) ≤ inductionRank w l U ψ by
          rw [hr2]; unfold inductionRank; omega) with h | h
      · exact ih1 _ _ _ htr' hst2 hψ2 hcf2 h
      · refine ih2 _ _ _ htr' hst2 hψ2 hcf2 h (hsd hlt hhf ?_)
        rw [hr2] at h
        unfold inductionRank at h h0
        have hU : w U ≠ 1 := by intro h1; rw [if_pos h1] at h; omega
        rw [if_neg hU] at h h0; omega
    have h0' : ExistsGoodChart w (l ⊔ k⟮a⟯) (U - a) (taylor a ψ) := fun K hK A hA Ψ hΨ =>
      (hout 0 ⟨fun i => by simp, by simp⟩ K hK A hA Ψ hΨ).imp fun _ h => ⟨h.1, trivial⟩
    apply fin
    have := (hH _ U ψ).2.2 a _ hal' hlt hρU hU1 h0'
    simpa using this
  · have hle : infDist w U l ≤ infDist w U (l ⊔ k⟮a⟯) :=
      le_infDist U fun b hb => by simpa using had.2.2 0 hj b hb
    obtain ⟨hstl', hdeq⟩ := hdist' hle
    have had' : IsMinimalPowApprox w p (l ⊔ k⟮a⟯) U a j (infDist w U (l ⊔ k⟮a⟯)) := by rw [hdeq]; exact had
    apply fin
    rw [← hdeq]
    by_cases hcase : ∃ c ∈ l ⊔ k⟮a⟯, ∀ b ∈ l ⊔ k⟮a⟯, w b ≠ w (U - c)
    · have hU : w U < 1 := by
        rcases hor with h | ⟨h, -⟩
        · exact h
        obtain ⟨c, hc, hb⟩ := hcase
        obtain ⟨b, hb', hbe⟩ := exists_valuation_eq_sub_of_valuation_eq_one hstl' h c hc
        exact absurd hbe (hb b hb')
      refine hMultChartValueOutsideGroup _ U a j ψ hE2' hstl' hψ hcf' hj had' hcase ?_
      intro l'' U' ψ' htr'' hst'' hψ'' hcf'' hQ
      refine ih1 l'' U' ψ' (htr''.trans htr') hst'' hψ'' hcf'' ?_
      have hm : 2 * potential w l'' U' ψ' ≤ p * potential w l'' U' ψ' := Nat.mul_le_mul_right _ h2p
      have hi : (if w U' = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      unfold inductionRank at h0 ⊢
      rw [if_neg hU.ne] at h0 ⊢
      omega
    · push Not at hcase
      refine h34 _ U a j ψ hE2' hstl' hψ hcf' hj had' hcase ?_
      intro l'' U' ψ' htr'' hst'' hψ'' hcf'' hQ
      refine ih1 l'' U' ψ' (htr''.trans htr') hst'' hψ'' hcf'' ?_
      have hm : 2 * potential w l'' U' ψ' ≤ p * potential w l'' U' ψ' := Nat.mul_le_mul_right _ h2p
      unfold inductionRank at h0 ⊢
      rw [if_neg hQ.1.ne]
      omega

theorem existsGoodChartSmall_of_isAdmissibleState [Fact p.Prime] (hGoodChartOfPotentialZero : GoodChartOfPotentialZero k Ω w) (hMultChartValueOutsideGroup : MultipleChartOfValueOutsideGroup k Ω w p) (h34 : MultipleChartOfSameValueGroup k Ω w p)
    (hH : SmallFactorAndRecentring k Ω w p) (hC : ExistsFarRootApprox k Ω w p) (hD : DescentFromAdjoin k Ω w) (hP : PotentialProgress k Ω w) :
    ∀ (n m : ℕ) (l : IntermediateField k Ω) (U : Ω) (ψ : Polynomial Ω), LocalMonomializationSameTrdeg k Ω w l → IsAdmissibleState w l U →
      ψ ≠ 0 → CoeffsMem l ψ → inductionRank w l U ψ = n → rootDegreeSum w l ψ = m → ExistsGoodChartSmall w l U ψ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro l U ψ hE hst hψ hcf hn hm
  subst hn hm
  refine existsGoodChartSmall_of_lt_inductionRank hGoodChartOfPotentialZero hMultChartValueOutsideGroup h34 hH hC hD hP hE hst hψ hcf ?_ ?_
  · intro l' U' ψ' htr hst' hψ' hcf' hlt
    exact ihn _ hlt _ l' U' ψ' (localMonomializationSameTrdeg_of_trdeg_eq hE htr) hst' hψ' hcf' rfl rfl
  · intro l' U' ψ' htr hst' hψ' hcf' heq hlt
    exact ihm _ hlt l' U' ψ' (localMonomializationSameTrdeg_of_trdeg_eq hE htr) hst' hψ' hcf' heq rfl

end Desingularization.SemistableReduction.GoodCharts.InductionOnRank

namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization

theorem existsGoodChartSmallForAllStates_of_goodChartOfPotentialZero {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] (hGoodChartOfPotentialZero : GoodChartOfPotentialZero k Ω w) (hMultChartValueOutsideGroup : MultipleChartOfValueOutsideGroup k Ω w p)
    (h34 : MultipleChartOfSameValueGroup k Ω w p) (hH : SmallFactorAndRecentring k Ω w p) (hC : ExistsFarRootApprox k Ω w p) (hD : DescentFromAdjoin k Ω w)
    (hP : PotentialProgress k Ω w) : ExistsGoodChartSmallForAllStates k Ω w := fun l U ψ hE hst hψ hcf =>
  InductionOnRank.existsGoodChartSmall_of_isAdmissibleState hGoodChartOfPotentialZero hMultChartValueOutsideGroup h34 hH hC hD hP _ _ l U ψ hE hst hψ hcf rfl rfl

end Desingularization.SemistableReduction.GoodCharts
