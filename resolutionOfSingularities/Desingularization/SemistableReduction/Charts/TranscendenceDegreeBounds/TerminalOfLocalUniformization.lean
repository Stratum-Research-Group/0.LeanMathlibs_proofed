import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.Charts.TranscendenceDegreeBounds.ResidueIndependentExtensions
import Desingularization.SemistableReduction.Charts.RegularCenterMonomializing
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselizationSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace TranscendenceDegreeBounds
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem aeval_mem_intermediateField {ι : Type} (f : ι → Ω) {L : IntermediateField k Ω} (hf : ∀ i, f i ∈ L)
    (P : MvPolynomial ι k) : MvPolynomial.aeval f P ∈ L := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using L.algebraMap_mem a
  | add p q hp hq => simpa using L.add_mem hp hq
  | mul_X p i hp => simpa using L.mul_mem hp (hf i)

theorem isIntegral_of_monic_of_coeff_mem {L : IntermediateField k Ω} {p : Polynomial Ω} (hm : p.Monic)
    (hc : ∀ i, p.coeff i ∈ L) {a : Ω} (h : p.eval a = 0) : IsIntegral L a := by
  have hl : p ∈ Polynomial.lifts (algebraMap L Ω) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
  exact ⟨q, hqm, by rw [← Polynomial.eval_map, hq, h]⟩

end TranscendenceDegreeBounds
open TranscendenceDegreeBounds

private lemma tol_mem_loc {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {B : Subalgebra k Ω} {f : Ω} :
    f ∈ localizationAtCenterSubalgebra w B ↔ ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h :=
  Iff.rfl

private lemma tol_laurent_mem {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {ι : Type} [Fintype ι]
    {u : ι → Ω} {L : IntermediateField k Ω} (hu : ∀ i, u i ∈ L) (a : ι → ℤ) :
    laurentMonomial u a ∈ L := by
  unfold laurentMonomial
  exact prod_mem fun i _ => zpow_mem (hu i) (a i)

private lemma tol_val_laurent {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {ι : Type} [Fintype ι]
    (u : ι → Ω) (a : ι → ℤ) : w (laurentMonomial u a) = ∏ i, w (u i) ^ a i := by
  unfold laurentMonomial
  simp [map_prod, map_zpow₀]

private lemma tol_laurent_sum {Ω : Type u} [Field Ω] {α β : Type} [Fintype α] [Fintype β]
    (u : α ⊕ β → Ω) (a : α ⊕ β → ℤ) :
    laurentMonomial u a = laurentMonomial (fun i => u (Sum.inl i)) (fun i => a (Sum.inl i)) *
      laurentMonomial (fun j => u (Sum.inr j)) (fun j => a (Sum.inr j)) := by
  unfold laurentMonomial
  exact Fintype.prod_sum_type _

private lemma tol_laurent_single {Ω : Type u} [Field Ω] {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : ι → Ω) (i : ι) : laurentMonomial u (Pi.single i 1) = u i := by
  unfold laurentMonomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

theorem terminalOfLocalUniformization {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hE : Desingularization.SemistableReduction.Charts.ExistsRegularCenterMonomializing k Ω w) (hA : Desingularization.SemistableReduction.LocalMonomialization.AbhyankarInequality k Ω w) (hS : Desingularization.SemistableReduction.Charts.ExistsSeparatingResidueBasis k Ω w) (hR : Desingularization.SemistableReduction.Charts.TrdegEqOfRegularParameters k Ω w)
    (hP : Desingularization.SemistableReduction.Charts.ExistsMonogenicPresentation k Ω w) (hH : Desingularization.SemistableReduction.Charts.HenselizationEqOfStandardPresentation k Ω w) (hM : Desingularization.SemistableReduction.Charts.PerronMultiplicative Ω w) : Desingularization.SemistableReduction.LocalMonomialization.TerminalOfLocalUniformization k Ω w := by
  classical
  unfold Desingularization.SemistableReduction.Charts.ExistsRegularCenterMonomializing at hE
  unfold Desingularization.SemistableReduction.LocalMonomialization.AbhyankarInequality at hA
  unfold Desingularization.SemistableReduction.Charts.ExistsSeparatingResidueBasis at hS
  unfold Desingularization.SemistableReduction.Charts.TrdegEqOfRegularParameters at hR
  unfold Desingularization.SemistableReduction.Charts.ExistsMonogenicPresentation at hP
  unfold Desingularization.SemistableReduction.Charts.HenselizationEqOfStandardPresentation at hH
  unfold Desingularization.SemistableReduction.Charts.PerronMultiplicative at hM
  have hA' : Desingularization.SemistableReduction.LocalMonomialization.AbhyankarInequality k Ω w := hA
  unfold Desingularization.SemistableReduction.LocalMonomialization.TerminalOfLocalUniformization
  intro n hn
  unfold Desingularization.SemistableReduction.LocalMonomialization.TerminalPointsExist
  intro K hK hKn hpos
  have hKfin : Algebra.EssFiniteType k K := hK.1
  obtain ⟨x, hx, hxind⟩ := exists_valIndep_fin_ratRank hw hA' hKfin
  obtain ⟨W0, hW0K, hW0ind⟩ := exists_resIndep_fin_resTrdeg hw hA' hKfin
  have hW0one : ∀ i, w (W0 i) = 1 := fun i => by
    simpa using hW0ind (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
  have hxne : ∀ i, x i ≠ 0 := hxind.1
  obtain ⟨B, m, z, hB, hz, hmax, hdim, hmon⟩ := hE n hn K hK hKn
    (Finset.univ.image x ∪ Finset.univ.image W0) (by
      intro ψ hψ
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hψ
      rcases hψ with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨(hx i).1, hxne i⟩
      · refine ⟨hW0K i, fun h0 => ?_⟩
        have := hW0one i
        rw [h0, map_zero] at this
        exact zero_ne_one this)
  have hBR : ∀ f ∈ B, f ∈ localizationAtCenterSubalgebra w B := fun f hf =>
    tol_mem_loc.2 ⟨f, hf, 1, B.one_mem, map_one w, (div_one f).symm⟩
  have hRle : ∀ f ∈ localizationAtCenterSubalgebra w B, w f ≤ 1 := by
    intro f hf
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := tol_mem_loc.1 hf
    rw [map_div₀, hh1, div_one]
    exact hB.2.1 g hg
  have hRK : ∀ f ∈ localizationAtCenterSubalgebra w B, f ∈ K := by
    intro f hf
    obtain ⟨g, hg, h, hh, -, rfl⟩ := tol_mem_loc.1 hf
    exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩
  have hzK : ∀ i, z i ∈ K := fun i => hRK _ (hz i).1
  obtain ⟨s, W, hWR, hWind, hWsep, -⟩ := hS B hB.1 hB.2.1
  have hz' : ∀ i, z i ∈ localizationAtCenterSubalgebra w B ∧ w (z i) < 1 := fun i => ⟨(hz i).1, (hz i).2.1⟩
  obtain ⟨hzWind, htrK⟩ := hR K B hB (Fin m) z s W hz' hWR hWind hmax hWsep (by simpa using hdim)
  obtain ⟨θ, G, hGm, hGθ, hGd, hloc⟩ := hP B hB.1 hB.2.1 (Fin m) z s W hz' hWR hWind hmax hWsep
  have hKeq : K = IntermediateField.adjoin k (insert θ (Set.range (Sum.elim z W))) := by
    apply le_antisymm
    · intro f hf
      obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
      have key : ∀ b ∈ B, b ∈ IntermediateField.adjoin k (insert θ (Set.range (Sum.elim z W))) := by
        intro b hb
        have hbR := hBR b hb
        rw [hloc] at hbR
        obtain ⟨g1, hg1, h1, hh1, -, rfl⟩ := tol_mem_loc.1 hbR
        exact div_mem (IntermediateField.algebra_adjoin_le_adjoin k _ hg1)
          (IntermediateField.algebra_adjoin_le_adjoin k _ hh1)
      exact div_mem (key g hg) (key h hh)
    · rw [IntermediateField.adjoin_le_iff]
      intro f hf
      have hfA : f ∈ Algebra.adjoin k (insert θ (Set.range (Sum.elim z W))) := Algebra.subset_adjoin hf
      have hfR : f ∈ localizationAtCenterSubalgebra w B := by
        rw [hloc]
        exact tol_mem_loc.2 ⟨f, hfA, 1, Subalgebra.one_mem _, map_one w, (div_one f).symm⟩
      exact hRK f hfR
  obtain ⟨θ₀, hθ₀, -, hhens⟩ := hH K (Fin m) z s W θ G (fun i => (hz i).2.1) hWind hGm hGθ hGd hKeq
  obtain ⟨r, c, b, hrc, hyind, hy1, hζ1, -, hrepr0, hmono⟩ :=
    hM (Fin m) z (fun i => (hz i).2.2) ∅ (by simp)
  have hmonK : ∀ a, laurentMonomial z a ∈ K := fun a => tol_laurent_mem hzK a
  have hvalz : ∀ a : Fin m → ℤ, w (laurentMonomial z a) =
      ∏ j : Fin r, w (laurentMonomial z (b (Sum.inl j))) ^ (b.repr a (Sum.inl j)) := by
    intro a
    rw [hmono a, tol_val_laurent, Fintype.prod_sum_type]
    simp only [hζ1, one_zpow, Finset.prod_const_one, mul_one]
  have hmonx : ∀ i, ∃ e ∈ localizationAtCenterSubalgebra w B, w e = 1 ∧ ∃ a, x i = e * laurentMonomial z a :=
    fun i => hmon (x i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  choose ex hexR hex1 ax hxa using hmonx
  have hρr : Desingularization.rationalRank (Desingularization.restrict w K) ≤ r := by
    refine card_le_of_valuation_eq_prod_zpow hxind (x := fun j => laurentMonomial z (b (Sum.inl j))) hyind.1
      (fun i j => b.repr (ax i) (Sum.inl j)) (fun i => ?_)
    rw [hxa i, map_mul, hex1 i, one_mul, hvalz]
  have hrρ : r ≤ Desingularization.rationalRank (Desingularization.restrict w K) :=
    le_ratRank_of_valIndep hw hA' hKfin (fun j => hmonK _) hyind
  have hW0e : ∀ i, ∃ e ∈ localizationAtCenterSubalgebra w B, ∃ γ : Fin c → ℤ,
      W0 i = e * laurentMonomial (fun l => laurentMonomial z (b (Sum.inr l))) γ := by
    intro i
    obtain ⟨e, heR, he1, a, ha⟩ :=
      hmon (W0 i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hva : w (laurentMonomial z a) = 1 := by
      have := hW0one i
      rwa [ha, map_mul, he1, one_mul] at this
    have h0 := hrepr0 a hva
    refine ⟨e, heR, fun l => b.repr a (Sum.inr l), ?_⟩
    rw [ha, hmono a, tol_laurent_sum]
    simp [laurentMonomial, h0]
  obtain ⟨nV, V, hVinj, hVinl, hVind, hτn⟩ := exists_residueIndependent_extension hw W
    (fun l => laurentMonomial z (b (Sum.inr l))) hWind hζ1 (localizationAtCenterSubalgebra w B) hRle hWsep
    W0 hW0ind hW0e
  have hWK : ∀ i, W i ∈ K := fun i => hRK _ (hWR i)
  have hVK : ∀ v, Sum.elim W (fun l => laurentMonomial z (b (Sum.inr l))) v ∈ K := by
    rintro (i | l)
    · exact hWK i
    · exact hmonK _
  have hnτ : nV ≤ Desingularization.residueTrdeg k (Desingularization.restrict w K) :=
    le_resTrdeg_of_resIndep hw hA' hKfin (fun t => hVK (V t)) hVind
  obtain ⟨l0, hl0⟩ : ∃ l0 : Fin c, ∀ t, V t ≠ Sum.inr l0 := by
    by_contra hcon
    push Not at hcon
    have hsurj : Function.Surjective V := by
      rintro (i | l)
      · exact hVinl i
      · exact hcon l
    have hcard := Fintype.card_of_bijective ⟨hVinj, hsurj⟩
    simp only [Fintype.card_fin, Fintype.card_sum] at hcard
    have hlt : Desingularization.rationalRank (Desingularization.restrict w K) +
        Desingularization.residueTrdeg k (Desingularization.restrict w K) < m + s := by
      have h1 := hpos
      unfold Desingularization.SemistableReduction.LocalMonomialization.HasPosCorank at h1
      rw [← htrK, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hrc' : r + c = m := by simpa using hrc
    omega
  let t' : Finset Ω := Finset.univ.image (fun j => laurentMonomial z (b (Sum.inl j))) ∪ Finset.univ.image W ∪
    (Finset.univ.erase l0).image (fun l => laurentMonomial z (b (Sum.inr l)))
  let l' : IntermediateField k Ω := IntermediateField.adjoin k (t' : Set Ω)
  have hyl' : ∀ j, laurentMonomial z (b (Sum.inl j)) ∈ l' := fun j =>
    IntermediateField.subset_adjoin k _ (by simp [t'])
  have hWl' : ∀ i, W i ∈ l' := fun i => IntermediateField.subset_adjoin k _ (by simp [t'])
  have hζl' : ∀ l, l ≠ l0 → laurentMonomial z (b (Sum.inr l)) ∈ l' := fun l hl =>
    IntermediateField.subset_adjoin k _ (by simp only [t', Finset.coe_union, Finset.coe_image]; exact Or.inr ⟨l, by simpa using hl, rfl⟩)
  have hl'l : l' ≤ l' ⊔ k⟮θ₀⟯ := le_sup_left
  have hθl : θ₀ ∈ l' ⊔ k⟮θ₀⟯ := (le_sup_right : k⟮θ₀⟯ ≤ l' ⊔ k⟮θ₀⟯) (IntermediateField.mem_adjoin_simple_self k θ₀)
  have hθint : IsIntegral l' θ₀ := by
    refine isIntegral_of_monic_of_coeff_mem (hGm.map _) (fun i => ?_) hθ₀
    rw [Polynomial.coeff_map]
    refine aeval_mem_intermediateField _ ?_ _
    rintro (i | i)
    · exact zero_mem _
    · exact hWl' i
  have hzF : ∀ i, z i ∈ IntermediateField.adjoin k (insert θ₀ (Set.range (Sum.elim z W))) := fun i =>
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨Sum.inl i, rfl⟩)
  have hWF : ∀ i, W i ∈ IntermediateField.adjoin k (insert θ₀ (Set.range (Sum.elim z W))) := fun i =>
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨Sum.inr i, rfl⟩)
  have hθF : θ₀ ∈ IntermediateField.adjoin k (insert θ₀ (Set.range (Sum.elim z W))) :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hmonF : ∀ a, laurentMonomial z a ∈ IntermediateField.adjoin k (insert θ₀ (Set.range (Sum.elim z W))) :=
    fun a => tol_laurent_mem hzF a
  have hL : l' ⊔ k⟮θ₀⟯ ≤ l' ⊔ k⟮θ₀⟯ ⊔ k⟮laurentMonomial z (b (Sum.inr l0))⟯ := le_sup_left
  have hTmem : laurentMonomial z (b (Sum.inr l0)) ∈ l' ⊔ k⟮θ₀⟯ ⊔ k⟮laurentMonomial z (b (Sum.inr l0))⟯ :=
    (le_sup_right : k⟮laurentMonomial z (b (Sum.inr l0))⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self k _)
  have heq : l' ⊔ k⟮θ₀⟯ ⊔ k⟮laurentMonomial z (b (Sum.inr l0))⟯ =
      IntermediateField.adjoin k (insert θ₀ (Set.range (Sum.elim z W))) := by
    apply le_antisymm
    · refine sup_le (sup_le ?_ ?_) ?_
      · rw [IntermediateField.adjoin_le_iff]
        intro f hf
        have hf' : f ∈ t' := hf
        simp only [t', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase] at hf'
        rcases hf' with (⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨l, -, rfl⟩
        · exact hmonF _
        · exact hWF i
        · exact hmonF _
      · exact IntermediateField.adjoin_simple_le_iff.2 hθF
      · exact IntermediateField.adjoin_simple_le_iff.2 (hmonF _)
    · rw [IntermediateField.adjoin_le_iff]
      rintro f (rfl | ⟨v, rfl⟩)
      · exact hL hθl
      · rcases v with i | i
        · show z i ∈ _
          rw [← tol_laurent_single z i, hmono (Pi.single i 1)]
          refine tol_laurent_mem ?_ _
          rintro (j | l)
          · exact hL (hl'l (hyl' j))
          · by_cases hl : l = l0
            · subst hl
              exact hTmem
            · exact hL (hl'l (hζl' l hl))
        · exact hL (hl'l (hWl' i))
  have hlow : ((Fintype.card (Fin m ⊕ Fin s) : ℕ) : Cardinal) ≤
      Algebra.trdeg k ↥(l' ⊔ k⟮θ₀⟯ ⊔ k⟮laurentMonomial z (b (Sum.inr l0))⟯) := by
    refine card_le_trdeg_of_algebraicIndependent (fun v => ?_) hzWind
    rw [heq]
    rcases v with i | i
    · exact hzF i
    · exact hWF i
  have hup := trdeg_sup_adjoin_le_add_one (l' ⊔ k⟮θ₀⟯) (laurentMonomial z (b (Sum.inr l0)))
  have hcard' : t'.card ≤ r + s + (c - 1) := by
    refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (by simp [Finset.card_erase_of_mem])
  have htr : Algebra.trdeg k ↥(l' ⊔ k⟮θ₀⟯) + 1 = Algebra.trdeg k K := by
    rw [← htrK]
    have hfin : Algebra.trdeg k ↥(l' ⊔ k⟮θ₀⟯) ≤ ((r + s + (c - 1) : ℕ) : Cardinal) := by
      rw [trdeg_sup_adjoin_eq_of_isIntegral hθint]
      exact (trdeg_adjoin_le_card t').trans (by exact_mod_cast hcard')
    obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 (hfin.trans_lt Cardinal.natCast_lt_aleph0)
    rw [ha] at hfin hup
    rw [ha]
    have hc := l0.pos
    have hrc' : r + c = m := by simpa using hrc
    have h1 : a ≤ r + s + (c - 1) := by exact_mod_cast hfin
    have h2 : m + s ≤ a + 1 := by
      have h3 := hlow.trans hup
      simp only [Fintype.card_sum, Fintype.card_fin] at h3
      exact_mod_cast h3
    have h4 : a + 1 = Fintype.card (Fin m) + s := by simp only [Fintype.card_fin]; omega
    exact_mod_cast h4
  have hhens' : henselization w (l' ⊔ k⟮θ₀⟯ ⊔ k⟮laurentMonomial z (b (Sum.inr l0))⟯) = henselization w K := by
    rw [heq, hhens]
  have hlfin : Algebra.EssFiniteType k ↥(l' ⊔ k⟮θ₀⟯) :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_sup (IntermediateField.fg_adjoin_finset t')
      (by simpa using IntermediateField.fg_adjoin_finset (F := k) ({θ₀} : Finset Ω)))
  have hsupfin : Algebra.EssFiniteType k ↥(l' ⊔ k⟮θ₀⟯ ⊔ k⟮laurentMonomial z (b (Sum.inr l0))⟯) :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_sup (IntermediateField.essFiniteType_iff.1 hlfin)
      (by simpa using IntermediateField.fg_adjoin_finset (F := k) ({laurentMonomial z (b (Sum.inr l0))} : Finset Ω)))
  obtain ⟨hrk, hrs⟩ := sameRatRankResTrdeg_of_henselization_eq hw hhens'
  obtain ⟨hrl, hsl⟩ := ratRank_le_and_resTrdeg_le_of_le hw hA' hsupfin hL
  have hrl2 : r ≤ Desingularization.rationalRank (Desingularization.restrict w (l' ⊔ k⟮θ₀⟯)) :=
    le_ratRank_of_valIndep hw hA' hlfin (fun j => hl'l (hyl' j)) hyind
  have hVl : ∀ v, v ≠ Sum.inr l0 →
      Sum.elim W (fun l => laurentMonomial z (b (Sum.inr l))) v ∈ l' ⊔ k⟮θ₀⟯ := by
    rintro (i | l) hv
    · exact hl'l (hWl' i)
    · exact hl'l (hζl' l (fun h => hv (h ▸ rfl)))
  have hsl2 : nV ≤ Desingularization.residueTrdeg k (Desingularization.restrict w (l' ⊔ k⟮θ₀⟯)) :=
    le_resTrdeg_of_resIndep hw hA' hlfin (fun t => hVl (V t) (hl0 t)) hVind
  refine ⟨l' ⊔ k⟮θ₀⟯, laurentMonomial z (b (Sum.inr l0)), ?_⟩
  unfold Desingularization.IsTerminalPresentation
  refine ⟨hlfin, htr, hhens', ?_, ?_⟩
  · omega
  · omega
