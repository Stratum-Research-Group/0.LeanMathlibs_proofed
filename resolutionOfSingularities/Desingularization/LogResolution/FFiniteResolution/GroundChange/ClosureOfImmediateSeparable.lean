import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussLayoutOfGroundFrame
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.LeadingMonomials
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.LogResolution.UniformizationStates.RootsOfClosePolynomials
import Desingularization.LogResolution.UniformizationStates.SeparableRootInAdjoin
import Desingularization.LogResolution.FFiniteResolution.PBasis.NonarchimedeanNewtonMethod.SeparableDenseModel
open scoped NNReal IntermediateField
open Polynomial IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
namespace ResidualIndependence

open Desingularization.LogResolution.AlgClosedValuedFields.ClosureOfAdjoinRange

variable {p : ℕ} [Fact p.Prime]

private theorem mem_topologicalClosure_adjoin_of_isSeparable {S : Type u} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [IsAlgClosed S]
    [CharP S p] (κ' : Subfield S) (htv : ∀ a ∈ κ', a ≠ 0 → ‖a‖ = 1) (r : ℕ) (hr : 0 < r) (x' : Fin r → S)
    (hx0 : ∀ i, x' i ≠ 0) (hind : ∀ b : Fin r → ℤ, ‖∏ l, x' l ^ b l‖ = 1 → b = 0) (T : Subfield S)
    (hAdjoinSubset : ∀ a ∈ IntermediateField.adjoin κ' (Set.range x'), a ∈ T) (hTcl : IsClosed (T : Set S))
    (himm : ∀ a ∈ T, a ≠ 0 → ∃ c ∈ IntermediateField.adjoin κ' (Set.range x'), ‖a - c‖ < ‖a‖)
    (θ : S) (hθT : θ ∈ T)
    (hsep : IsSeparable ((IntermediateField.adjoin κ' (Set.range x')).toSubfield.topologicalClosure) θ) :
    θ ∈ (IntermediateField.adjoin κ' (Set.range x')).toSubfield.topologicalClosure := by
  classical
  set L0 := IntermediateField.adjoin κ' (Set.range x') with hL0
  set Kc : Subfield S := L0.toSubfield.topologicalClosure with hKc
  have hL0Kc : ∀ a ∈ L0, a ∈ Kc := fun a ha => Subfield.le_topologicalClosure _ ha
  have hKcT : ∀ a ∈ Kc, a ∈ T := by
    intro a ha
    have : closure (L0.toSubfield : Set S) ⊆ T := closure_minimal (fun b hb => hAdjoinSubset b hb) hTcl
    exact this ha
  have hnt : ∃ z ∈ Kc, 1 < ‖z‖ := by
    set i0 : Fin r := ⟨0, hr⟩
    have hx1 : ‖x' i0‖ ≠ 1 := by
      intro h1
      have hb := hind (Pi.single i0 1) (by
        rw [Fintype.prod_eq_single i0 (fun l hl => by simp [hl])]
        simpa using h1)
      have := congrFun hb i0
      simp at this
    have hmem : x' i0 ∈ Kc := hL0Kc _ (IntermediateField.subset_adjoin κ' _ ⟨i0, rfl⟩)
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · refine ⟨(x' i0)⁻¹, Kc.inv_mem hmem, ?_⟩
      rw [norm_inv]
      exact one_lt_inv₀ (norm_pos_iff.2 (hx0 i0)) |>.2 hlt
    · exact ⟨x' i0, hmem, hgt⟩
  let _ := nontriviallyNormedFieldOfExistsOneLtNorm Kc hnt
  let _ : NormedAlgebra Kc S := normedAlgebraSubfield Kc
  haveI : CompleteSpace Kc := (Subfield.isClosed_topologicalClosure _).completeSpace_coe
  haveI : IsUltrametricDist Kc := ⟨fun a b c => IsUltrametricDist.dist_triangle_max (a : S) b c⟩
  obtain ⟨δ, hδ, hK⟩ := exists_root_mem_adjoin_of_coeff_close (K := Kc) hsep
  set g := minpoly Kc θ with hg
  set n := g.natDegree with hn
  have hint : IsIntegral Kc θ := hsep.isIntegral
  have hn0 : 0 < n := minpoly.natDegree_pos hint
  have happ : ∀ i : Fin n, ∃ y ∈ L0, ‖((g.coeff i : Kc) : S) - y‖ < δ := by
    intro i
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (g.coeff i).2 δ hδ
    exact ⟨y, hy, by rwa [← dist_eq_norm]⟩
  choose ev hev hevd using happ
  let evK : Fin n → Kc := fun i => ⟨ev i, hL0Kc _ (hev i)⟩
  set g' : Kc[X] := X ^ n + ∑ i : Fin n, C (evK i) * X ^ (i : ℕ) with hg'
  have hg'm : g'.Monic := monic_X_pow_add_sum_C_mul_X_pow n evK
  have hg'n : g'.natDegree = n := natDegree_X_pow_add_sum_C_mul_X_pow n evK
  have hcl : ∀ k, ‖g'.coeff k - g.coeff k‖ ≤ δ := by
    intro k
    rw [hg', coeff_X_pow_add_sum_C_mul_X_pow]
    by_cases hk : k < n
    · rw [if_neg hk.ne, zero_add, dif_pos hk]
      have := hevd ⟨k, hk⟩
      rw [← norm_neg, neg_sub]
      exact this.le
    · rw [dif_neg hk, add_zero]
      by_cases hkn : k = n
      · have hmc : g.coeff n = 1 := (minpoly.monic hint).coeff_natDegree
        rw [if_pos hkn, hkn, hmc, sub_self, norm_zero]
        exact hδ.le
      · rw [if_neg hkn, coeff_eq_zero_of_natDegree_lt (by omega), sub_zero, norm_zero]
        exact hδ.le
  obtain ⟨θ', hθ', hmem⟩ := hK g' hg'm hg'n hcl
  obtain ⟨hadj, hdeg⟩ := adjoin_simple_eq_of_mem hint g' hg'm hg'n.le hθ' hmem
  set Tk : IntermediateField Kc S := Subfield.toIntermediateField T (fun c => hKcT _ c.2) with hTk
  have hθ'T : θ' ∈ T := by
    have h1 : θ' ∈ Kc⟮θ⟯ := hadj ▸ IntermediateField.mem_adjoin_simple_self Kc θ'
    have h2 : Kc⟮θ⟯ ≤ Tk := IntermediateField.adjoin_simple_le_iff.2 hθT
    exact h2 h1
  have hsep' : IsSeparable Kc θ' := by
    haveI := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (F := Kc) (x := θ)).2 hsep
    have h1 : θ' ∈ Kc⟮θ⟯ := hadj ▸ IntermediateField.mem_adjoin_simple_self Kc θ'
    exact IntermediateField.isSeparable_of_mem_isSeparable Kc S h1
  have hint' : IsIntegral Kc θ' := hsep'.isIntegral
  have hg'eq : g' = minpoly Kc θ' :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint') hg'm (minpoly.dvd Kc θ' hθ')
      (by rw [hg'n, hdeg])
  have hg'sep : g'.Separable := hg'eq ▸ hsep'
  let φ : L0 →+* Kc := (algebraMap L0 S).codRestrict Kc (fun a => hL0Kc _ a.2)
  let evL : Fin n → L0 := fun i => ⟨ev i, hev i⟩
  set g0 : L0[X] := X ^ n + ∑ i : Fin n, C (evL i) * X ^ (i : ℕ) with hg0
  have hmap : g0.map φ = g' := by
    rw [hg0, hg']
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hcomp : (algebraMap Kc S).comp φ = algebraMap L0 S := RingHom.ext fun _ => rfl
  have hg0θ : aeval θ' g0 = 0 := by
    rw [aeval_def, ← hcomp, ← Polynomial.eval₂_map, hmap, ← aeval_def, hθ']
  have hg0sep : g0.Separable := (Polynomial.separable_map φ).1 (hmap ▸ hg'sep)
  have hsepL : IsSeparable L0 θ' := hg0sep.of_dvd (minpoly.dvd L0 θ' hg0θ)
  set w : Valuation S ℝ≥0 := NormedField.valuation with hw
  have hwn : ∀ a : S, (w a : ℝ) = ‖a‖ := fun a => by rw [hw, NormedField.valuation_apply, coe_nnnorm]
  have hc : ThickLocalUniformization.IsCompleteValuation w := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation.isCompleteValuation_of_completeSpace
  have htv' : Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.IsTriviallyValued w κ' := by
    intro a ha
    apply NNReal.eq
    rw [hwn, NNReal.coe_one]
    exact htv _ a.2 ha
  have hVI : Desingularization.MultiplicativelyIndependentValues w x' := by
    refine ⟨hx0, fun b hb => hind b ?_⟩
    have h := congrArg (fun t : ℝ≥0 => (t : ℝ)) hb
    simp only [NNReal.coe_prod, NNReal.coe_zpow, NNReal.coe_one] at h
    rw [norm_prod]
    simpa [norm_zpow, hwn] using h
  set Tκ : IntermediateField κ' S := Subfield.toIntermediateField T
    (fun c => hAdjoinSubset _ (IntermediateField.algebraMap_mem _ c)) with hTκ
  have himm' : ∀ a ∈ IntermediateField.adjoin κ' (Set.range x' ∪ Set.range (fun _ : Fin 1 => θ')), a ≠ 0 →
      ∃ c ∈ IntermediateField.adjoin κ' (Set.range x'), w (a - c) < w a := by
    intro a ha ha0
    have hle : IntermediateField.adjoin κ' (Set.range x' ∪ Set.range (fun _ : Fin 1 => θ')) ≤ Tκ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro b (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact hAdjoinSubset _ (IntermediateField.subset_adjoin κ' _ ⟨i, rfl⟩)
      · exact hθ'T
    obtain ⟨c, hcL, hcn⟩ := himm a (hle ha) ha0
    refine ⟨c, hcL, ?_⟩
    rw [← NNReal.coe_lt_coe, hwn, hwn]
    exact hcn
  have hcls := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.immediateSeparableSubsetClosure (p := p) S w hc κ' htv' r x' hVI 1 (fun _ => θ') (fun _ => hsepL) himm'
  have hθ'Kc : θ' ∈ Kc := by
    show θ' ∈ closure (L0.toSubfield : Set S)
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b, hb, hbd⟩ := hcls θ' (IntermediateField.subset_adjoin κ' _ (Or.inr ⟨0, rfl⟩)) ε.toNNReal
      (Real.toNNReal_pos.2 hε)
    refine ⟨b, hb, ?_⟩
    rw [dist_eq_norm, ← hwn]
    have := (NNReal.coe_lt_coe.2 hbd)
    rwa [Real.coe_toNNReal _ hε.le] at this
  have hbot : Kc⟮θ'⟯ = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.2
    (IntermediateField.mem_bot.2 ⟨⟨θ', hθ'Kc⟩, rfl⟩)
  rw [hbot] at hmem
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hmem
  rw [← hc]
  exact c.2

end ResidualIndependence

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence

theorem closure_eq_of_immediate_separable (p : ℕ) [Fact p.Prime] : ClosureEqOfImmediateSeparable.{u} p := by
  intro E _ _ _ _ F' r x C hF' hx0 hind hC hfin hsep himm y
  classical
  set D := Subfield.closure ((F' : Set E) ∪ Set.range x) with hD
  have hDC : ∀ d ∈ D, d ∈ C := by
    intro d hd
    show d ∈ (C : Set E)
    rw [hC]
    exact subset_closure hd
  have hFD : ∀ f ∈ F', f ∈ D := fun f hf => Subfield.subset_closure (Or.inl hf)
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have hDF : ∀ d ∈ D, d ∈ F' := by
      intro d hd
      have : D = F' := by
        rw [hD, Set.range_eq_empty, Set.union_empty, Subfield.closure_eq]
      rwa [this] at hd
    have hone : ∀ e : E, e ≠ 0 → ‖e‖ = 1 := by
      intro e he
      obtain ⟨z, hz, hez⟩ := himm e he
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [sub_zero] at hez
        exact lt_irrefl _ hez
      have h1 : ‖z‖ = 1 := hF' z (hDF z hz) hz0
      have ha : ‖e‖ ≤ max ‖z‖ ‖e - z‖ := by
        simpa using IsUltrametricDist.norm_add_le_max z (e - z)
      have hb : ‖z‖ ≤ max ‖e‖ ‖e - z‖ := by
        have := IsUltrametricDist.norm_add_le_max e (z - e)
        rwa [add_sub_cancel, norm_sub_rev z e] at this
      rw [max_eq_left hez.le] at hb
      have hez2 : ‖e‖ ≤ ‖z‖ := by
        rcases le_max_iff.1 ha with h | h
        · exact h
        · exact absurd (lt_of_le_of_lt h hez) (lt_irrefl _)
      linarith
    by_cases hy0 : y = 0
    · rw [hy0]; exact C.zero_mem
    obtain ⟨z, hz, hyz⟩ := himm y hy0
    by_cases hyz0 : y - z = 0
    · rw [sub_eq_zero.1 hyz0]; exact hDC z hz
    · rw [hone _ hyz0, hone _ hy0] at hyz
      exact absurd hyz (lt_irrefl _)
  · obtain ⟨S, _, _, _, _, f, hf⟩ := Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed.{u} E
    haveI : CharP S p := (f.charP_iff_charP p).1 inferInstance
    have hiso : Isometry f := AddMonoidHomClass.isometry_of_norm f hf
    set κ' : Subfield S := F'.map f with hκ'
    set x' : Fin r → S := fun i => f (x i) with hx'
    set L0 := IntermediateField.adjoin κ' (Set.range x') with hL0
    set T : Subfield S := f.fieldRange with hT
    have hTcl : IsClosed (T : Set S) := by
      rw [hT, RingHom.coe_fieldRange]
      exact hiso.isClosedEmbedding.isClosed_range
    have hDL : ∀ d ∈ D, f d ∈ L0 := by
      have : D ≤ L0.toSubfield.comap f := by
        rw [hD, Subfield.closure_le]
        rintro b (hb | ⟨i, rfl⟩)
        · show f b ∈ L0
          exact L0.algebraMap_mem ⟨f b, Subfield.mem_map.2 ⟨b, hb, rfl⟩⟩
        · show f (x i) ∈ L0
          exact IntermediateField.subset_adjoin κ' _ ⟨i, rfl⟩
      exact fun d hd => this hd
    have hLD : ∀ a ∈ L0, ∃ d ∈ D, f d = a := by
      set Dk : IntermediateField κ' S := Subfield.toIntermediateField (D.map f)
        (fun c => by
          obtain ⟨b, hb, hbc⟩ := Subfield.mem_map.1 c.2
          exact Subfield.mem_map.2 ⟨b, hFD b hb, hbc⟩) with hDk
      have hle : L0 ≤ Dk := by
        rw [hL0, IntermediateField.adjoin_le_iff]
        rintro b ⟨i, rfl⟩
        exact Subfield.mem_map.2 ⟨x i, Subfield.subset_closure (Or.inr ⟨i, rfl⟩), rfl⟩
      intro a ha
      exact Subfield.mem_map.1 (hle ha)
    have hAdjoinSubset : ∀ a ∈ L0, a ∈ T := by
      intro a ha
      obtain ⟨d, _, rfl⟩ := hLD a ha
      exact ⟨d, rfl⟩
    have himmS : ∀ a ∈ T, a ≠ 0 → ∃ c ∈ L0, ‖a - c‖ < ‖a‖ := by
      rintro a ⟨b, rfl⟩ ha0
      have hb0 : b ≠ 0 := fun h => ha0 (by rw [h, map_zero])
      obtain ⟨z, hz, hbz⟩ := himm b hb0
      refine ⟨f z, hDL z hz, ?_⟩
      rw [← map_sub, hf, hf]
      exact hbz
    have htvS : ∀ a ∈ κ', a ≠ 0 → ‖a‖ = 1 := by
      intro a ha ha0
      obtain ⟨b, hb, rfl⟩ := Subfield.mem_map.1 ha
      rw [hf]
      exact hF' b hb (fun h => ha0 (by rw [h, map_zero]))
    have hx0S : ∀ i, x' i ≠ 0 := fun i => (map_ne_zero f).2 (hx0 i)
    have hindS : ∀ b : Fin r → ℤ, ‖∏ l, x' l ^ b l‖ = 1 → b = 0 := by
      intro b hb
      apply hind b
      have : ∏ l, x' l ^ b l = f (intMonomial x b) := by
        simp [hx', intMonomial, map_prod, map_zpow₀]
      rwa [this, hf] at hb
    set Kc : Subfield S := L0.toSubfield.topologicalClosure with hKc
    have hCK : ∀ c ∈ C, f c ∈ Kc := by
      intro c hc
      have hc' : c ∈ closure (D : Set E) := by rw [← hC]; exact hc
      show f c ∈ closure (L0.toSubfield : Set S)
      rw [Metric.mem_closure_iff] at hc' ⊢
      intro ε hε
      obtain ⟨d, hd, hcd⟩ := hc' ε hε
      exact ⟨f d, hDL d hd, by rw [hiso.dist_eq]; exact hcd⟩
    obtain ⟨α, hα⟩ := Field.exists_primitive_element C E
    have hsepθ : IsSeparable Kc (f α) := by
      let ψ : C →+* Kc := (f.comp (algebraMap C E)).codRestrict Kc (fun c => hCK _ c.2)
      have hPs : (minpoly C α).Separable := Algebra.IsSeparable.isSeparable C α
      have hmap : ((minpoly C α).map ψ).Separable := (Polynomial.separable_map ψ).2 hPs
      have hcomp : (algebraMap Kc S).comp ψ = f.comp (algebraMap C E) := RingHom.ext fun _ => rfl
      have hroot : aeval (f α) ((minpoly C α).map ψ) = 0 := by
        rw [aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, ← aeval_def, minpoly.aeval,
          map_zero]
      exact hmap.of_dvd (minpoly.dvd Kc (f α) hroot)
    have hθ := mem_topologicalClosure_adjoin_of_isSeparable (p := p) κ' htvS r hr x' hx0S hindS T hAdjoinSubset hTcl himmS (f α) ⟨α, rfl⟩ hsepθ
    have hαC : α ∈ C := by
      show α ∈ (C : Set E)
      rw [hC, Metric.mem_closure_iff]
      intro ε hε
      have hθ' : f α ∈ closure (L0.toSubfield : Set S) := hθ
      obtain ⟨l, hl, hld⟩ := Metric.mem_closure_iff.1 hθ' ε hε
      obtain ⟨d, hd, rfl⟩ := hLD l hl
      exact ⟨d, hd, by rw [← hiso.dist_eq]; exact hld⟩
    have hbot : C⟮α⟯ = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.2
      (IntermediateField.mem_bot.2 ⟨⟨α, hαC⟩, rfl⟩)
    have hy : y ∈ C⟮α⟯ := by rw [hα]; exact IntermediateField.mem_top
    rw [hbot] at hy
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hy
    rw [← hc]
    exact c.2

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
