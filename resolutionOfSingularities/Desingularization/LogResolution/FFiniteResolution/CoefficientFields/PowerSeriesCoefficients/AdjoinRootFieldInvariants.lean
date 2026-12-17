import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialChartUniformization
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

noncomputable def adjoinRootField {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω} {K₀ : Set Ω}
    {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (a : Ω) : IntermediateField σ.κ Ω :=
  IntermediateField.adjoin σ.κ ((σ.l : Set Ω) ∪ {a})

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in
def AdjoinRootFieldHasStateInvariants : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    letI : Algebra σ.κ (adjoinRootField p σ rc.a) := (adjoinRootField p σ rc.a).toSubalgebra.algebra
    letI : Algebra σ.κ ↥(adjoinRootField p σ rc.a ⊔ σ.κ⟮σ.U⟯) :=
      (adjoinRootField p σ rc.a ⊔ σ.κ⟮σ.U⟯).toSubalgebra.algebra
    AdjoinRootStepData p w σ rc →
    ThickLocalUniformization.IsThick p (Desingularization.restrict w (adjoinRootField p σ rc.a)) ∧ ThickLocalUniformization.InValuationClosure w (adjoinRootField p σ rc.a : Set Ω) K₀ ∧
    Desingularization.rationalRank (Desingularization.restrict w (adjoinRootField p σ rc.a)) = r₀ ∧ Desingularization.residueTrdeg σ.κ (Desingularization.restrict w (adjoinRootField p σ rc.a)) = d₀ ∧
    ThickLocalUniformization.IsThick p (Desingularization.restrict w (adjoinRootField p σ rc.a ⊔ σ.κ⟮σ.U⟯)) ∧ Desingularization.rationalRank (Desingularization.restrict w (adjoinRootField p σ rc.a ⊔ σ.κ⟮σ.U⟯)) = r₀ ∧
    Desingularization.residueTrdeg σ.κ (Desingularization.restrict w (adjoinRootField p σ rc.a ⊔ σ.κ⟮σ.U⟯)) = d₀

def ChartParameterNeZero : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω) (l : IntermediateField κ Ω)
    (S : CoordinateChart p w κ l) (i : Fin S.c), ((S.y i : S.S) : Ω) ≠ 0

namespace AdjoinUnionIntegral
variable {p}
variable {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem valuation_le_one_of_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {g : Ω} (hg : g ∈ C.ambientSubring) :
    w g ≤ 1 := by
  obtain ⟨s, hs, rfl⟩ := (Subalgebra.mem_map.1 hg)
  have h := RegularChartData.IsRegularChartData.valuation_le_one (v := Desingularization.restrict w l) ⟨C.chart.1, C.chart.2.1⟩ ⟨s, hs⟩
  exact h

theorem div_mem_ambientSubring_of_valuation_eq_one {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {g h : Ω}
    (hg : g ∈ C.ambientSubring) (hh : h ∈ C.ambientSubring) (hw : w h = 1) : g / h ∈ C.ambientSubring := by
  obtain ⟨s, hs, rfl⟩ := (Subalgebra.mem_map.1 hh)
  have hu := RegularChartData.IsRegularChartData.isUnit_of_valuation_eq_one (v := Desingularization.restrict w l) ⟨C.chart.1, C.chart.2.1⟩ ⟨s, hs⟩ hw
  obtain ⟨u, hu⟩ := hu
  have hinv := RegularChartData.inv_coe_unit_eq_coe_inv (K := l) u
  rw [div_eq_mul_inv]
  refine C.ambientSubring.mul_mem hg ?_
  have : (l.val s)⁻¹ = ((((u⁻¹ : C.Sˣ) : C.S) : l) : Ω) := by
    rw [← hinv, hu]; simp
  rw [this]
  exact Subalgebra.mem_map.2 ⟨_, (((u⁻¹ : C.Sˣ) : C.S)).2, rfl⟩

theorem eval_mem_of_coeff_mem (T : Subring Ω) (g : Polynomial Ω) (hg : ∀ i, g.coeff i ∈ T) {x : Ω} (hx : x ∈ T) :
    g.eval x ∈ T := by
  rw [eval_eq_sum_range]
  exact T.sum_mem fun i _ => T.mul_mem (hg i) (T.pow_mem hx i)

end AdjoinUnionIntegral
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace AdjoinUnionIntegral
variable {Ω : Type u} [Field Ω]

theorem isIntegral_of_eval_eq_zero {κ : Subfield Ω} (l : IntermediateField κ Ω) {a : Ω} (f : Polynomial Ω) (hf : f ≠ 0)
    (hc : ∀ i, f.coeff i ∈ l) (ha : f.eval a = 0) : IsIntegral l a := by
  have hl : f ∈ Polynomial.lifts (algebraMap l Ω) := (lifts_iff_coeff_lifts f).2 fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨g, hg⟩ := (mem_lifts f).1 hl
  refine IsAlgebraic.isIntegral ⟨g, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hg
    exact hf hg.symm
  · rw [aeval_def, eval₂_eq_eval_map, hg, ha]

theorem mem_adjoin_adjoin_of_mem_adjoin_union {κ : Subfield Ω} (l : IntermediateField κ Ω) (a : Ω) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin κ ((l : Set Ω) ∪ {a})) : x ∈ IntermediateField.adjoin l {a} := by
  rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hx
  refine (Subfield.closure_le.2 ?_) hx
  rintro y (⟨r, rfl⟩ | hy | hy)
  · exact (IntermediateField.adjoin l {a}).algebraMap_mem (algebraMap κ l r)
  · exact (IntermediateField.adjoin l {a}).algebraMap_mem ⟨y, hy⟩
  · rw [Set.mem_singleton_iff.1 hy]; exact IntermediateField.mem_adjoin_simple_self l a

theorem transcendental_adjoin_union_of_isIntegral {κ : Subfield Ω} (l : IntermediateField κ Ω) {a U : Ω} (ha : IsIntegral l a)
    (hU : Transcendental l U) : Transcendental (IntermediateField.adjoin κ ((l : Set Ω) ∪ {a})) U := by
  have := IntermediateField.isAlgebraic_adjoin_simple ha
  have hM : Transcendental (IntermediateField.adjoin l {a}) U := hU.extendScalars _
  let L := IntermediateField.adjoin κ ((l : Set Ω) ∪ {a})
  let M := IntermediateField.adjoin l {a}
  let φ : L →+* M :=
    { toFun := fun x => ⟨x.1, mem_adjoin_adjoin_of_mem_adjoin_union l a x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let _ : Algebra L M := φ.toAlgebra
  have : IsScalarTower L M Ω := .of_algebraMap_eq fun _ => rfl
  exact hM.restrictScalars (fun x y h => Subtype.ext (show (x : Ω) = y from congrArg (fun z : M => (z : Ω)) h))

end AdjoinUnionIntegral
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace AdjoinUnionIntegral
variable {Ω : Type u} [Field Ω]

set_option maxHeartbeats 600000 in
theorem trdeg_adjoin_union_eq_and_essFiniteType {κ : Subfield Ω} (l : IntermediateField κ Ω) {a : Ω} (ha : IsIntegral l a) :
    Algebra.trdeg κ (IntermediateField.adjoin κ ((l : Set Ω) ∪ {a})) = Algebra.trdeg κ l ∧
    (Algebra.EssFiniteType κ l → Algebra.EssFiniteType κ (IntermediateField.adjoin κ ((l : Set Ω) ∪ {a}))) := by
  let L := IntermediateField.adjoin κ ((l : Set Ω) ∪ {a})
  let M := IntermediateField.adjoin l {a}
  have hlL : ∀ x ∈ l, x ∈ L := fun x hx => IntermediateField.subset_adjoin κ _ (Set.mem_union_left _ hx)
  let ι : l →+* L :=
    { toFun := fun x => ⟨x.1, hlL x.1 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let _ : Algebra l L := ι.toAlgebra
  have : IsScalarTower κ l L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower l L Ω := .of_algebraMap_eq fun _ => rfl
  have hMa := IntermediateField.isAlgebraic_adjoin_simple ha
  have halg : Algebra.IsAlgebraic l L := by
    refine ⟨fun x => ?_⟩
    let xM : M := ⟨x.1, mem_adjoin_adjoin_of_mem_adjoin_union l a x.2⟩
    have hxM : IsAlgebraic l xM := hMa.isAlgebraic xM
    have h1 : IsAlgebraic l (x : Ω) := (IntermediateField.isAlgebraic_iff (x := xM)).1 hxM
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom l L Ω) Subtype.val_injective).1 h1
  refine ⟨?_, fun hE => ?_⟩
  · have : FaithfulSMul κ l := (faithfulSMul_iff_algebraMap_injective κ l).2 (algebraMap κ l).injective
    have : FaithfulSMul l L := (faithfulSMul_iff_algebraMap_injective l L).2 (algebraMap l L).injective
    rw [← trdeg_add_eq κ l (A := L), trdeg_eq_zero (R := l) (A := L), add_zero]
  · let φl : L →ₐ[l] M :=
      { toFun := fun x => ⟨x.1, mem_adjoin_adjoin_of_mem_adjoin_union l a x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
        map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    have : Module.Finite l M := IntermediateField.adjoin.finiteDimensional ha
    have : Module.Finite l L := Module.Finite.of_injective φl.toLinearMap
      (fun x y h => Subtype.ext (show (x : Ω) = y from congrArg (fun z : M => (z : Ω)) h))
    exact Algebra.EssFiniteType.comp κ l L

end AdjoinUnionIntegral
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

theorem chartParameter_ne_zero (p : ℕ) [Fact p.Prime] : ChartParameterNeZero.{u} p := by
  intro Ω _ _ w κ l S i h0
  obtain ⟨hreg, -, -, -, -, hspan, hdim⟩ := S.regm
  have hy : S.y i = 0 := by
    apply Subtype.ext; apply Subtype.ext; simpa using h0
  let z := Fin.append S.x S.y
  have hz0 : (0 : S.S) ∈ Set.range z := ⟨Fin.natAdd _ i, by simp [z, Fin.append_right, hy]⟩
  have hfin : (Set.range z \ {0}).Finite := (Set.finite_range z).diff
  have hsp : IsLocalRing.maximalIdeal S.S = Submodule.span S.S (Set.range z \ {0}) := by
    rw [← hspan]
    show Submodule.span S.S (Set.range z) = _
    conv_rhs => rw [← Submodule.span_insert_zero]
    rw [Set.insert_diff_singleton, Set.insert_eq_of_mem hz0]
  have hc1 : (Set.range z).ncard ≤ Desingularization.rationalRank (Desingularization.restrict w l) + S.c := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
  have hc2 : (Set.range z \ {0}).ncard + 1 = (Set.range z).ncard :=
    Set.ncard_diff_singleton_add_one hz0 (Set.finite_range z)
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := S.S) hfin
  rw [← hsp] at h1
  have h2 := ringKrullDim_le_spanFinrank_maximalIdeal S.S
  rw [hdim] at h2
  have h3 : Desingularization.rationalRank (Desingularization.restrict w l) + S.c ≤ (IsLocalRing.maximalIdeal S.S).spanFinrank := by exact_mod_cast h2
  omega

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
variable {p : ℕ} [Fact p.Prime]

theorem preparedSuccessor_of_existsChartOverAlgebraWithMonomials (hF : AdjoinRootFieldHasStateInvariants.{u} p) (hN : ExistsChartOverAlgebraWithMonomials.{u} p) : PreparedSuccessor.{u} p := by
  classical
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hKF σ rc hpos hStepHyp
  have hFF := hF Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hKF σ rc hStepHyp
  set L := adjoinRootField p σ rc.a with hLdef
  have hlL : (σ.l : Set Ω) ⊆ (L : Set Ω) := fun x hx =>
    IntermediateField.subset_adjoin σ.κ _ (Set.mem_union_left _ hx)
  have haL : rc.a ∈ L := IntermediateField.subset_adjoin σ.κ _ (Set.mem_union_right _ rfl)
  have hfne : rc.f ≠ 0 := fun h => hStepHyp.2.2.2.2.2.2.2.2.1 (by rw [h]; simp)
  have hint : IsIntegral σ.l rc.a := AdjoinUnionIntegral.isIntegral_of_eval_eq_zero σ.l rc.f hfne (fun i => by
    obtain ⟨s, -, hs⟩ := Subalgebra.mem_map.1 (hStepHyp.2.2.2.2.2.1 i); rw [← hs]; exact s.2) hStepHyp.2.2.2.2.2.2.2.1
  have htw := AdjoinUnionIntegral.trdeg_adjoin_union_eq_and_essFiniteType σ.l hint
  have htw1 : Algebra.trdeg σ.κ L = Algebra.trdeg σ.κ σ.l := htw.1
  have htr : Algebra.trdeg σ.κ L = n := by
    have h := σ.trdeg
    rw [htw1]
    have hlt : Algebra.trdeg σ.κ σ.l < Cardinal.aleph0 :=
      lt_of_le_of_lt le_self_add (by rw [h]; exact Cardinal.natCast_lt_aleph0)
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
    rw [hm] at h ⊢
    have : m + 1 = n + 1 := by exact_mod_cast h
    exact_mod_cast (by omega : m = n)
  have hvff : Desingularization.IsRankOneFunctionFieldValuation σ.κ (Desingularization.restrict w L) := by
    refine ⟨htw.2 σ.vff.1, fun c hc => σ.vff.2.1 c hc, ?_⟩
    obtain ⟨x, hx⟩ := σ.vff.2.2
    exact ⟨⟨x.1, hlL x.2⟩, hx⟩
  have hMonomialChartUniformization : Desingularization.MonomialChartUniformization σ.κ (Desingularization.restrict w L) := hE σ.κ σ.ffin (↥L) (Desingularization.restrict w L) hvff hFF.1 htr
  have hRef : RefinesMonomially p w σ.ch rc.Sp := hStepHyp.2.1
  have hSSp : (σ.ch.ambientSubring : Set Ω) ⊆ rc.Sp.ambientSubring := by
    intro g hg
    obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hg
    exact Subalgebra.mem_map.2 ⟨s, hRef.1.1 hs, rfl⟩
  obtain ⟨C, hDen, hAC, hMono, hSpC, haC, hDen'⟩ : ∃ C : CoordinateChart p w σ.κ L,
      BaseLeMonomialFractionRing p w (((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∪ {rc.a}) C ∧ True ∧
      ((∀ i, IsMonomialInChart p w C (rc.Sp.boundary p w i)) ∧ (∀ i, IsMonomialInChart p w C ((rc.Sp.y i : rc.Sp.S) : Ω)) ∧
        IsMonomialInChart p w C rc.a ∧
        (∀ i, 2 ≤ i → (hasseDeriv i rc.f).eval rc.a ≠ 0 → IsMonomialInChart p w C ((hasseDeriv i rc.f).eval rc.a)) ∧
        IsMonomialInChart p w C ((derivative rc.f).eval rc.a)) ∧
      (rc.Sp.ambientSubring : Set Ω) ⊆ C.ambientSubring ∧ rc.a ∈ C.ambientSubring ∧ True
    := by
    have hBS : ∀ b ∈ rc.Sp.B, b ∈ rc.Sp.S := fun b hb =>
      (rc.Sp.loc b).2 ⟨b, hb, 1, rc.Sp.B.one_mem, map_one _, (div_one _).symm⟩
    have hSpl : ∀ g ∈ rc.Sp.ambientSubring, g ∈ σ.l := by
      intro g hg
      obtain ⟨s, -, rfl⟩ := Subalgebra.mem_map.1 hg
      exact s.2
    have hw1 : ∀ g ∈ rc.Sp.ambientSubring, w g ≤ 1 := fun g hg => AdjoinUnionIntegral.valuation_le_one_of_mem_ambientSubring rc.Sp hg
    have hBmSp : ∀ x ∈ rc.Sp.B.map σ.l.val, x ∈ rc.Sp.ambientSubring := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 hx
      exact Subalgebra.mem_map.2 ⟨b, hBS b hb, rfl⟩
    have hal1 : w rc.a ≤ 1 := by
      have h1 : infDist w σ.U σ.l ≤ w σ.U := by
        have := ciInf_le (OrderBot.bddBelow (Set.range fun c : (σ.l : Set Ω) => w (σ.U - c))) (⟨0, σ.l.zero_mem⟩ : (σ.l : Set Ω))
        simpa [infDist] using this
      have h2 : infDist w σ.U σ.l ^ p ^ rc.j ≤ 1 := pow_le_one₀ zero_le (h1.trans σ.hU.le)
      have h3 : w (σ.U ^ p ^ rc.j) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le σ.hU.le
      have h4 := w.map_sub (σ.U ^ p ^ rc.j) (σ.U ^ p ^ rc.j - rc.a)
      rw [sub_sub_cancel] at h4
      exact h4.trans (max_le h3 (hStepHyp.2.2.2.2.1.le.trans h2))
    have ha0 : rc.a ≠ 0 := fun h => hStepHyp.2.2.2.1 (h ▸ σ.l.zero_mem)
    let A : Subalgebra σ.κ Ω := Algebra.adjoin σ.κ (((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∪ {rc.a})
    have hBmA : ∀ x ∈ rc.Sp.B.map σ.l.val, x ∈ A := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have haA : rc.a ∈ A := Algebra.subset_adjoin (Or.inr rfl)
    have hAle : ∀ x ∈ A, x ∈ L ∧ w x ≤ 1 := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with hx | hx
        · exact ⟨hlL (hSpl _ (hBmSp x hx)), hw1 _ (hBmSp x hx)⟩
        · rw [Set.mem_singleton_iff.1 hx]; exact ⟨haL, hal1⟩
      | algebraMap r =>
        refine ⟨L.algebraMap_mem r, ?_⟩
        by_cases hr : (r : Ω) = 0
        · show w (r : Ω) ≤ 1
          rw [hr, map_zero]; exact zero_le
        · show w (r : Ω) ≤ 1
          rw [σ.triv r hr]
      | add x y _ _ hx hy => exact ⟨L.add_mem hx.1 hy.1, (w.map_add x y).trans (max_le hx.2 hy.2)⟩
      | mul x y _ _ hx hy => exact ⟨L.mul_mem hx.1 hy.1, by rw [map_mul]; exact mul_le_one' hx.2 hy.2⟩
    have hAfg : A.FG := by
      obtain ⟨t, ht⟩ := rc.Sp.fg.map σ.l.val
      have : A = Algebra.adjoin σ.κ ((insert rc.a t : Finset Ω) : Set Ω) := by
        apply le_antisymm
        · apply Algebra.adjoin_le
          rintro x (hx | hx)
          · rw [← ht] at hx
            exact Algebra.adjoin_mono (by intro y hy; simp [hy]) hx
          · rw [Set.mem_singleton_iff.1 hx]; exact Algebra.subset_adjoin (by simp)
        · apply Algebra.adjoin_le
          intro x hx
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
          rcases hx with rfl | hx
          · exact haA
          · exact hBmA x (ht ▸ Algebra.subset_adjoin hx)
      rw [this]; exact Subalgebra.fg_adjoin_finset _
    have hSfrac : ∀ s : rc.Sp.S, ∃ g ∈ A, ∃ h ∈ A, h ≠ 0 ∧ ((s : σ.l) : Ω) = g / h := by
      intro s
      obtain ⟨g, hg, h, hh, hw, he⟩ := (rc.Sp.loc s).1 s.2
      refine ⟨g, hBmA _ (Subalgebra.mem_map.2 ⟨g, hg, rfl⟩), h, hBmA _ (Subalgebra.mem_map.2 ⟨h, hh, rfl⟩), ?_, ?_⟩
      · intro h0
        have : Desingularization.restrict w σ.l h = 0 := by
          show w (h : Ω) = 0
          rw [h0, map_zero]
        rw [this] at hw; exact zero_ne_one hw
      · rw [he]; push_cast; rfl
    have hkey : ∀ z ∈ Algebra.adjoin σ.κ ((σ.l : Set Ω) ∪ {rc.a}), ∃ x ∈ A, ∃ y ∈ A, y ≠ 0 ∧ z = x / y := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        rcases hz with hz | hz
        · obtain ⟨_, -, hfr, -⟩ := rc.Sp.regm
          obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := rc.Sp.S) (⟨z, hz⟩ : σ.l)
          obtain ⟨g1, hg1, h1, hh1, hh10, he1⟩ := hSfrac x
          obtain ⟨g2, hg2, h2, hh2, hh20, he2⟩ := hSfrac y
          have hy0 : ((y : σ.l) : Ω) ≠ 0 := by
            intro h0
            exact nonZeroDivisors.ne_zero hy (Subtype.ext (Subtype.ext h0))
          have hg20 : g2 ≠ 0 := by
            intro h0; rw [he2, h0, zero_div] at hy0; exact hy0 rfl
          refine ⟨g1 * h2, A.mul_mem hg1 hh2, h1 * g2, A.mul_mem hh1 hg2, mul_ne_zero hh10 hg20, ?_⟩
          have hz' : z = ((x : σ.l) : Ω) / ((y : σ.l) : Ω) := by
            have := congrArg (fun t : σ.l => (t : Ω)) hxy
            simp only at this
            rw [← this]; push_cast; rfl
          rw [hz', he1, he2, div_div_div_eq]
        · rw [Set.mem_singleton_iff.1 hz]
          exact ⟨rc.a, haA, 1, A.one_mem, one_ne_zero, (div_one _).symm⟩
      | algebraMap r => exact ⟨_, A.algebraMap_mem r, 1, A.one_mem, one_ne_zero, (div_one _).symm⟩
      | add x y _ _ hx hy =>
        obtain ⟨x1, hx1, y1, hy1, hy10, rfl⟩ := hx
        obtain ⟨x2, hx2, y2, hy2, hy20, rfl⟩ := hy
        exact ⟨x1 * y2 + y1 * x2, A.add_mem (A.mul_mem hx1 hy2) (A.mul_mem hy1 hx2), y1 * y2, A.mul_mem hy1 hy2,
          mul_ne_zero hy10 hy20, div_add_div _ _ hy10 hy20⟩
      | mul x y _ _ hx hy =>
        obtain ⟨x1, hx1, y1, hy1, hy10, rfl⟩ := hx
        obtain ⟨x2, hx2, y2, hy2, hy20, rfl⟩ := hy
        exact ⟨x1 * x2, A.mul_mem hx1 hx2, y1 * y2, A.mul_mem hy1 hy2, mul_ne_zero hy10 hy20, div_mul_div_comm _ _ _ _⟩
    have hfrac : ∀ f ∈ L, ∃ x ∈ A, ∃ y ∈ A, f = x / y := by
      intro f hf
      obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
      obtain ⟨x1, hx1, y1, hy1, -, rfl⟩ := hkey r hr
      obtain ⟨x2, hx2, y2, hy2, -, rfl⟩ := hkey s hs
      exact ⟨x1 * y2, A.mul_mem hx1 hy2, y1 * x2, A.mul_mem hy1 hx2, div_div_div_eq _ _ _ _⟩
    let Ψs : Finset Ω := (Finset.univ.image (fun i => rc.Sp.boundary p w i)) ∪
      (Finset.univ.image (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) ∪ {rc.a} ∪
      (((Finset.range (rc.f.natDegree + 1)).filter (fun i => (hasseDeriv i rc.f).eval rc.a ≠ 0)).image
        (fun i => (hasseDeriv i rc.f).eval rc.a)) ∪ {(derivative rc.f).eval rc.a}
    have hfL : ∀ i, rc.f.coeff i ∈ L := fun i => hlL (hSpl _ (hStepHyp.2.2.2.2.2.1 i))
    have hΨs : ∀ g ∈ Ψs, g ∈ L ∧ g ≠ 0 := by
      intro g hg
      simp only [Ψs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_range] at hg
      rcases hg with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl) | ⟨i, ⟨-, hi⟩, rfl⟩) | rfl
      · refine ⟨hlL ((rc.Sp.x i : rc.Sp.S) : σ.l).2, ?_⟩
        have := rc.Sp.chart.2.1.1 i
        intro h0; exact this (Subtype.ext h0)
      · exact ⟨hlL ((rc.Sp.y i : rc.Sp.S) : σ.l).2, chartParameter_ne_zero p Ω w σ.κ σ.l rc.Sp i⟩
      · exact ⟨haL, ha0⟩
      · refine ⟨AdjoinUnionIntegral.eval_mem_of_coeff_mem L.toSubalgebra.toSubring _ (fun k => ?_) haL, hi⟩
        rw [hasseDeriv_coeff]
        exact L.toSubalgebra.toSubring.mul_mem (natCast_mem _ _) (hfL _)
      · refine ⟨AdjoinUnionIntegral.eval_mem_of_coeff_mem L.toSubalgebra.toSubring _ (fun k => ?_) haL, hStepHyp.2.2.2.2.2.2.2.2.1⟩
        rw [coeff_derivative]
        exact L.toSubalgebra.toSubring.mul_mem (hfL _) (L.toSubalgebra.toSubring.add_mem (natCast_mem _ _) (one_mem _))
    obtain ⟨C, hDen0, hAC, hMC⟩ := hN Ω w σ.κ L σ.ffin hvff hFF.1 hMonomialChartUniformization A Ψs hAfg hAle hfrac hΨs
    have hcl : Subring.closure (A : Set Ω) =
        Subring.closure (((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∪ {rc.a}) := by
      rw [show (A : Set Ω) = (A.toSubring : Set Ω) from rfl, Subring.closure_eq, Algebra.adjoin_eq_ring_closure]
      apply le_antisymm
      · refine Subring.closure_le.2 (Set.union_subset ?_ Subring.subset_closure)
        rintro x ⟨r, rfl⟩
        exact Subring.subset_closure (Or.inl ((rc.Sp.B.map σ.l.val).algebraMap_mem r))
      · exact Subring.closure_mono Set.subset_union_right
    refine ⟨C, ?_, trivial, ⟨fun i => hMC _ (by simp [Ψs]), fun i => hMC _ (by simp [Ψs]), hMC _ (by simp [Ψs]),
      fun i hi2 hi => hMC _ ?_, hMC _ (by simp [Ψs])⟩, ?_, hAC _ haA, trivial⟩
    · obtain ⟨s, b, hs, hb, hbm, hB⟩ := hDen0
      refine ⟨s, b, fun x hx => by rw [← hcl]; exact hs x hx, by rw [← hcl]; exact hb, hbm, ?_⟩
      rw [Subring.closure_union] at hB ⊢
      rwa [hcl] at hB
    · have hin : i < rc.f.natDegree + 1 := by
        by_contra hc'
        exact hi (by rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega), eval_zero])
      simp only [Ψs, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact Or.inl (Or.inr ⟨i, ⟨hin, hi⟩, rfl⟩)
    · intro g hg
      obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hg
      obtain ⟨g1, hg1, h1, hh1, hw, he⟩ := (rc.Sp.loc s).1 hs
      have : σ.l.val s = ((g1 : σ.l) : Ω) / ((h1 : σ.l) : Ω) := by
        show (s : Ω) = _
        rw [he]; push_cast; rfl
      rw [this]
      exact AdjoinUnionIntegral.div_mem_ambientSubring_of_valuation_eq_one C (hAC _ (hBmA _ (Subalgebra.mem_map.2 ⟨g1, hg1, rfl⟩)))
        (hAC _ (hBmA _ (Subalgebra.mem_map.2 ⟨h1, hh1, rfl⟩))) hw
  have hUL : σ.l ⊔ σ.κ⟮σ.U⟯ ≤ L ⊔ σ.κ⟮σ.U⟯ := sup_le_sup_right (fun x hx => hlL hx) _
  let σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ :=
    { κ := σ.κ, ι := σ.ι, ρ := σ.ρ, hρ := σ.hρ, hι := σ.hι, triv := σ.triv, ffin := σ.ffin, l := L,
      vff := hvff, thick := hFF.1, trdeg := by rw [htw1]; exact σ.trdeg,
      inF := hFF.2.1, rr := hFF.2.2.1, dd := hFF.2.2.2.1,
      U := σ.U, Uin := σ.Uin,
      dense := fun x hx ε hε => by
        obtain ⟨b, hb, hb'⟩ := σ.dense x hx ε hε
        exact ⟨b, hUL hb, hb'⟩
      hU := σ.hU, ch := C, Ψ := σ.Ψ,
      hΨ := fun j => ClosedBallIdeal.adicCompletion_mono w (fun g hg => hSpC (hSSp hg)) (σ.hΨ j),
      hψ := σ.hψ,
      thickU := hFF.2.2.2.2.1, rrU := hFF.2.2.2.2.2.1, ddU := hFF.2.2.2.2.2.2,
      Utr := AdjoinUnionIntegral.transcendental_adjoin_union_of_isIntegral σ.l hint σ.Utr }
  have hdist : infDist w σ.U (L : Set Ω) = infDist w σ.U σ.l := hStepHyp.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨σ', ?_, ?_, ?_⟩
  · exact ⟨hStepHyp.1, hRef, rfl, hStepHyp.2.2.1, hStepHyp.2.2.2.1, hStepHyp.2.2.2.2.1, hStepHyp.2.2.2.2.2.1,
      hStepHyp.2.2.2.2.2.2.1, hStepHyp.2.2.2.2.2.2.2.1, hStepHyp.2.2.2.2.2.2.2.2.1, hStepHyp.2.2.2.2.2.2.2.2.2.1, rfl, rfl,
      hSpC, haC, hDen, hMono⟩
  · refine ⟨hStepHyp.2.2.1, haL, ?_, ?_, ?_⟩
    · show w (σ.U ^ p ^ rc.j - rc.a) < infDist w σ.U (L : Set Ω) ^ p ^ rc.j
      rw [hdist]; exact hStepHyp.2.2.2.2.1
    · intro j' hj' h1 b hb
      show infDist w σ.U (L : Set Ω) ^ p ^ j' ≤ _
      rw [hdist]; exact hStepHyp.2.2.2.2.2.2.2.2.2.2.2.1 j' hj' h1 b hb
    · show StableDiscsNear w (closureSubfield w (L : Set Ω)) σ.U (infDist w σ.U (L : Set Ω))
      rw [hdist]; exact hStepHyp.2.2.2.2.2.2.2.2.2.2.2.2
  · show potential w (L : Set Ω) σ.U σ.Ψ ≤ potential w (σ.l : Set Ω) σ.U σ.Ψ
    unfold potential
    refine iSup_le fun Z => iSup_le fun m => iSup_le fun h => ?_
    refine le_iSup_of_le Z (le_iSup_of_le m (le_iSup_of_le (fun z hz => ⟨⟨(h z hz).1.1, fun c hc =>
      (h z hz).1.2 c (hlL hc)⟩, (h z hz).2⟩) le_rfl))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
