import Foliation.AllRanks.Global.JoinOfModels.PrincipalSumNearPoint

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section gen
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem cartierQuotient_eq_span_pow_of_le {W : Model k K} (hW : IsNormalVariety W) {X d n : IdealSheaf k K} (N : ℕ) {R R₀ : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hRl : IsLocalSubalgebra R) (hdm : Dominates R R₀) {x s : K} (hx0 : x ≠ 0) (hs0 : s ≠ 0)
    (hx : pullback W X R = spanIn R {x}) (hs : pullback W d R = spanIn R {s})
    (hle : pullback W (addIdeal (mulIdeal (powIdeal X N) d) n) R ⊆ pullback W (mulIdeal (powIdeal X N) d) R) :
    cartierQuotient W (addIdeal (mulIdeal (powIdeal X N) d) n) d R = spanIn R {x ^ N} := by
  have e1 : pullback W (mulIdeal (powIdeal X N) d) R = spanIn R {x ^ N * s} := by
    rw [((ChartProperties.idealSheafAxioms k).pull_ops hW hRl ⟨R₀, hR₀, hdm⟩).1]
    refine FrameOfVariety.mulIdeal_eq_spanIn_mul ?_ hs
    rw [((ChartProperties.idealSheafAxioms k).pull_ops (I := X) (J := X) hW hRl ⟨R₀, hR₀, hdm⟩).2.2 N]
    exact IdealExtension.powIdeal_eq_spanIn_pow hx N
  have hge : pullback W (mulIdeal (powIdeal X N) d) R ⊆ pullback W (addIdeal (mulIdeal (powIdeal X N) d) n) R := by
    rw [((ChartProperties.idealSheafAxioms k).pull_ops (I := mulIdeal (powIdeal X N) d) (J := n) hW hRl ⟨R₀, hR₀, hdm⟩).2.1]
    intro z hz
    exact Submodule.subset_span (Set.mem_union_left _ hz)
  have e2 : pullback W (addIdeal (mulIdeal (powIdeal X N) d) n) R = spanIn R {x ^ N * s} := by
    rw [← e1]; exact le_antisymm hle hge
  rw [cartierQuotient_apply_eq_span_div (mul_ne_zero (pow_ne_zero _ hx0) hs0) hs0 e2 hs, mul_div_cancel_right₀ _ hs0]

end gen

section eqs
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def overlapEquationsA {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) (j : K) (h : Fin G.listA.length → K)
    (hb : Fin G.listB.length → K) (hJ : K) : Fin (G.gluedList ch).length → K :=
  Fin.append (Fin.append (fun i => (j ^ ch.closureExponent * h i) ^ ch.gluingExponent) hb) ![j ^ ch.gluingExponent, hJ]

theorem prod_overlapEquationsA_pow_lowerExponents {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) {j : K} (hj0 : j ≠ 0)
    (h : Fin G.listA.length → K) (hb : Fin G.listB.length → K) (hJ : K) (i : Fin G.listA.length) :
    ∏ b : Fin (G.listA.length + G.listB.length + 2), overlapEquationsA G ch j h hb hJ b ^ lowerExponents G ch i b = h i ^ ch.gluingExponent := by
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [overlapEquationsA, lowerExponents, Fin.append_left, Fin.append_right, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, zpow_zero, Finset.prod_const_one, mul_one]
  rw [Finset.prod_eq_single i (fun x _ hx => by rw [if_neg hx, zpow_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), if_pos rfl, zpow_one, zpow_neg, zpow_natCast]
  have hjn : j ^ ch.gluingExponent ≠ 0 := pow_ne_zero _ hj0
  field_simp
  ring

def overlapEquationsB {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) (j : K) (h : Fin G.listB.length → K)
    (ha : Fin G.listA.length → K) (hJ : K) : Fin (G.gluedList ch).length → K :=
  Fin.append (Fin.append ha (fun i => (j ^ ch.closureExponent * h i) ^ ch.gluingExponent)) ![hJ, j ^ ch.gluingExponent]

theorem prod_overlapEquationsB_pow_upperExponents {W : Model k K} {β : IdealSheaf k K} (G : ListedPiecesGluingData W β) (ch : GluingExponents) {j : K} (hj0 : j ≠ 0)
    (h : Fin G.listB.length → K) (ha : Fin G.listA.length → K) (hJ : K) (i : Fin G.listB.length) :
    ∏ b : Fin (G.listA.length + G.listB.length + 2), overlapEquationsB G ch j h ha hJ b ^ upperExponents G ch i b = h i ^ ch.gluingExponent := by
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [overlapEquationsB, upperExponents, Fin.append_left, Fin.append_right, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, zpow_zero, Finset.prod_const_one, one_mul]
  rw [Finset.prod_eq_single i (fun x _ hx => by rw [if_neg hx, zpow_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), if_pos rfl, zpow_one, zpow_neg, zpow_natCast]
  have hjn : j ^ ch.gluingExponent ≠ 0 := pow_ne_zero _ hj0
  field_simp
  ring

end eqs

section R7
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) in

def GluingIdealIsInvariant : Prop :=
  LocalGoodness.FoliationSetting K F X π → ∀ ff : LocalGoodness.FrameData K F X π, IsCoherentIdeal ff.model ff.β → ∀ G : ListedPiecesGluingData ff.model ff.β,
    G.IsValid → LocalGoodness.IsListedPiece ff G.pieceA G.listA.toDivList → LocalGoodness.IsListedPiece ff G.pieceB G.listB.toDivList →
    ∀ ch : GluingExponents, G.IsAdmissible ch →
      InvariantIdeals.IsInvariantIdeal K F (pullback X π) (G.pieceA ∩ G.pieceB) (pullback ff.model (G.gluingIdeal ch))

end R7

end

end Foliation.AllRanks.Global.JoinOfModels
