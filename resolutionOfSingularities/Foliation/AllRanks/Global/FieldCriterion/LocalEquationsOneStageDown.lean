import Foliation.AllRanks.Global.FieldCriterion.TowerClaimStep

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem fin_append_rel {α β : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) (u' : Fin m → β) (v' : Fin n → β)
    (P : α → β → Prop) (hu : ∀ b, P (u b) (u' b)) (hv : ∀ j, P (v j) (v' j)) :
    ∀ a, P (Fin.append u v a) (Fin.append u' v' a) := by
  intro a
  refine Fin.addCases (fun b => ?_) (fun j => ?_) a
  · rw [Fin.append_left, Fin.append_left]; exact hu b
  · rw [Fin.append_right, Fin.append_right]; exact hv j

section Sp

variable {L : Type u} [Field L] [Algebra k L]

theorem spanIn_spanIn_of_le {R₀ S' : Subalgebra k L} (h : R₀ ≤ S') (T : Set L) :
    spanIn S' (spanIn R₀ T) = spanIn S' T := by
  have e : Submodule.span S' ((Submodule.span R₀ T : Submodule R₀ L) : Set L) = Submodule.span S' T := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span S' T)
        (fun t ht => Submodule.subset_span ht) (Submodule.zero_mem _)
        (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) (fun r x _ hx => ?_) hx
      have hr : r • x = (⟨(r : L), h r.2⟩ : S') • x := rfl
      rw [hr]; exact Submodule.smul_mem _ _ hx
    · exact Submodule.span_mono Submodule.subset_span
  unfold spanIn
  rw [e]

theorem spanIn_eq_singleton_of_mem {Y1 S' : Subalgebra k L} (h : Y1 ≤ S') {J : Set L} {g : L} (hJ : J ⊆ spanIn Y1 {g})
    (hg : g ∈ J) : spanIn S' J = spanIn S' {g} := by
  apply le_antisymm
  · intro x hx
    have hsub : J ⊆ spanIn S' {g} := by
      intro z hz
      rw [← spanIn_spanIn_of_le h {g}]
      exact Submodule.subset_span (hJ hz)
    exact (Submodule.span_le.2 hsub) hx
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 hg)

theorem exists_generator_of_mem_nbl {W : Model k L} {J : IdealSheaf k L} {R' : Subalgebra k L} (hR' : R' ∈ normalizedBlowup W J) :
    ∃ R ∈ W, ∃ g ∈ J R, g ≠ 0 ∧ J R ⊆ spanIn R' {g} ∧ Dominates R' R := by
  obtain ⟨R, hR, g, hg, hg0, A, rfl, ⟨p, hp, rfl⟩, hdom⟩ := hR'
  refine ⟨R, hR, g, hg, hg0, ?_, hdom⟩
  intro f hf
  have h1 : f / g ∈ Algebra.adjoin k ((R : Set L) ∪ (fun f => f / g) '' J R) :=
    Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)
  have h2 : f / g ∈ normalization (Algebra.adjoin k ((R : Set L) ∪ (fun f => f / g) '' J R)) := by
    apply Algebra.subset_adjoin
    exact isIntegral_algebraMap (R := Algebra.adjoin k ((R : Set L) ∪ (fun f => f / g) '' J R)) (A := L)
      (x := ⟨f / g, h1⟩)
  have h3 := InvariantIdeals.self_le_localizationAt _ p h2
  show f ∈ ((Submodule.span _ ({g} : Set L)) : Set L)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨⟨f / g, h3⟩, ?_⟩
  show f / g * g = f
  field_simp

end Sp

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem exists_dominated_in_resolutionSequence {S : Stages.ResolutionSequence k E K} {n : ℕ} (hnbl : ∀ m < n, S.coarseSpace (m + 1) = normalizedBlowup (S.coarseSpace m) (S.coarseIdeal m))
    {y : Subalgebra k K} (hy : y ∈ S.coarseSpace n) : ∀ j ≤ n, ∃ R ∈ S.coarseSpace j, Dominates y R := by
  have key : ∀ d j, j + d = n → ∃ R ∈ S.coarseSpace j, Dominates y R := by
    intro d
    induction d with
    | zero => intro j hj; subst hj; exact ⟨y, hy, le_rfl, subset_rfl⟩
    | succ d ih =>
      intro j hj
      obtain ⟨R, hR, hd⟩ := ih (j + 1) (by omega)
      rw [hnbl j (by omega)] at hR
      obtain ⟨R', hR', hd'⟩ := exists_dominated_of_mem_nbl' hR
      exact ⟨R', hR', LocalGoodness.dominates_trans hd hd'⟩
  intro j hj
  exact key (n - j) j (by omega)

theorem localEquationsDescend : LocalEquationsDescend K F X π := by
  intro hS ff V Yq Laq CS hL hCP hKC S hR i hi y hy y' hy' hdom hh' hhh'
  have h0 : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hRp := hR.2.2.2.2.1
  have hvar : ∀ j ≤ S.length, ∃ W, IsNormalVariety W ∧ S.coarseSpace j ⊆ W := fun j hj => by
    obtain ⟨W, hWm, hWo⟩ := (hRp.1 j hj).1
    exact ⟨W, isNormalVariety_of_isNormalizedBlowupModel' hCP.2.1 hWm, hWo.1⟩
  have hnbl : ∀ m < i, S.coarseSpace (m + 1) = normalizedBlowup (S.coarseSpace m) (S.coarseIdeal m) := fun m hm => (hRp.2 m (by omega)).2.2.1
  have hyLoc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra y := by
    obtain ⟨W, hW, hYW⟩ := hvar i (by omega); exact isLocalSubalgebra_of_mem_variety hW (hYW hy.1)
  have hy'Loc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra y' := by
    obtain ⟨W, hW, hYW⟩ := hvar (i + 1) (by omega); exact isLocalSubalgebra_of_mem_variety hW (hYW hy'.1)
  have below := exists_dominated_in_resolutionSequence K hnbl hy.1
  obtain ⟨R₀, hR₀, hdR₀⟩ := below 0 (Nat.zero_le _)
  rw [hR.1] at hR₀
  have hCart : ∀ b, ∃ g : K, g ≠ 0 ∧ Laq.divisor b R₀ = spanIn R₀ {g} := fun b => by
    obtain ⟨A, -, hRA, -, g, hg0, hg⟩ := (hL.2 b).1 R₀ hR₀
    exact ⟨g, hg0, hg R₀ hRA⟩
  choose gL hgL0 hgL using hCart
  have hX : ∀ j : Fin i, ∃ (R : Subalgebra k K) (g : K), R ∈ S.coarseSpace j ∧ Dominates y R ∧ g ∈ S.coarseIdeal j R ∧ g ≠ 0 ∧
      ∃ Y1 : Subalgebra k K, Y1 ≤ y ∧ S.coarseIdeal j R ⊆ spanIn Y1 {g} := by
    intro j
    obtain ⟨R1, hR1, hdR1⟩ := below (j + 1) (by omega)
    rw [hnbl j j.2] at hR1
    obtain ⟨R, hR, g, hg, hg0, hsub, hdom1⟩ := exists_generator_of_mem_nbl hR1
    exact ⟨R, g, hR, LocalGoodness.dominates_trans hdR1 hdom1, hg, hg0, R1, hdR1.1, hsub⟩
  choose RX gX hRX hdRX hgX hgX0 Y1 hY1y hsubX using hX
  obtain ⟨W₀, hW₀, hYqW⟩ := hvar 0 (Nat.zero_le _)
  rw [hR.1] at hYqW
  have key : ∀ S' : Subalgebra k K, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S' → Dominates S' y →
      ∀ a, (extendedListUpTo Yq Laq S i).divisor a S' = spanIn S' {(Fin.append gL gX : Fin (Laq.length + i) → K) a} := by
    intro S' hS' hdS'
    refine fin_append_rel (Laq.pullback Yq).divisor (exceptionalListUpTo S i).divisor gL gX (fun D g => D S' = spanIn S' {g}) ?_ ?_
    · intro b
      show pullback Yq (Laq.divisor b) S' = spanIn S' {gL b}
      rw [pull_eq_of_dominates hW₀ hYqW (Laq.divisor b) hS' hR₀ (LocalGoodness.dominates_trans hdS' hdR₀), hgL b,
        spanIn_spanIn_of_le (LocalGoodness.dominates_trans hdS' hdR₀).1]
    · intro j
      show pullback (S.coarseSpace j) (S.coarseIdeal j) S' = spanIn S' {gX j}
      obtain ⟨Wj, hWj, hYjW⟩ := hvar j (by have hj : (j : ℕ) < i := j.2; omega)
      rw [pull_eq_of_dominates hWj hYjW (S.coarseIdeal j) hS' (hRX j) (LocalGoodness.dominates_trans hdS' (hdRX j))]
      exact spanIn_eq_singleton_of_mem ((hY1y j).trans hdS'.1) (hsubX j) (hgX j)
  have hne : ∀ a : Fin (Laq.length + i), (Fin.append gL gX : Fin (Laq.length + i) → K) a ≠ 0 :=
    fin_append_rel gL gX gL gX (fun _ g => g ≠ 0) (fun b => hgL0 b) (fun j => hgX0 j)
  refine ⟨Fin.append gL gX, fun a => ⟨hne a, key y hyLoc ⟨le_rfl, subset_rfl⟩ a⟩, fun a => ?_⟩
  have h1 := (hhh' (Fin.castSucc a : Fin (extendedListUpTo Yq Laq S (i + 1)).length)).2
  have hD : (extendedListUpTo Yq Laq S (i + 1)).divisor (Fin.castSucc a : Fin (extendedListUpTo Yq Laq S (i + 1)).length) =
      (extendedListUpTo Yq Laq S i).divisor a :=
    fin_append_castSucc (Laq.pullback Yq).divisor (exceptionalListUpTo S (i + 1)).divisor a
  rw [hD, key y' hy'Loc hdom a] at h1
  exact h1

theorem chartFieldKummerForm_of_rootsOfUnits_stepInputs (hLF : LocalFieldComparisonAtClosedPoint K X π) (hAdj : UnitRootsInCompatibleNbhd K X π) (h1 : RootChartOverPreviousStage K F X π)
    (h3 : CompatibleNbhdTransport K X π) (h4 : NewRootInCompatibleField K F X π) : ChartFieldKummerForm K F X π :=
  chartFieldKummerForm_of_all_stepInputs K F X π hLF hAdj h1 h3 h4 (localEquationsDescend K F X π)

end Foliation.AllRanks.Global.FieldCriterion
