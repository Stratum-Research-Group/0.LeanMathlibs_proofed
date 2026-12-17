import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodIndependentOfBasis
import Foliation.AllRanks.Local.GoodLocus.IsotropyActionOnConormal

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]

theorem residue_eq_residue_of_sub_mem_maximalIdeal {x y : O} (h : x - y ∈ maximalIdeal O) : residue O x = residue O y := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact h

theorem residue_derivation_mul (Y : Derivation k O O) (d u : O) :
    residue O (Y (d * u)) = residue O d * residue O (Y u) + residue O u * residue O (Y d) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

def IsDualFamily (TT : Submodule O (Derivation k O O)) {a : ℕ} (Y : Fin a → Derivation k O O) (u : Fin a → O) : Prop :=
  (∀ i, Y i ∈ TT) ∧ (∀ i, u i ∈ maximalIdeal O) ∧ ∀ i j, residue O (Y i (u j)) = if i = j then 1 else 0

def SpansMaximalIdealModCc (TT : Submodule O (Derivation k O O)) {a : ℕ} (u : Fin a → O) : Prop :=
  ∀ g ∈ maximalIdeal O, ∃ d : Fin a → O, IsInvariantCotangentElt TT (g - ∑ i, d i * u i)

theorem residue_dualFamily_apply_sum {TT : Submodule O (Derivation k O O)} {a : ℕ} {Y : Fin a → Derivation k O O} {u : Fin a → O}
    (h : IsDualFamily TT Y u) (d : Fin a → O) (i : Fin a) :
    residue O (Y i (∑ j, d j * u j)) = residue O (d i) := by
  rw [map_sum, map_sum]
  have hu : ∀ j, residue O (u j) = 0 := fun j => (residue_eq_zero_iff _).2 (h.2.1 j)
  simp_rw [residue_derivation_mul, hu, h.2.2, zero_mul, add_zero, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq]

theorem dualFamily_card_le_finrank_cotangentSpace [IsNoetherianRing O] {TT : Submodule O (Derivation k O O)} {a : ℕ}
    {Y : Fin a → Derivation k O O} {u : Fin a → O} (h : IsDualFamily TT Y u) :
    a ≤ Module.finrank (ResidueField O) (CotangentSpace O) := by
  let v : Fin a → CotangentSpace O := fun j => (maximalIdeal O).toCotangent ⟨u j, h.2.1 j⟩
  have hli : LinearIndependent (ResidueField O) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose d hd using fun j => residue_surjective (R := O) (c j)
    have hc' : ∑ j, c j • v j = (maximalIdeal O).toCotangent
        ⟨∑ j, d j * u j, Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h.2.1 j)⟩ := by
      have : (⟨∑ j, d j * u j, Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h.2.1 j)⟩ : maximalIdeal O)
          = ∑ j, d j • (⟨u j, h.2.1 j⟩ : maximalIdeal O) := by
        ext; simp [smul_eq_mul]
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← hd j]
      have e := algebraMap_smul (ResidueField O) (d j) (v j)
      rw [ResidueField.algebraMap_eq] at e
      exact e
    rw [hc', Ideal.toCotangent_eq_zero] at hc
    have hm := derivation_mem_maximalIdeal_of_mem_sq (Y i) hc
    have := residue_dualFamily_apply_sum h d i
    rw [(residue_eq_zero_iff _).2 hm] at this
    rw [← hd i, ← this]
  simpa using hli.fintype_card_le_finrank

theorem exists_dualFamily_succ_of_not_spans {TT : Submodule O (Derivation k O O)} {a : ℕ} {Y : Fin a → Derivation k O O} {u : Fin a → O}
    (h : IsDualFamily TT Y u) (hc : ¬ SpansMaximalIdealModCc TT u) :
    ∃ (Y' : Fin (a + 1) → Derivation k O O) (u' : Fin (a + 1) → O), IsDualFamily TT Y' u' := by
  simp only [SpansMaximalIdealModCc, not_forall, exists_prop] at hc
  obtain ⟨g, hg, hgd⟩ := hc
  set g' := g - ∑ i, Y i g * u i with hg'
  have hg'm : g' ∈ maximalIdeal O :=
    sub_mem hg (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (h.2.1 i))
  obtain ⟨W, hW, hWg⟩ : ∃ W ∈ TT, W g' ∉ maximalIdeal O := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact hgd ⟨fun i => Y i g, hg'm, hcon⟩
  have hu0 : ∀ j, residue O (u j) = 0 := fun j => (residue_eq_zero_iff _).2 (h.2.1 j)
  have hYg' : ∀ i, residue O (Y i g') = 0 := by
    intro i
    rw [hg', map_sub, map_sub, map_sum, map_sum]
    simp [residue_derivation_mul, hu0, h.2.2]
  set W' := W - ∑ i, W (u i) • Y i with hW'
  have hW'TT : W' ∈ TT := sub_mem hW (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h.1 i))
  have happ : ∀ x, W' x = W x - ∑ i, W (u i) * Y i x := fun x => by
    rw [hW', Derivation.sub_apply, derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
  have hW'u : ∀ j, residue O (W' (u j)) = 0 := by
    intro j
    rw [happ, map_sub, map_sum]
    simp [h.2.2]
  have hW'g : residue O (W' g') = residue O (W g') := by
    rw [happ, map_sub, map_sum]
    simp [hYg']
  have hunit : IsUnit (W' g') := by
    rw [← residue_ne_zero_iff_isUnit, hW'g, Ne, residue_eq_zero_iff]; exact hWg
  let w : O := ↑(hunit.unit⁻¹)
  have hw : w * W' g' = 1 := hunit.val_inv_mul
  refine ⟨Fin.snoc (α := fun _ => Derivation k O O) Y (w • W'), Fin.snoc (α := fun _ => O) u g', ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using Submodule.smul_mem _ w hW'TT
    · simpa using h.1 i
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hg'm
    · simpa using h.2.1 i
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last, Derivation.smul_apply, smul_eq_mul, hw, map_one, if_true]
    · simp [Derivation.smul_apply, hW'u, (Fin.castSucc_lt_last j).ne']
    · simp [hYg']
    · simpa using h.2.2 i j

theorem exists_dualFamily_spansMaximalIdealModCc [IsNoetherianRing O] (TT : Submodule O (Derivation k O O)) :
    ∃ (a : ℕ) (Y : Fin a → Derivation k O O) (u : Fin a → O), IsDualFamily TT Y u ∧ SpansMaximalIdealModCc TT u := by
  have key : ∀ (d a : ℕ) (Y : Fin a → Derivation k O O) (u : Fin a → O),
      Module.finrank (ResidueField O) (CotangentSpace O) < a + d → IsDualFamily TT Y u →
      ∃ (a' : ℕ) (Y' : Fin a' → Derivation k O O) (u' : Fin a' → O), IsDualFamily TT Y' u' ∧ SpansMaximalIdealModCc TT u' := by
    intro d
    induction d with
    | zero =>
      intro a Y u hlt h
      have := dualFamily_card_le_finrank_cotangentSpace h
      omega
    | succ d ih =>
      intro a Y u hlt h
      by_cases hc : SpansMaximalIdealModCc TT u
      · exact ⟨a, Y, u, h, hc⟩
      · obtain ⟨Y', u', h'⟩ := exists_dualFamily_succ_of_not_spans h hc
        exact ih (a + 1) Y' u' (by omega) h'
  exact key (Module.finrank (ResidueField O) (CotangentSpace O) + 1) 0 Fin.elim0 Fin.elim0 (by omega)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

end Foliation.AllRanks.Local.GoodLocus
