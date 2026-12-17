import Foliation.AllRanks.Global.FieldCriterion.RootOfUnitFromStrictHenselization
import Foliation.AllRanks.Global.FieldCriterion.PrimeSetsOfSubalgebras
import Foliation.AllRanks.Global.FieldCriterion.ValuationRingsContainingNormalisations
import Foliation.AllRanks.Global.FieldCriterion.HenselRootAdjoinEtale

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical Polynomial

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)

theorem exists_etaleNbhd_containing_strictHenselElements : StrictHenselizationElementsInEtaleNbhd K X π := by
  intro hk h0 hE halg Y hYW y' hy' B₁ Q₁ hQ₁ hB₁n hlo₁ N B₃ Q₃ hc
  haveI : CharZero k := h0
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have : IsAlgClosed E := hE
  have hc' := hc
  obtain ⟨hNy, hQ₃p, hB₁B₃, hNB₃, hB₃n, htr₃, hEt₃, htrN⟩ := hc'
  have hSn : IsIntegrallyClosed (Statement.mapToExtension K y') := by
    obtain ⟨-, -, -, -, -, hic, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k).pt (⟨N.piece, N.isChart_piece, hNy.1⟩ : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint y')
    have := hic
    exact IsIntegrallyClosed.of_equiv
      (Subalgebra.equivMapOfInjective y' K.val Subtype.val_injective).toRingEquiv
  refine ⟨hSn, ?_⟩
  intro V hB₃V hQ₃V htriv hS T hT
  obtain ⟨η, hη, hTη⟩ := Curves.LocalToGlobal.StrictHenselisationInClosure.exists_common_henselRoot (hac := hE) (htriv := htriv) (hS := hS) (hSn := hSn) T hT
  have hηV : η ∈ V := hη.mem hS

  have hKfr : ∀ a : K, a ∈ y' → ((a : K) : E) ∈ InvariantIdeals.fractionFieldIn N.etaleRing := by
    intro a ha
    obtain ⟨g, hgB, hgU, hle⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_le_away_of_fg
      (B := Algebra.adjoin k ((({a} : Finset K)) : Set K)) hNy.1 ⟨{a}, rfl⟩ (by
        rw [Algebra.adjoin_le_iff]
        intro z hz
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
        rw [hz]; exact ha)
    have hg0 : g ≠ 0 := hgU.2.1
    have hgE0 : ((g : K) : E) ≠ 0 := by exact_mod_cast hg0
    obtain ⟨m, hm⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_away_iff hgB hg0).1 (hle (Algebra.subset_adjoin (show a ∈ ((({a} : Finset K)) : Set K) by simp)))
    have h1 : ((g ^ m * a : K) : E) ∈ InvariantIdeals.fractionFieldIn N.etaleRing :=
      IntermediateField.subset_adjoin k _ (N.piece_le_etaleRing (mem_toE hm))
    have h2 : ((g : K) : E) ∈ InvariantIdeals.fractionFieldIn N.etaleRing :=
      IntermediateField.subset_adjoin k _ (N.piece_le_etaleRing (mem_toE hgB))
    have he : ((a : K) : E) = ((g ^ m * a : K) : E) / ((g : K) : E) ^ m := by
      rw [show ((g ^ m * a : K) : E) = ((g : K) : E) ^ m * ((a : K) : E) by simp]
      field_simp
    rw [he]; exact div_mem h1 (pow_mem h2 m)

  set G := minpoly (Statement.mapToExtension K y') η with hGdef
  have hGm : G.Monic := minpoly.monic hη.1
  have hpre : ∀ i, ∃ a : K, a ∈ y' ∧ ((a : K) : E) = ((G.coeff i : Statement.mapToExtension K y') : E) := fun i => by
    obtain ⟨a, ha, he⟩ := Subalgebra.mem_map.1 (G.coeff i).2
    exact ⟨a, ha, he⟩
  choose pre hpre1 hpre2 using hpre
  obtain ⟨f, hfB, hfU, hle⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_le_away_of_fg
    (B := Algebra.adjoin k ((((Finset.range (G.natDegree + 1)).image pre : Finset K)) : Set K)) hNy.1 ⟨_, rfl⟩ (by
      rw [Algebra.adjoin_le_iff]
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact hpre1 i)
  have hf0 : f ≠ 0 := hfU.2.1
  have hf0E : (f : E) ≠ 0 := by exact_mod_cast hf0
  have hfA : (f : E) ∈ N.etaleRing := N.piece_le_etaleRing (mem_toE hfB)
  have hfB₃ : (f : E) ∈ B₃ := hNB₃ hfA
  have hfQ₃ : (f : E) ∉ Stages.idealSet Q₃ := fun h => ((htrN f hfB).1 h).2 hfU
  have hfv : V.valuation (f : E) = 1 := by
    have hle1 := (V.valuation_le_one_iff (f : E)).2 (hB₃V _ hfB₃)
    have hnlt : ¬ V.valuation (f : E) < 1 := fun h => hfQ₃ ((hQ₃V _ hfB₃).2 h)
    exact le_antisymm hle1 (not_lt.1 hnlt)
  have hfiV : (f : E)⁻¹ ∈ V := by
    rw [← V.valuation_le_one_iff, map_inv₀, hfv, inv_one]
  have hB'ch := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isChart_away_and_spec_away_eq N.isChart_piece hfB hf0
  have hEt1 : InvariantIdeals.IsEtaleOver (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f)) (Stages.awayE N.etaleRing (f : E)) := by
    rw [toE_away K N.piece f]
    exact isEtaleOver_awayIn ⟨N.piece_le_etaleRing, N.etale⟩ (mem_toE hfB) hf0E
  have hNAn : Stages.IsNormalDomE N.etaleRing := isNormalDomE_of_isIntegrallyClosed_of_fg N.etaleRing (InvariantIdeals.etaleNeighborhood_fg N) N.isIntegrallyClosed
  have hA1n := isNormalDomE_awayE_of_ne_zero hNAn hfA hf0E
  set C := Stages.awayE N.etaleRing (f : E) with hCdef
  haveI hCic : IsIntegrallyClosed C := Stages.isIntegrallyClosed_of_isNormalDomE C hA1n
  have hCV : ∀ x ∈ C, x ∈ V :=
    adjoin_subset_valuationSubring V hB₃V (fun t ht => by
      rcases ht with ht | ht
      · exact hB₃V t (hNB₃ ht)
      · rw [Set.mem_singleton_iff] at ht; rw [ht]; exact hfiV)
  have hcoefC : ∀ i, ((G.coeff i : Statement.mapToExtension K y') : E) ∈ C := by
    intro i
    rcases le_or_gt i G.natDegree with hi | hi
    · have hm : pre i ∈ Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f := hle (Algebra.subset_adjoin
        (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)))
      rw [← hpre2 i]; exact hEt1.1 (mem_toE hm)
    · rw [coeff_eq_zero_of_natDegree_lt hi, ZeroMemClass.coe_zero]; exact zero_mem _
  have hl : G.map (algebraMap (Statement.mapToExtension K y') E) ∈ Polynomial.lifts (algebraMap C E) := by
    refine (lifts_iff_coeff_lifts _).2 fun i => ?_
    rw [coeff_map]
    exact ⟨⟨_, hcoefC i⟩, rfl⟩
  obtain ⟨GC, hGC, -, hGCm⟩ := lifts_and_natDegree_eq_and_monic hl (hGm.map _)
  have hGC0 : aeval η GC = 0 := by
    rw [aeval_def, ← eval_map, hGC, eval_map, ← aeval_def]; exact minpoly.aeval _ η
  have hGCd : aeval η (derivative GC) = aeval η (derivative G) := by
    rw [aeval_def, ← eval_map, ← derivative_map, hGC, derivative_map, eval_map, ← aeval_def]
  obtain ⟨D, hCD, hEtD, hηD, hDV⟩ := exists_isEtaleInclusion_adjoin_henselRoot V hCV hηV GC hGCm hGC0 (by rw [hGCd]; exact hη.2)

  obtain ⟨hND, hEtDn⟩ := isEtaleInclusion_normE_compositum hA1n (le_refl C) hCD hEtD
  set Dn := Stages.normE (Algebra.adjoin k ((C : Set E) ∪ D)) with hDndef
  have hDnn : Stages.IsNormalDomE Dn :=
    ⟨Stages.fg_of_isEtaleOver hA1n.1 ⟨hND, hEtDn⟩, Stages.isIntClosedInFracE_normE _⟩
  obtain ⟨hle', hEt'⟩ := Stages.isEtaleOver_trans ⟨hEt1.1, hEt1.2⟩ ⟨hND, hEtDn⟩
  let N' : InvariantIdeals.EtaleNeighborhood K Y :=
    { piece := Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f
      etaleRing := Dn
      isChart_piece := hB'ch.1
      spec_piece_subset := fun R' hR' => by
        rw [hB'ch.2] at hR'
        exact N.spec_piece_subset hR'.1
      piece_le_etaleRing := hle'
      etale := hEt'
      isIntegrallyClosed := Stages.isIntegrallyClosed_of_isNormalDomE Dn hDnn }

  have hB3'n := isNormalDomE_awayE_of_ne_zero hB₃n hfB₃ hf0E
  have hCB3' : C ≤ Stages.awayE B₃ (f : E) := Stages.CentreLocus.awayE_mono hNB₃ _
  obtain ⟨hB3'B₄, hEtB₄⟩ := isEtaleInclusion_normE_compositum hB3'n hCB3' hCD hEtD
  set B₄ := Stages.normE (Algebra.adjoin k ((Stages.awayE B₃ (f : E) : Set E) ∪ D)) with hB₄def
  have hB₄n : Stages.IsNormalDomE B₄ :=
    ⟨Stages.fg_of_isEtaleOver hB3'n.1 ⟨hB3'B₄, hEtB₄⟩, Stages.isIntClosedInFracE_normE _⟩
  have hB3'V : ∀ x ∈ Stages.awayE B₃ (f : E), x ∈ V :=
    adjoin_subset_valuationSubring V hB₃V (fun t ht => by
      rcases ht with ht | ht
      · exact hB₃V t ht
      · rw [Set.mem_singleton_iff] at ht; rw [ht]; exact hfiV)
  have hB₄V : ∀ x ∈ B₄, x ∈ V :=
    normE_subset_valuationSubring V (adjoin_subset_valuationSubring V hB₃V (fun t ht => by
      rcases ht with ht | ht
      · exact hB3'V t ht
      · exact hDV t ht))
  let ι₄ : B₄ →+* V :=
    { toFun := fun x => ⟨x, hB₄V x x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let Q₄ : Ideal B₄ := (IsLocalRing.maximalIdeal V).comap ι₄
  have hQ₄p : Q₄.IsPrime := Ideal.IsPrime.comap ι₄
  have hpsQ₄ : ∀ x : E, ∀ hx : x ∈ B₄, (x ∈ Stages.idealSet Q₄ ↔ V.valuation x < 1) := by
    intro x hx
    rw [mem_idealSet_iff_mem_ideal Q₄ hx]
    exact V.valuation_lt_one_iff (ι₄ ⟨x, hx⟩)
  have hB₃B₄ : B₃ ≤ B₄ := (Stages.subalgebra_le_awayE B₃ _).trans hB3'B₄
  have htr₄ : Stages.idealSet Q₄ ∩ (B₃ : Set E) = Stages.idealSet Q₃ := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact (hQ₃V x h2).2 ((hpsQ₄ x (hB₃B₄ h2)).1 h1)
    · intro h
      have hx : x ∈ B₃ := mem_subalgebra_of_mem_idealSet Q₃ h
      exact ⟨(hpsQ₄ x (hB₃B₄ hx)).2 ((hQ₃V x hx).1 h), hx⟩
  have hsub₁ : (B₁ : Set E) ⊆ (B₃ : Set E) := hB₁B₃
  have htr₄₁ : Stages.idealSet Q₄ ∩ (B₁ : Set E) = Stages.idealSet Q₁ := by
    rw [← htr₃, ← htr₄, Set.inter_assoc, Set.inter_eq_right.2 hsub₁]
  have h1Q₄ : (1 : E) ∉ Stages.idealSet Q₄ := by
    rw [hpsQ₄ 1 B₄.one_mem, _root_.map_one]; exact lt_irrefl _
  have hEtB₃B₄ : Stages.IsEtaleOverAt B₃ B₄ (Stages.idealSet Q₄) := by
    refine ⟨hB₃B₄, 1, B₄.one_mem, h1Q₄, ?_⟩
    rw [Stages.awayE_one]
    exact Stages.isEtaleOver_trans (Stages.isEtaleOver_awayE B₃ _ hfB₃ hf0E) ⟨hB3'B₄, hEtB₄⟩
  have hN'B₄ : N'.etaleRing ≤ B₄ :=
    Stages.normE_mono (Algebra.adjoin_mono (Set.union_subset_union
      (show (C : Set E) ⊆ Stages.awayE B₃ (f : E) from hCB3') (le_refl (D : Set E))))

  have htrN' : ∀ b : K, b ∈ N'.piece → (((b : K) : E) ∈ Stages.idealSet Q₄ ↔ b ∈ nonUnits y') := by
    intro b hb
    obtain ⟨m, hm⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_away_iff hfB hf0).1 hb
    have hy'B' : y' ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away N.piece f) := by rw [hB'ch.2]; exact ⟨hNy.1, hfU⟩
    have hby' : b ∈ y' := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec hy'B' hb
    have hbE : ((b : K) : E) ∈ B₄ := hN'B₄ (hle' (mem_toE hb))
    have hmE : ((f ^ m * b : K) : E) ∈ B₃ := hNB₃ (N.piece_le_etaleRing (mem_toE hm))
    have hcast : ((f ^ m * b : K) : E) = (f : E) ^ m * ((b : K) : E) := by simp
    have hval : V.valuation ((f ^ m * b : K) : E) = V.valuation ((b : K) : E) := by
      rw [hcast, _root_.map_mul, _root_.map_pow, hfv, one_pow, one_mul]
    rw [hpsQ₄ _ hbE, ← hval, ← hQ₃V _ hmE, htrN _ hm, InvariantIdeals.pow_mul_mem_nonUnits_iff hfU hby' m]
  have hfrN : InvariantIdeals.fractionFieldIn N.etaleRing ≤ InvariantIdeals.fractionFieldIn N'.etaleRing :=
    IntermediateField.adjoin.mono k _ _ (fun z hz => hND (Stages.subalgebra_le_awayE N.etaleRing _ hz))
  refine ⟨N', B₄, Q₄, ⟨?_, hQ₄p, hB₁B₃.trans hB₃B₄, hN'B₄, hB₄n, htr₄₁,
    isEtaleOverAt_trans hQ₄p htr₄ hEt₃ hEtB₃B₄, htrN'⟩, hfrN, ?_⟩
  · refine ⟨by rw [hB'ch.2]; exact ⟨hNy.1, hfU⟩, Q₄.comap (Subalgebra.inclusion hN'B₄), Ideal.IsPrime.comap _, ?_⟩
    intro b hb
    rw [Ideal.mem_comap]
    have := htrN' b hb
    rw [mem_idealSet_iff_mem_ideal Q₄ (hN'B₄ (hle' (mem_toE hb)))] at this
    exact this
  ·
    have hηF : η ∈ InvariantIdeals.fractionFieldIn N'.etaleRing :=
      IntermediateField.subset_adjoin k _ (Stages.subalgebra_le_normE _ (Algebra.subset_adjoin (Or.inr hηD)))
    have hSF : ∀ s ∈ Statement.mapToExtension K y', s ∈ (InvariantIdeals.fractionFieldIn N'.etaleRing).toSubalgebra := by
      intro s hs
      obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hs
      exact hfrN (hKfr a ha)
    intro x hx
    obtain ⟨P, Q, -, rfl⟩ := hTη x hx
    exact div_mem (Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset _ hSF hηF P) (Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset _ hSF hηF Q)

end Foliation.AllRanks.Global.FieldCriterion
