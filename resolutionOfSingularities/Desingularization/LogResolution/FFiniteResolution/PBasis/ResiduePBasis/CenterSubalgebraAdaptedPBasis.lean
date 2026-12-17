import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.ResiduePBasisOfPBasis
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

def sumReorderEquiv (a c d M : ℕ) : ((Fin a ⊕ Fin c) ⊕ Fin d) ⊕ Fin M ≃ Fin a ⊕ (Fin 0 ⊕ (Fin c ⊕ (Fin d ⊕ Fin M))) where
  toFun x := match x with
    | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl i
    | Sum.inl (Sum.inl (Sum.inr k)) => Sum.inr (Sum.inr (Sum.inl k))
    | Sum.inl (Sum.inr j) => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
    | Sum.inr l => Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))
  invFun y := match y with
    | Sum.inl i => Sum.inl (Sum.inl (Sum.inl i))
    | Sum.inr (Sum.inl z) => z.elim0
    | Sum.inr (Sum.inr (Sum.inl k)) => Sum.inl (Sum.inl (Sum.inr k))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => Sum.inl (Sum.inr j)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr l))) => Sum.inr l
  left_inv := by rintro (((i | k) | j) | l) <;> rfl
  right_inv := by
    rintro (i | z | k | j | l)
    · rfl
    · exact z.elim0
    · rfl
    · rfl
    · rfl

variable (p : ℕ) [hp : Fact p.Prime]

theorem existsCenterSubalgebraAdaptedPBasis : ExistsCenterSubalgebraAdaptedPBasis.{u} p := by
  intro hFF hPDegree Ω _ _ _ w _ κ L hκ hValFFinite _
  classical
  obtain ⟨hEss, hv, xnt, hxn0, hxn1⟩ := hValFFinite
  haveI : Algebra.EssFiniteType κ L := hEss
  have hκF : IsFrobeniusFinite p κ := hκ
  obtain ⟨e, he⟩ := (hFF κ hκF).1
  obtain ⟨dL, hdL⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat L
  have hL : HasPDegree p L (e + dL) := hPDegree κ L e dL he hdL
  have hfL : Module.Finite (frobeniusFieldRange p L) L := (isFrobeniusFinite_iff_moduleFinite p).1 (frobeniusFiniteOfHasPDegree p L (e + dL) hL)
  have hv' : ∀ c : κ, c ≠ 0 → (Desingularization.restrict w L) (algebraMap κ L c) = 1 := hv
  letI : Algebra κ (Desingularization.restrict w L).valuationSubring := (toValuationSubringOfTrivial (Desingularization.restrict w L) hv').toAlgebra
  haveI : IsScalarTower κ (Desingularization.restrict w L).valuationSubring L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := charP_residueField p (Desingularization.restrict w L)
  obtain ⟨a, U, hUpb, hUres⟩ := exists_isResiduePBasis p (Desingularization.restrict w L) hfL
  obtain ⟨c, x', hx'P, hx'1⟩ := exists_isValueGroupModPBasis_val_le_one p (Desingularization.restrict w L) hfL
  have hTriv : Desingularization.LogResolution.Henselization.IsTrivialOn κ Ω w := fun c hc => hv c hc
  obtain ⟨T0, hT0⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_algebraicIndependentResidues_residueTrdeg_restrict hTriv L
  obtain ⟨m, T, hT, hm⟩ : ∃ m, ∃ T : Fin m → L, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) T ∧
      m = Desingularization.residueTrdeg κ (Desingularization.restrict w L) := ⟨_, T0, hT0, rfl⟩
  have hbdd := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues hTriv L).2
  have hle : ∀ m' (W' : Fin m' → L), Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) W' → m' ≤ m := fun m' W' hW' =>
    hm ▸ le_csSup hbdd ⟨W', hW'⟩
  have hT1 : ∀ i, (Desingularization.restrict w L) (T i) = 1 := fun i => by
    have := hT (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
    simpa using this
  let TO : Fin m → (Desingularization.restrict w L).valuationSubring := fun i => ⟨T i, (hT1 i).le⟩
  have hTalg : AlgebraicIndependent κ (fun i => residue (Desingularization.restrict w L).valuationSubring (TO i)) :=
    (algebraicIndependentResidues_iff (Desingularization.restrict w L) TO).1 hT
  have hmax : ∀ W' : Fin (m + 1) → (Desingularization.restrict w L).valuationSubring,
      ¬ AlgebraicIndependent κ (fun i => residue (Desingularization.restrict w L).valuationSubring (W' i)) := by
    intro W' hW'
    have := hle _ _ ((algebraicIndependentResidues_iff (Desingularization.restrict w L) W').2 hW')
    omega
  let ub : Fin a → ResidueField (Desingularization.restrict w L).valuationSubring := fun i => residue _ (U i)
  let Tb : Fin m → ResidueField (Desingularization.restrict w L).valuationSubring := fun i => residue _ (TO i)
  let k1 : IntermediateField κ (ResidueField (Desingularization.restrict w L).valuationSubring) :=
    IntermediateField.adjoin κ (Set.range ub ∪ Set.range Tb)
  have hub : ∀ i, ub i ∈ k1 := fun i => IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  have hTb : ∀ i, Tb i ∈ k1 := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have htr : Algebra.trdeg κ k1 = m := trdeg_eq_of_maximal_algebraicIndependent (Desingularization.restrict w L) TO hTalg hmax k1 hTb
  haveI : Algebra.EssFiniteType κ k1 := IntermediateField.essFiniteType_iff.2
    (IntermediateField.fg_def.2 ⟨_, (Set.finite_range ub).union (Set.finite_range Tb), rfl⟩)
  have hk1 : HasPDegree p k1 (e + m) := hPDegree κ k1 e m he htr
  have hfk1 : Module.Finite (frobeniusFieldRange p k1) k1 := (isFrobeniusFinite_iff_moduleFinite p).1 (frobeniusFiniteOfHasPDegree p k1 _ hk1)
  let uk : Fin a → k1 := fun i => ⟨ub i, hub i⟩
  have hukind : IsPIndependent p uk := isPIndependent_of_isPIndependent_coe p k1 uk (isPIndependent_of_isPBasis p hUpb)
  obtain ⟨d, sb, hsb⟩ := exists_isPBasis_sum_elim_of_isPIndependent p hfk1 uk hukind
  have had : a + d = e + m := by
    have h1 : HasPDegree p k1 (a + d) := ⟨_, isPBasis_comp_equiv_symm p finSumFinEquiv hsb⟩
    exact (hFF k1 (frobeniusFiniteOfHasPDegree p k1 _ hk1)).2 _ _ h1 hk1
  choose S0 hS0 using fun j => residue_surjective (R := (Desingularization.restrict w L).valuationSubring)
    ((sb j : k1) : ResidueField (Desingularization.restrict w L).valuationSubring)
  have hsbne : ∀ j, ((sb j : k1) : ResidueField (Desingularization.restrict w L).valuationSubring) ≠ 0 := fun j h0 =>
    ne_zero_of_isPIndependent p (isPIndependent_of_isPBasis p hsb) (Sum.inr j) (Subtype.ext h0)
  have hS01 : ∀ j, (Desingularization.restrict w L) (S0 j : L) = 1 := fun j =>
    valuation_eq_one_of_residue_ne_zero _ (by rw [hS0]; exact hsbne j)
  obtain ⟨π, hπ0, hπ⟩ : ∃ π : L, π ≠ 0 ∧ (Desingularization.restrict w L) π < 1 := by
    have hx0 : xnt ≠ 0 := fun h => hxn0 (by rw [h, map_zero])
    rcases lt_or_gt_of_ne hxn1 with h | h
    · exact ⟨xnt, hx0, h⟩
    · refine ⟨xnt⁻¹, inv_ne_zero hx0, ?_⟩
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
  let sI : Fin a → L := fun i => (U i : L)
  have ht0 : IsPIndependent p (Sum.elim sI x') :=
    isPIndependent_sum_elim_of_residue_of_value p (Desingularization.restrict w L) sI x' hUres.1 (fun a h1 h2 => hUres.2.2 a h1 h2) hx'P.1 hx'P.2.2
  have hcm : c + m ≤ dL :=
    Desingularization.LogResolution.Henselization.AbhyankarIndependence.add_le_trdeg hdL (multiplicativelyIndependentValues_of_isValueGroupModPBasis p (Desingularization.restrict w L) x' hx'P) hT
  have hcard : Fintype.card (Fin a ⊕ Fin c) + d ≤ e + dL := by simp; omega
  obtain ⟨s', hs'c, hs'ind⟩ := exists_val_sub_lt_one_isPIndependent_sumElim p (Desingularization.restrict w L) (e + dL) hL (Sum.elim sI x') ht0
    (fun j => (S0 j : L)) hcard π hπ0 hπ
  have hs'1 : ∀ j, (Desingularization.restrict w L) (s' j) = 1 := by
    intro j
    have : s' j = (S0 j : L) + (s' j - S0 j) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hS01 j]; exact hs'c j), hS01 j]
  let s'O : Fin d → (Desingularization.restrict w L).valuationSubring := fun j => ⟨s' j, (hs'1 j).le⟩
  have hs'res : ∀ j, residue _ (s'O j) = ((sb j : k1) : ResidueField (Desingularization.restrict w L).valuationSubring) := by
    intro j
    rw [← hS0 j, ← sub_eq_zero, ← map_sub, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis.residue_eq_zero_iff]
    exact hs'c j
  obtain ⟨M, t0'', ht0''⟩ := exists_isPBasis_sum_elim_of_isPIndependent p hfL (Sum.elim (Sum.elim sI x') s') hs'ind
  obtain ⟨t'', ht'', ht''1⟩ := exists_isPBasis_sum_elim_le_one p (Desingularization.restrict w L) _ t0'' ht0''
  let G : Set Ω := Set.range (fun i => ((U i : L) : Ω)) ∪ Set.range (fun i => ((T i : L) : Ω)) ∪
    Set.range (fun j => ((s' j : L) : Ω))
  let D : Subalgebra κ Ω := Algebra.adjoin κ G
  have hGfin : G.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let VA : Subalgebra κ Ω :=
    { unitBallSubring w L with
      algebraMap_mem' := fun c => ⟨L.algebraMap_mem c, algebraMap_mem_valuationSubring (Desingularization.restrict w L) hv' c⟩ }
  have hGV : G ⊆ VA := by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · exact ⟨(U i : L).2, (U i).2⟩
    · exact ⟨(T i).2, (hT1 i).le⟩
    · exact ⟨(s' j).2, (hs'1 j).le⟩
  have hD : ∀ x ∈ D, x ∈ L ∧ w x ≤ 1 := fun x hx => Algebra.adjoin_le hGV hx
  have hDfg : D.FG := ⟨hGfin.toFinset, by simp [D]⟩
  obtain ⟨ρ₀, hρ₀, hρ₀b⟩ := exists_lt_one_forall_val_lt_one_le_of_fg w κ D hDfg (fun x hx => (hD x hx).2)
  have hin : ∀ x : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis.centerLocalizationSubring w D, centerLocalizationToResidueField w L D hD x ∈ k1 := centerResidueMap_mem_of_generators w L D hD k1 G rfl (by
    rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · exact hub i
    · exact hTb i
    · show residue _ (s'O j) ∈ k1
      rw [hs'res j]; exact (sb j).2)
  have hrange : Set.range ub ∪ Set.range Tb ⊆ Set.range (centerLocalizationToResidueField w L D hD) := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨((U i : L) : Ω), mem_centerSubring_of_mem w D (Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩)))⟩, rfl⟩
    · exact ⟨⟨((T i : L) : Ω), mem_centerSubring_of_mem w D (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))⟩, rfl⟩
  have hon : ∀ y ∈ k1, ∃ x : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis.centerLocalizationSubring w D, centerLocalizationToResidueField w L D hD x = y := fun y hy =>
    adjoin_le_centerResidueField w L D hD _ hrange hy
  let uD : Fin a ⊕ Fin d → Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis.centerLocalizationSubring w D := fun i => ⟨((Sum.elim sI s' i : L) : Ω), mem_centerSubring_of_mem w D (by
    rcases i with i | j
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))⟩
  have huD : (fun i => (⟨centerLocalizationToResidueField w L D hD (uD i), hin _⟩ : k1)) = Sum.elim uk sb := by
    funext i
    rcases i with i | j
    · rfl
    · apply Subtype.ext; exact hs'res j
  have h5 := centerSubring_residuePBasis_of_isPBasis p w L D hD k1 hin hon uD (by rw [huD]; exact hsb)
  have hIsPBasis : IsPBasis p (Sum.elim sI (Sum.elim (Fin.elim0 : Fin 0 → L) (Sum.elim x' (Sum.elim s' t'')))) := by
    have := isPBasis_comp_equiv_symm p (sumReorderEquiv a c d M) ht''
    convert this using 1
    funext i
    rcases i with i | z | k | j | l
    · rfl
    · exact z.elim0
    · rfl
    · rfl
    · rfl
  have hw1 : ∀ i, w ((Sum.elim sI (Sum.elim (Fin.elim0 : Fin 0 → L) (Sum.elim x' (Sum.elim s' t''))) i : L) : Ω) ≤ 1 := by
    rintro (i | z | k | j | l)
    · exact (U i).2
    · exact z.elim0
    · exact hx'1 k
    · exact (hs'1 j).le
    · exact ht''1 l
  have h8 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsResiduePBasis p (Desingularization.restrict w L) (Sum.elim sI (Fin.elim0 : Fin 0 → L)) := by
    have hpb : IsPBasis p (fun i => residue (Desingularization.restrict w L).valuationSubring
        (Sum.elim U (Fin.elim0 : Fin 0 → (Desingularization.restrict w L).valuationSubring) i)) := by
      have h := isPBasis_comp_equiv_symm p (Equiv.sumEmpty (Fin a) (Fin 0)).symm hUpb
      convert h using 1
      funext i
      rcases i with i | z
      · rfl
      · exact z.elim0
    have := isResiduePBasis_of_isPBasis p (Desingularization.restrict w L) _ hpb
    convert this using 1
    funext i
    rcases i with i | z
    · rfl
    · exact z.elim0
  have hW1 : ∀ P : MvPolynomial (Fin 0) Ω, (∀ mm, P.coeff mm ∈ centerLocalizationSubring w D) → (∃ mm, w (P.coeff mm) = 1) →
      w (MvPolynomial.eval (fun i => (((Fin.elim0 : Fin 0 → L) i : L) : Ω)) P) = 1 := by
    rintro P - ⟨mm, hmm⟩
    have hm0 : mm = 0 := Subsingleton.elim _ _
    subst hm0
    rw [MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval_C]
    simpa using hmm
  have halg0 := isAlgebraic_residueField_of_maximal (Desingularization.restrict w L) TO hTalg hmax
  have halg : ∀ y, IsAlgebraic k1 y := fun y =>
    isAlgebraic_of_subalgebra_le _ k1 (fun x hx => (Algebra.adjoin_le (S := k1.toSubalgebra)
      (by rintro _ ⟨i, rfl⟩; exact hTb i)) hx) y (halg0.isAlgebraic y)
  have hW2 := exists_mvPolynomial_valuation_lt_one_of_isAlgebraic w L D hD k1 hon halg (Fin.elim0 : Fin 0 → L)
  have hcount : a + (c + (d + M)) = e + dL := by
    have h1 : HasPDegree p L (Fintype.card (Fin a ⊕ (Fin 0 ⊕ (Fin c ⊕ (Fin d ⊕ Fin M))))) :=
      ⟨_, isPBasis_comp_equiv_symm p (Fintype.equivFin _) hIsPBasis⟩
    have := (hFF L (frobeniusFiniteOfHasPDegree p L _ hL)).2 _ _ h1 hL
    simpa using this
  refine ⟨D, ρ₀, m, a, 0, c, d, M, sI, Fin.elim0, x', s', t'', hDfg, hD, hρ₀, hρ₀b, h5, hIsPBasis, hw1, h8,
    hx'P, hW1, hW2, ?_, ?_⟩
  · rw [hdL]
    norm_cast
    omega
  · rw [← hm]
    simp

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange
