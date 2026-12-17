import Desingularization.SemistableReduction.LevelSubgroups.ReducedActionPolynomial
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

lemma mk_union_le_of_infinite_cardinal {P : Type u} {a b : Set P} {c : Cardinal.{u}} (ha : Cardinal.mk a ≤ c)
    (hb : Cardinal.mk b ≤ c) (hc : ℵ₀ ≤ c) : Cardinal.mk (a ∪ b : Set P) ≤ c :=
  (Cardinal.mk_union_le a b).trans (Cardinal.add_le_of_le hc ha hb)

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : RestrictedExpansionData k P η M m)

variable [CompleteSpace P]

theorem eq_one_of_fixes_residue_point (hU : Desingularization.SemistableReduction.UniversalPolydiscs.IsometryExtends.{u}) {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) {z₀ : Fin m → P}
    (hz₀ : ∀ l, ‖z₀ l‖ ≤ 1)
    (hfix : ∀ (r : ℕ) (c : Fin r → S.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ S.K') →
      ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 →
      MvPolynomial.eval (fun l => residue (z₀ l)) (reduction (∑ s, (δ (c s) : P) • S.ex (h s))) =
        MvPolynomial.eval (fun l => residue (z₀ l)) (reduction (∑ s, (c s : P) • S.ex (h s)))) : δ = 1 := by
  classical
  haveI : IsAlgClosed P := S.ac
  haveI : IsAlgClosed (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := isAlgClosed_residueField
  have hc0 : ℵ₀ ≤ max (Cardinal.mk S.N) ℵ₀ := le_max_right _ _
  have hT₀ : Cardinal.mk ((S.N : Set P) ∪ S.expansionCoeffSet : Set P) ≤ max (Cardinal.mk S.N) ℵ₀ :=
    mk_union_le_of_infinite_cardinal (le_max_left _ _) S.card_expansionCoeffSet_le hc0
  obtain ⟨A₀, hA₀T, -, -, hA₀c⟩ := exists_subfield_stable_card_le (RingEquiv.refl P) ((S.N : Set P) ∪ S.expansionCoeffSet)
  have hA₀ : S.IsSmallSubfield A₀ := S.isSmallSubfield_of_card_le A₀ (fun x hx => hA₀T (Or.inl hx)) (fun x hx => hA₀T (Or.inr hx))
    (hA₀c.trans (max_le hT₀ hc0))
  obtain ⟨C⟩ := S.coordinateFrame_nonempty hA₀
  obtain ⟨R⟩ := S.coordinateRepresentation_nonempty
  obtain ⟨g, hgG, hgz, hgB⟩ := S.trans z₀ hz₀
  set ge : P ≃+* P := g.toRingEquiv with hge
  have hgn : ∀ x, ‖ge x‖ = ‖x‖ := norm_algEquiv_apply_eq g hgG
  have hgn' : ∀ x, ‖ge.symm x‖ = ‖x‖ := fun x => by rw [← hgn, RingEquiv.apply_symm_apply]
  have hgK : S.PreservesSupNorm (ge : P →+* P) := hgB
  have hgK' := S.preservesSupNorm_symm ge hgK
  set E : Set P := (⋃ l, Set.range (R.p l)) ∪ (⋃ l, Set.range (C.q l)) with hEdef
  have hE : Cardinal.mk E ≤ max (Cardinal.mk S.N) ℵ₀ := by
    have hcount : E.Countable := (Set.countable_iUnion fun l => Set.countable_range _).union
      (Set.countable_iUnion fun l => Set.countable_range _)
    haveI := hcount.to_subtype
    exact (Cardinal.mk_le_aleph0_iff.2 inferInstance).trans hc0
  obtain ⟨A, hAT, hgA, hgA', hAc⟩ := exists_subfield_stable_card_le ge (((S.N : Set P) ∪ S.expansionCoeffSet) ∪ E)
  have hA : S.IsSmallSubfield A := S.isSmallSubfield_of_card_le A (fun x hx => hAT (Or.inl (Or.inl hx))) (fun x hx => hAT (Or.inl (Or.inr hx)))
    (hAc.trans (max_le (mk_union_le_of_infinite_cardinal hT₀ hE hc0) hc0))
  have hpA : ∀ l s, R.p l s ∈ A := fun l s => hAT (Or.inr (Or.inl (Set.mem_iUnion.2 ⟨l, s, rfl⟩)))
  have hqA : ∀ l t, C.q l t ∈ A := fun l t => hAT (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨l, t, rfl⟩)))
  set gb := residueFieldMap (ge : P →+* P) hgn with hgbdef
  set gb' := residueFieldMap (ge.symm : P →+* P) hgn' with hgb'def
  have hgbrs : ∀ x, gb (residue x) = residue (ge x) := fun x => residueFieldMap_residue (ge : P →+* P) hgn x
  have hgb'rs : ∀ x, gb' (residue x) = residue (ge.symm x) := fun x => residueFieldMap_residue (ge.symm : P →+* P) hgn' x
  have hgbb : ∀ x, gb (gb' x) = x := fun x => by
    obtain ⟨a, -, rfl⟩ := exists_norm_le_one_residue_eq x
    rw [hgb'rs, hgbrs, RingEquiv.apply_symm_apply]
  have hgb'b : ∀ x, gb' (gb x) = x := fun x => by
    obtain ⟨a, -, rfl⟩ := exists_norm_le_one_residue_eq x
    rw [hgbrs, hgb'rs, RingEquiv.symm_apply_apply]
  set gE : Desingularization.NonarchimedeanAnalysis.NormResidueField P ≃+* Desingularization.NonarchimedeanAnalysis.NormResidueField P := RingEquiv.ofRingHom gb gb' (RingHom.ext hgbb) (RingHom.ext hgb'b)
  have hFs : ∀ x ∈ residueSubfield A, gb x ∈ residueSubfield A := by
    have : residueSubfield A ≤ (residueSubfield A).comap gb := Subfield.closure_le.2 fun x hx => by
      obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hx
      show gb (residue a) ∈ residueSubfield A
      rw [hgbrs]; exact residue_mem_residueSubfield_of_mem (hgA a ha)
    exact fun x hx => this hx
  set G : (Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P) → Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P := fun u l => gb (MvPolynomial.eval u (S.twistedCoordinatePolynomial R ge l)) with hGdef
  set G' : (Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P) → Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P := fun u l => gb' (MvPolynomial.eval u (S.twistedCoordinatePolynomial R ge.symm l))
    with hG'def
  have hG : ∀ {z z' : Fin m → P}, (∀ l, ‖z l‖ ≤ 1) → (∀ l, ‖z' l‖ ≤ 1) →
      (∀ h, ge (Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z' (S.ex h)) → (fun l => residue (z' l)) = G (fun l => residue (z l)) :=
    fun hz hz' hzz => funext fun l => S.residue_eq_eval_twistedCoordinatePolynomial R ge hgn hgK hz hz' hzz l
  have hG' : ∀ {z z' : Fin m → P}, (∀ l, ‖z l‖ ≤ 1) → (∀ l, ‖z' l‖ ≤ 1) →
      (∀ h, ge.symm (Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z' (S.ex h)) → (fun l => residue (z' l)) = G' (fun l => residue (z l)) :=
    fun hz hz' hzz => funext fun l => S.residue_eq_eval_twistedCoordinatePolynomial R ge.symm hgn' hgK' hz hz' hzz l
  have hGG' : ∀ u, G' (G u) = u := fun u => by
    choose z hz1 hzr using fun i => exists_norm_le_one_residue_eq (u i)
    obtain ⟨z', hz'1, hzz'⟩ := S.exists_evalAt_expansion_map_eq ge hgn hgK hz1
    obtain ⟨z'', hz''1, hzz''⟩ := S.exists_evalAt_expansion_map_eq ge.symm hgn' hgK' hz'1
    have heq : z'' = z := S.eq_of_evalAt_expansion_eq hz''1 hz1 fun h => by
      rw [← hzz'' h, ← hzz' h, RingEquiv.symm_apply_apply]
    have hu : u = fun l => residue (z l) := funext fun l => (hzr l).symm
    rw [hu, ← hG hz1 hz'1 hzz', ← hG' hz'1 hz''1 hzz'', heq]
  have hG'G : ∀ u, G (G' u) = u := fun u => by
    choose z hz1 hzr using fun i => exists_norm_le_one_residue_eq (u i)
    obtain ⟨z', hz'1, hzz'⟩ := S.exists_evalAt_expansion_map_eq ge.symm hgn' hgK' hz1
    obtain ⟨z'', hz''1, hzz''⟩ := S.exists_evalAt_expansion_map_eq ge hgn hgK hz'1
    have heq : z'' = z := S.eq_of_evalAt_expansion_eq hz''1 hz1 fun h => by
      rw [← hzz'' h, ← hzz' h, RingEquiv.apply_symm_apply]
    have hu : u = fun l => residue (z l) := funext fun l => (hzr l).symm
    rw [hu, ← hG' hz1 hz'1 hzz', ← hG hz'1 hz''1 hzz'', heq]
  set H : Fin m → MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := fun l => MvPolynomial.map gb (S.twistedCoordinatePolynomial R ge l) with hHdef
  have hHF : ∀ l, CoeffsMemSubfield (residueSubfield A) (H l) := fun l =>
    coeffsMemSubfield_map gb hFs (S.coeffsMemSubfield_reduction_sum_smul_expansion hA _ (fun s => hgA' _ (hpA l s)) _)
  have hGH : ∀ u l, G u l = MvPolynomial.eval (fun i => gb (u i)) (H l) := fun u l =>
    map_eval_eq_eval_map gb u _
  obtain ⟨t, ht⟩ := exists_isGeneric (residueSubfield A) hA.small m
  choose z'' hz''1 hz''r using fun i => exists_norm_le_one_residue_eq (gb' (t i))
  have hgen'' : IsGeneric (residueSubfield A) (fun i => residue (z'' i)) := by
    have h1 := ht.map gE hFs
    have h2 : (fun i => residue (z'' i)) = fun i => gE.symm (t i) := funext fun i => hz''r i
    rw [h2]; exact h1
  obtain ⟨z, hz1, hzz⟩ := S.exists_evalAt_expansion_map_eq ge hgn hgK hz''1
  have hzr : (fun l => residue (z l)) = fun l => MvPolynomial.eval t (H l) := by
    rw [hG hz''1 hz1 hzz]; funext l; rw [hGH]
    rw [show (fun i => gb (residue (z'' i))) = t from funext fun i => by rw [hz''r, hgbb]]
  have hgen : IsGeneric (residueSubfield A) (fun l => residue (z l)) := by
    intro q hq h0
    rw [hzr] at h0
    have h1 : MvPolynomial.bind₁ H q = 0 := ht _ (coeffsMemSubfield_bind₁ hHF hq) (by rw [eval_bind₁_eq]; exact h0)
    apply MvPolynomial.funext; intro v
    have hv : v = fun l => MvPolynomial.eval (fun i => gb (G' v i)) (H l) := by
      funext l; rw [← hGH, hG'G]
    rw [hv, map_zero, ← eval_bind₁_eq, h1, map_zero]
  obtain ⟨g₀, hg₀n, hg₀K, hg₀z⟩ := S.exists_isometry_map_eq_evalAt_of_isGeneric hU hA hz1 hgen
  obtain ⟨g₁, hg₁n, hg₁K, hg₁z⟩ := S.exists_isometry_map_eq_evalAt_of_isGeneric hU hA hz''1 hgen''
  have hB₀ : S.PreservesSupNorm (g₀ : P →+* P) := fun r c h => S.supNorm_sum_map_smul_expansion_eq hA g₀ hg₀n hg₀K c h
  have hB₁ : S.PreservesSupNorm (g₁ : P →+* P) := fun r c h => S.supNorm_sum_map_smul_expansion_eq hA g₁ hg₁n hg₁K c h
  obtain ⟨hA1, -⟩ := S.near_and_movesResiduePoint_of_image_eq g₀ hg₀n hg₀K hB₀ hz1 hg₀z
  obtain ⟨-, hA2⟩ := S.near_and_movesResiduePoint_of_image_eq g₁ hg₁n hg₁K hB₁ hz''1 hg₁z
  obtain ⟨w, hw1, hnear, hmovw⟩ := hA1 δ hδ
  have hwr : ∀ l, residue (w l) = MvPolynomial.eval (fun i => residue (z i)) (S.reducedActionPolynomial C δ l) :=
    fun l => S.residue_eq_eval_reducedActionPolynomial hA C hδ hz1 hw1 hmovw l
  obtain ⟨w'', hw''1, hww⟩ := S.exists_evalAt_expansion_map_eq ge.symm hgn' hgK' hw1
  have hnear'' : Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : M => Desingularization.NonarchimedeanAnalysis.evalTsum z'' (S.ex h)) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum w'' (S.ex h)) := by
    have h1 := near_map ge.symm hgn' hnear
    have e1 : ∀ h, ge.symm (Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z'' (S.ex h) := fun h => by
      rw [← hzz h, RingEquiv.symm_apply_apply]
    simp only [e1, hww] at h1; exact h1
  obtain ⟨δ', hδ', hmov'⟩ := hA2 w'' hw''1 hnear''
  have hw''r : ∀ l, residue (w'' l) = MvPolynomial.eval (fun i => residue (z'' i)) (S.reducedActionPolynomial C δ' l) :=
    fun l => S.residue_eq_eval_reducedActionPolynomial hA C hδ' hz''1 hw''1 hmov' l
  have hwG : (fun l => residue (w l)) = G (fun l => residue (w'' l)) :=
    hG hw''1 hw1 fun h => by rw [← hww h, RingEquiv.apply_symm_apply]
  have hpoly : ∀ l, MvPolynomial.bind₁ H (S.reducedActionPolynomial C δ l) =
      MvPolynomial.bind₁ (fun i => MvPolynomial.map gb (S.reducedActionPolynomial C δ' i)) (H l) := by
    intro l
    refine ht.eq_of_eval_eq (coeffsMemSubfield_bind₁ hHF (S.coeffsMemSubfield_reducedActionPolynomial hA C hqA hδ l))
      (coeffsMemSubfield_bind₁ (fun i => coeffsMemSubfield_map gb hFs (S.coeffsMemSubfield_reducedActionPolynomial hA C hqA hδ' i)) (hHF l)) ?_
    rw [eval_bind₁_eq, eval_bind₁_eq, show (fun i => MvPolynomial.eval t (H i)) = fun i => residue (z i) from hzr.symm,
      ← hwr l, congrFun hwG l, hGH]
    have et : (fun j => gb (residue (z'' j))) = t := funext fun j => by rw [hz''r, hgbb]
    rw [show (fun i => gb (residue (w'' i))) = fun i => MvPolynomial.eval t (MvPolynomial.map gb (S.reducedActionPolynomial C δ' i)) from
      funext fun i => by rw [hw''r i, map_eval_eq_eval_map gb, et]]
  have hid : ∀ u l, MvPolynomial.eval (G u) (S.reducedActionPolynomial C δ l) =
      G (fun i => MvPolynomial.eval u (S.reducedActionPolynomial C δ' i)) l := by
    intro u l
    have h1 := congrArg (MvPolynomial.eval (fun i => gb (u i))) (hpoly l)
    rw [eval_bind₁_eq, eval_bind₁_eq] at h1
    have e1 : G u = fun i => MvPolynomial.eval (fun j => gb (u j)) (H i) := funext fun i => hGH u i
    have e2 : (fun i => gb (MvPolynomial.eval u (S.reducedActionPolynomial C δ' i))) =
        fun i => MvPolynomial.eval (fun j => gb (u j)) (MvPolynomial.map gb (S.reducedActionPolynomial C δ' i)) :=
      funext fun i => map_eval_eq_eval_map gb u _
    rw [hGH, e1, e2]; exact h1
  have hG0 : G (fun _ => 0) = fun l => residue (z₀ l) := by
    have h1 := hG (z := 0) (fun l => by simp) hz₀ (fun h => by rw [S.evalAt_zero_expansion]; exact hgz h)
    rw [h1, show (fun l => residue ((0 : Fin m → P) l)) = fun _ => (0 : Desingularization.NonarchimedeanAnalysis.NormResidueField P) from funext fun l => by simp [residue_zero]]
  have hD0 : ∀ l, MvPolynomial.eval (fun l => residue (z₀ l)) (S.reducedActionPolynomial C δ l) = residue (z₀ l) := fun l => by
    rw [S.eval_reducedActionPolynomial_eq_of_eval_invariant C _ hfix l, S.eval_reducedActionPolynomial_one hA C]
  have hδ'0 : ∀ i, MvPolynomial.eval (fun _ => 0) (S.reducedActionPolynomial C δ' i) = 0 := by
    have h1 : G (fun i => MvPolynomial.eval (fun _ => 0) (S.reducedActionPolynomial C δ' i)) = G (fun _ => 0) := by
      funext l; rw [← hid, hG0, hD0]
    have h2 := congrArg G' h1
    rw [hGG', hGG'] at h2
    exact congrFun h2
  have hz0 : ∀ l, ‖(0 : Fin m → P) l‖ ≤ 1 := fun l => by simp
  have hδ'1 : δ' = 1 := by
    obtain ⟨w₁, hw₁1, -, hmov₁⟩ := S.cls2 δ' hδ'
    refine S.cls3 δ' hδ' (S.movesResiduePoint_zero_of_residue_eq_zero hA hw₁1 hmov₁ fun l => ?_)
    rw [S.residue_eq_eval_reducedActionPolynomial hA C hδ' hz0 hw₁1 hmov₁ l]
    rw [show (fun i => residue ((0 : Fin m → P) i)) = fun _ => (0 : Desingularization.NonarchimedeanAnalysis.NormResidueField P) from funext fun i => by simp [residue_zero]]
    exact hδ'0 l
  subst hδ'1
  have hDid : ∀ v l, MvPolynomial.eval v (S.reducedActionPolynomial C δ l) = v l := by
    intro v l
    have h1 := hid (G' v) l
    rw [hG'G] at h1
    rw [h1]
    have h2 : (fun i => MvPolynomial.eval (G' v) (S.reducedActionPolynomial C 1 i)) = G' v := funext fun i => S.eval_reducedActionPolynomial_one hA C _ i
    rw [h2, hG'G]
  obtain ⟨w₂, hw₂1, -, hmov₂⟩ := S.cls2 δ hδ
  refine S.cls3 δ hδ (S.movesResiduePoint_zero_of_residue_eq_zero hA hw₂1 hmov₂ fun l => ?_)
  rw [S.residue_eq_eval_reducedActionPolynomial hA C hδ hz0 hw₂1 hmov₂ l, hDid]
  simp [residue_zero]

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
