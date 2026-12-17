import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.OperatorInvariantSubring
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

lemma card_union_le {P : Type u} {a b : Set P} {c : Cardinal.{u}} (ha : Cardinal.mk a ≤ c)
    (hb : Cardinal.mk b ≤ c)
    (hc : ℵ₀ ≤ c) : Cardinal.mk (a ∪ b : Set P) ≤ c :=
  (Cardinal.mk_union_le a b).trans (Cardinal.add_le_of_le hc ha hb)

namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExtensionData k P η M m)

variable [CompleteSpace P]

theorem forall_smul_ne_self (hU : Desingularization.SemistableReduction.RegularModels.HullDynamics.universalExtension.{u}) {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) {z₀ : Fin m → P}
    (hz₀ : ∀ l, ‖z₀ l‖ ≤ 1)
    (hfix : ∀ (r : ℕ) (c : Fin r → S.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ S.K') →
      ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 →
      MvPolynomial.eval (fun l => residueElement (z₀ l)) (reducedSeries (∑ s, (δ (c s) : P) • S.ex (h s))) =
        MvPolynomial.eval (fun l => residueElement (z₀ l)) (reducedSeries (∑ s, (c s : P) • S.ex (h s)))) : δ = 1 := by
  classical
  haveI : IsAlgClosed P := S.ac
  haveI : IsAlgClosed (residue P) := isAlgClosed_residueField
  have hc0 : ℵ₀ ≤ max (Cardinal.mk S.N) ℵ₀ := le_max_right _ _
  have hT₀ : Cardinal.mk ((S.N : Set P) ∪ S.coefficients : Set P) ≤ max (Cardinal.mk S.N) ℵ₀ :=
    card_union_le (le_max_left _ _) S.card_coeffs hc0
  obtain ⟨A₀, hA₀T, -, -, hA₀c⟩ := exists_stable (RingEquiv.refl P) ((S.N : Set P) ∪ S.coefficients)
  have hA₀ : S.Smallness A₀ := S.isSmooth_of_spec A₀ (fun x hx => hA₀T (Or.inl hx)) (fun x hx => hA₀T (Or.inr hx))
    (hA₀c.trans (max_le hT₀ hc0))
  obtain ⟨C⟩ := S.exists_frame_of_complete hA₀
  obtain ⟨R⟩ := S.exists_completed_representation
  obtain ⟨g, hgG, hgz, hgB⟩ := S.trans z₀ hz₀
  set ge : P ≃+* P := g.toRingEquiv with hge
  have hgn : ∀ x, ‖ge x‖ = ‖x‖ := isometry_of_mem g hgG
  have hgn' : ∀ x, ‖ge.symm x‖ = ‖x‖ := fun x => by rw [← hgn, RingEquiv.apply_symm_apply]
  have hgK : S.BoundedSubset (ge : P →+* P) := hgB
  have hgK' := S.symm_apply ge hgK
  set E : Set P := (⋃ l, Set.range (R.p l)) ∪ (⋃ l, Set.range (C.q l)) with hEdef
  have hE : Cardinal.mk E ≤ max (Cardinal.mk S.N) ℵ₀ := by
    have hcount : E.Countable := (Set.countable_iUnion fun l => Set.countable_range _).union
      (Set.countable_iUnion fun l => Set.countable_range _)
    haveI := hcount.to_subtype
    exact (Cardinal.mk_le_aleph0_iff.2 inferInstance).trans hc0
  obtain ⟨A, hAT, hgA, hgA', hAc⟩ := exists_stable ge (((S.N : Set P) ∪ S.coefficients) ∪ E)
  have hA : S.Smallness A := S.isSmooth_of_spec A (fun x hx => hAT (Or.inl (Or.inl hx))) (fun x hx => hAT (Or.inl (Or.inr hx)))
    (hAc.trans (max_le (card_union_le hT₀ hE hc0) hc0))
  have hpA : ∀ l s, R.p l s ∈ A := fun l s => hAT (Or.inr (Or.inl (Set.mem_iUnion.2 ⟨l, s, rfl⟩)))
  have hqA : ∀ l t, C.q l t ∈ A := fun l t => hAT (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨l, t, rfl⟩)))
  set gb := residueMap (ge : P →+* P) hgn with hgbdef
  set gb' := residueMap (ge.symm : P →+* P) hgn' with hgb'def
  have hgbrs : ∀ x, gb (residueElement x) = residueElement (ge x) := fun x => reductionMap_reduction (ge : P →+* P) hgn x
  have hgb'rs : ∀ x, gb' (residueElement x) = residueElement (ge.symm x) := fun x => reductionMap_reduction (ge.symm : P →+* P) hgn' x
  have hgbb : ∀ x, gb (gb' x) = x := fun x => by
    obtain ⟨a, -, rfl⟩ := reduction_surjective x
    rw [hgb'rs, hgbrs, RingEquiv.apply_symm_apply]
  have hgb'b : ∀ x, gb' (gb x) = x := fun x => by
    obtain ⟨a, -, rfl⟩ := reduction_surjective x
    rw [hgbrs, hgb'rs, RingEquiv.symm_apply_apply]
  set gE : residue P ≃+* residue P := RingEquiv.ofRingHom gb gb' (RingHom.ext hgbb) (RingHom.ext hgb'b)
  have hFs : ∀ x ∈ residueFieldMap A, gb x ∈ residueFieldMap A := by
    have : residueFieldMap A ≤ (residueFieldMap A).comap gb := Subfield.closure_le.2 fun x hx => by
      obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hx
      show gb (residueElement a) ∈ residueFieldMap A
      rw [hgbrs]; exact restrict_mem (hgA a ha)
    exact fun x hx => this hx
  set G : (Fin m → residue P) → Fin m → residue P := fun u l => gb (MvPolynomial.eval u (S.IsFinitelyGenerated R ge l)) with hGdef
  set G' : (Fin m → residue P) → Fin m → residue P := fun u l => gb' (MvPolynomial.eval u (S.IsFinitelyGenerated R ge.symm l))
    with hG'def
  have hG : ∀ {z z' : Fin m → P}, (∀ l, ‖z l‖ ≤ 1) → (∀ l, ‖z' l‖ ≤ 1) →
      (∀ h, ge (evalAt z (S.ex h)) = evalAt z' (S.ex h)) → (fun l => residueElement (z' l)) = G (fun l => residueElement (z l)) :=
    fun hz hz' hzz => funext fun l => S.completion_spec R ge hgn hgK hz hz' hzz l
  have hG' : ∀ {z z' : Fin m → P}, (∀ l, ‖z l‖ ≤ 1) → (∀ l, ‖z' l‖ ≤ 1) →
      (∀ h, ge.symm (evalAt z (S.ex h)) = evalAt z' (S.ex h)) → (fun l => residueElement (z' l)) = G' (fun l => residueElement (z l)) :=
    fun hz hz' hzz => funext fun l => S.completion_spec R ge.symm hgn' hgK' hz hz' hzz l
  have hGG' : ∀ u, G' (G u) = u := fun u => by
    choose z hz1 hzr using fun i => reduction_surjective (u i)
    obtain ⟨z', hz'1, hzz'⟩ := S.smul_point ge hgn hgK hz1
    obtain ⟨z'', hz''1, hzz''⟩ := S.smul_point ge.symm hgn' hgK' hz'1
    have heq : z'' = z := S.point_unique hz''1 hz1 fun h => by
      rw [← hzz'' h, ← hzz' h, RingEquiv.symm_apply_apply]
    have hu : u = fun l => residueElement (z l) := funext fun l => (hzr l).symm
    rw [hu, ← hG hz1 hz'1 hzz', ← hG' hz'1 hz''1 hzz'', heq]
  have hG'G : ∀ u, G (G' u) = u := fun u => by
    choose z hz1 hzr using fun i => reduction_surjective (u i)
    obtain ⟨z', hz'1, hzz'⟩ := S.smul_point ge.symm hgn' hgK' hz1
    obtain ⟨z'', hz''1, hzz''⟩ := S.smul_point ge hgn hgK hz'1
    have heq : z'' = z := S.point_unique hz''1 hz1 fun h => by
      rw [← hzz'' h, ← hzz' h, RingEquiv.apply_symm_apply]
    have hu : u = fun l => residueElement (z l) := funext fun l => (hzr l).symm
    rw [hu, ← hG' hz1 hz'1 hzz', ← hG hz'1 hz''1 hzz'', heq]
  set H : Fin m → MvPolynomial (Fin m) (residue P) := fun l => MvPolynomial.map gb (S.IsFinitelyGenerated R ge l) with hHdef
  have hHF : ∀ l, MemExtensionField (residueFieldMap A) (H l) := fun l =>
    map_mem gb hFs (S.reduction_linear_mem hA _ (fun s => hgA' _ (hpA l s)) _)
  have hGH : ∀ u l, G u l = MvPolynomial.eval (fun i => gb (u i)) (H l) := fun u l =>
    map_eval_eq gb u _
  obtain ⟨t, ht⟩ := exists_generators (residueFieldMap A) hA.small m
  choose z'' hz''1 hz''r using fun i => reduction_surjective (gb' (t i))
  have hgen'' : IsGenerator (residueFieldMap A) (fun i => residueElement (z'' i)) := by
    have h1 := ht.map gE hFs
    have h2 : (fun i => residueElement (z'' i)) = fun i => gE.symm (t i) := funext fun i => hz''r i
    rw [h2]; exact h1
  obtain ⟨z, hz1, hzz⟩ := S.smul_point ge hgn hgK hz''1
  have hzr : (fun l => residueElement (z l)) = fun l => MvPolynomial.eval t (H l) := by
    rw [hG hz''1 hz1 hzz]; funext l; rw [hGH]
    rw [show (fun i => gb (residueElement (z'' i))) = t from funext fun i => by rw [hz''r, hgbb]]
  have hgen : IsGenerator (residueFieldMap A) (fun l => residueElement (z l)) := by
    intro q hq h0
    rw [hzr] at h0
    have h1 : MvPolynomial.bind₁ H q = 0 := ht _ (bind₁_mem hHF hq) (by rw [eval_bind₁]; exact h0)
    apply MvPolynomial.funext; intro v
    have hv : v = fun l => MvPolynomial.eval (fun i => gb (G' v i)) (H l) := by
      funext l; rw [← hGH, hG'G]
    rw [hv, _root_.map_zero, ← eval_bind₁, h1, _root_.map_zero]
  obtain ⟨g₀, hg₀n, hg₀K, hg₀z⟩ := S.universal_at hU hA hz1 hgen
  obtain ⟨g₁, hg₁n, hg₁K, hg₁z⟩ := S.universal_at hU hA hz''1 hgen''
  have hB₀ : S.BoundedSubset (g₀ : P →+* P) := fun r c h => S.supNorm_map_eq hA g₀ hg₀n hg₀K c h
  have hB₁ : S.BoundedSubset (g₁ : P →+* P) := fun r c h => S.supNorm_map_eq hA g₁ hg₁n hg₁K c h
  obtain ⟨hA1, -⟩ := S.class_at_point g₀ hg₀n hg₀K hB₀ hz1 hg₀z
  obtain ⟨-, hA2⟩ := S.class_at_point g₁ hg₁n hg₁K hB₁ hz''1 hg₁z
  obtain ⟨w, hw1, hnear, hmovw⟩ := hA1 δ hδ
  have hwr : ∀ l, residueElement (w l) = MvPolynomial.eval (fun i => residueElement (z i)) (S.derivative C δ l) :=
    fun l => S.map_restrict hA C hδ hz1 hw1 hmovw l
  obtain ⟨w'', hw''1, hww⟩ := S.smul_point ge.symm hgn' hgK' hw1
  have hnear'' : IsNear (fun h : M => evalAt z'' (S.ex h)) (fun h => evalAt w'' (S.ex h)) := by
    have h1 := map_mem_nhds ge.symm hgn' hnear
    have e1 : ∀ h, ge.symm (evalAt z (S.ex h)) = evalAt z'' (S.ex h) := fun h => by
      rw [← hzz h, RingEquiv.symm_apply_apply]
    simp only [e1, hww] at h1; exact h1
  obtain ⟨δ', hδ', hmov'⟩ := hA2 w'' hw''1 hnear''
  have hw''r : ∀ l, residueElement (w'' l) = MvPolynomial.eval (fun i => residueElement (z'' i)) (S.derivative C δ' l) :=
    fun l => S.map_restrict hA C hδ' hz''1 hw''1 hmov' l
  have hwG : (fun l => residueElement (w l)) = G (fun l => residueElement (w'' l)) :=
    hG hw''1 hw1 fun h => by rw [← hww h, RingEquiv.apply_symm_apply]
  have hpoly : ∀ l, MvPolynomial.bind₁ H (S.derivative C δ l) =
      MvPolynomial.bind₁ (fun i => MvPolynomial.map gb (S.derivative C δ' i)) (H l) := by
    intro l
    refine ht.eq (bind₁_mem hHF (S.operator_mem hA C hqA hδ l))
      (bind₁_mem (fun i => map_mem gb hFs (S.operator_mem hA C hqA hδ' i)) (hHF l)) ?_
    rw [eval_bind₁, eval_bind₁, show (fun i => MvPolynomial.eval t (H i)) = fun i => residueElement (z i) from hzr.symm,
      ← hwr l, congrFun hwG l, hGH]
    have et : (fun j => gb (residueElement (z'' j))) = t := funext fun j => by rw [hz''r, hgbb]
    rw [show (fun i => gb (residueElement (w'' i))) = fun i => MvPolynomial.eval t (MvPolynomial.map gb (S.derivative C δ' i)) from
      funext fun i => by rw [hw''r i, map_eval_eq gb, et]]
  have hid : ∀ u l, MvPolynomial.eval (G u) (S.derivative C δ l) =
      G (fun i => MvPolynomial.eval u (S.derivative C δ' i)) l := by
    intro u l
    have h1 := congrArg (MvPolynomial.eval (fun i => gb (u i))) (hpoly l)
    rw [eval_bind₁, eval_bind₁] at h1
    have e1 : G u = fun i => MvPolynomial.eval (fun j => gb (u j)) (H i) := funext fun i => hGH u i
    have e2 : (fun i => gb (MvPolynomial.eval u (S.derivative C δ' i))) =
        fun i => MvPolynomial.eval (fun j => gb (u j)) (MvPolynomial.map gb (S.derivative C δ' i)) :=
      funext fun i => map_eval_eq gb u _
    rw [hGH, e1, e2]; exact h1
  have hG0 : G (fun _ => 0) = fun l => residueElement (z₀ l) := by
    have h1 := hG (z := 0) (fun l => by simp) hz₀ (fun h => by rw [S.exists_eval_eq_zero]; exact hgz h)
    rw [h1, show (fun l => residueElement ((0 : Fin m → P) l)) = fun _ => (0 : residue P) from funext fun l => by simp [reduction_zero]]
  have hD0 : ∀ l, MvPolynomial.eval (fun l => residueElement (z₀ l)) (S.derivative C δ l) = residueElement (z₀ l) := fun l => by
    rw [S.operator_apply_eq_self C _ hfix l, S.operator_one hA C]
  have hδ'0 : ∀ i, MvPolynomial.eval (fun _ => 0) (S.derivative C δ' i) = 0 := by
    have h1 : G (fun i => MvPolynomial.eval (fun _ => 0) (S.derivative C δ' i)) = G (fun _ => 0) := by
      funext l; rw [← hid, hG0, hD0]
    have h2 := congrArg G' h1
    rw [hGG', hGG'] at h2
    exact congrFun h2
  have hz0 : ∀ l, ‖(0 : Fin m → P) l‖ ≤ 1 := fun l => by simp
  have hδ'1 : δ' = 1 := by
    obtain ⟨w₁, hw₁1, -, hmov₁⟩ := S.cls2 δ' hδ'
    refine S.cls3 δ' hδ' (S.map_zero hA hw₁1 hmov₁ fun l => ?_)
    rw [S.map_restrict hA C hδ' hz0 hw₁1 hmov₁ l]
    rw [show (fun i => residueElement ((0 : Fin m → P) i)) = fun _ => (0 : residue P) from funext fun i => by simp [reduction_zero]]
    exact hδ'0 l
  subst hδ'1
  have hDid : ∀ v l, MvPolynomial.eval v (S.derivative C δ l) = v l := by
    intro v l
    have h1 := hid (G' v) l
    rw [hG'G] at h1
    rw [h1]
    have h2 : (fun i => MvPolynomial.eval (G' v) (S.derivative C 1 i)) = G' v := funext fun i => S.operator_one hA C _ i
    rw [h2, hG'G]
  obtain ⟨w₂, hw₂1, -, hmov₂⟩ := S.cls2 δ hδ
  refine S.cls3 δ hδ (S.map_zero hA hw₂1 hmov₂ fun l => ?_)
  rw [S.map_restrict hA C hδ hz0 hw₂1 hmov₂ l, hDid]
  simp [reduction_zero]

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
