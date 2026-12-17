import Desingularization.LogResolution.OrthonormalFrames.FiberSupNorm
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {n j : ℕ}

lemma hasBoundedCoeffs_sum_smul_fiberAt (hj : j ≤ n) [CompleteSpace Q] {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {r : ℕ} (c : Fin r → Q)
    (F : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hF : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F s)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • DeckTransformations.restrictToFiberAt hj a (F s)) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_fiberAt hj ha (hF s))

lemma eq_of_evalTsum_eq_of_isPolydiscAutomorphism {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} [CompleteSpace Q] (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) {x y : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x)
    (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) (h : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (σ m)) = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum y (σ m)) : x = y := by
  obtain ⟨σi, hσi, hd1, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hσ
  have e1 := evalTsum_evalTsum_eq_self_of_comp_eq_X hσi hσ hd1 hx
  have e2 := evalTsum_evalTsum_eq_self_of_comp_eq_X hσi hσ hd1 hy
  rw [← e1, ← e2, h]

theorem supNorm_sum_smul_fiberAt_subst_map (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) (hj : j ≤ n) {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ)
    (hτσ : ∀ m, τ (Fin.castLE hj m) = DeckTransformations.baseToAll hj (σ m)) (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) {r : ℕ}
    (F F' : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hF : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F s))
    (hFF : ∀ s, F' s = subst τ (map (g : Q →+* Q) (F s))) (c : Fin r → Q) {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • DeckTransformations.restrictToFiberAt hj a (F' s)) =
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g.symm (c s) • DeckTransformations.restrictToFiberAt hj (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m))) (F s)) := by
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have hgs := isIsometric_symm g hg
  have hF' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F' s) := fun s => by
    rw [hFF s]; exact hasBoundedCoeffs_subst_map hτ hτ0 g hg (hF s)
  have hsa : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m) := inOpenUnitPolydisc_evalTsum hσ ha
  have has : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)) := fun m => by rw [hgs]; exact hsa m
  have hB1 := hasBoundedCoeffs_sum_smul_fiberAt hj ha c F' hF'
  have hB2 := hasBoundedCoeffs_sum_smul_fiberAt hj has (fun s => g.symm (c s)) F hF
  apply le_antisymm
  · refine supNorm_le_of_forall_exists_norm_evalTsum_le hQ hB1 hB2 fun b hb =>
      ⟨fun l => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ l.1)), fun l => ?_, ?_⟩
    · rw [hgs]; exact inOpenUnitPolydisc_evalTsum hτ (norm_gluePoint_lt_one ha hb) _
    · rw [evalTsum_sum_smul_fiberAt_subst_map hj hτ hτ0 hσ hτσ g hg F F' hF hFF c ha hb, hg]
  · refine supNorm_le_of_forall_exists_norm_evalTsum_le hQ hB2 hB1 fun bs hbs => ?_
    obtain ⟨τi, hτi, -, hc2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
    set x : Fin n → Q := gluePoint (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)) (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => g (bs l)) with hxdef
    have hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := norm_gluePoint_lt_one hsa fun l => by rw [hg]; exact hbs l
    set q : Fin n → Q := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (τi m) with hqdef
    have hq : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc q := inOpenUnitPolydisc_evalTsum hτi hx
    have hqx : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum q (τ m)) = x := evalTsum_evalTsum_eq_self_of_comp_eq_X hτ hτi hc2 hx
    have hqs := eq_gluePoint_castLE hj q
    set qb : Fin j → Q := fun m => q (Fin.castLE hj m)
    set qv : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q := fun l => q l.1
    have hqb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc qb := fun m => hq _
    have hqv : ∀ l, ‖qv l‖ < 1 := fun l => hq _
    have hbase : qb = a := by
      refine eq_of_evalTsum_eq_of_isPolydiscAutomorphism hσ hqb ha (funext fun m => ?_)
      have h1 := congrFun hqx (Fin.castLE hj m)
      rw [hqs, hτσ, evalTsum_gluePoint_baseToAll hj hqb hqv (hσ.1 m).1.hasBoundedCoeffs, hxdef, gluePoint_castLE] at h1
      exact h1
    refine ⟨qv, hqv, ?_⟩
    rw [evalTsum_sum_smul_fiberAt_subst_map hj hτ hτ0 hσ hτσ g hg F F' hF hFF c ha hqv, hg]
    apply le_of_eq
    congr 2
    funext l
    have h1 := congrFun hqx l.1
    rw [hqs, hxdef, gluePoint_apply_val] at h1
    rw [← hbase, h1, AlgEquiv.symm_apply_apply]

end

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] {p n j : ℕ} {t : Fin n → K} {η η' : K →ₐ[k] Q}

lemma hasBoundedCoeffs_seriesMap (S : TangentModelData p η t j) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ h) := ⟨_, S.vc.contr h⟩

lemma hasBoundedCoeffs_baseMap (S : TangentModelData p η t j) (hj : j ≤ n) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.baseMap S hj m) := by
  obtain ⟨C, hC⟩ := hasBoundedCoeffs_seriesMap S ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  exact ⟨C, fun J => hC _⟩

theorem quotientRel_iff_of_subst_map (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) (hj : j ≤ n) (S : TangentModelData p η t j) (S' : TangentModelData p η' t j) (hM : S'.M = S.M)
    (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hτ : IsAutFixingOrigin τ) {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hσ : IsAutFixingOrigin σ) (hτσ : ∀ m, τ (Fin.castLE hj m) = DeckTransformations.baseToAll hj (σ m))
    (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = subst τ (map (g : Q →+* Q) (S.Φ h)))
    (hβ : ∀ m, DeckTransformations.baseMap S' hj m = subst σ (map (g : Q →+* Q) (DeckTransformations.baseMap S hj m))) :
    ∀ κ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (DeckTransformations.QuotientRel S' hj κ a a' ↔
      DeckTransformations.QuotientRel S hj κ (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m))) fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a' (σ m))) := by
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have hgs := isIsometric_symm g hg
  intro κ a a' ha ha'
  have hs : ∀ x : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum x (σ m)) := fun x hx m => by
    rw [hgs]; exact inOpenUnitPolydisc_evalTsum hσ.1 hx m
  have hinj : ∀ x y : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y →
      ((fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum x (σ m))) = (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ m))) ↔ x = y) := by
    intro x y hx hy
    refine ⟨fun h => eq_of_evalTsum_eq_of_isPolydiscAutomorphism hσ.1 hx hy (funext fun m => ?_), fun h => h ▸ rfl⟩
    have := congrFun h m
    exact g.symm.injective this
  have hev : ∀ x : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (DeckTransformations.baseMap S' hj m) =
      g (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum x (σ m))) (DeckTransformations.baseMap S hj m)) := by
    intro x hx m
    have hsx := hs x hx
    rw [hβ, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hσ.2, evalTsum_comp hσ.1 hx (hasBoundedCoeffs_map_of_isIsometric g hg (hasBoundedCoeffs_baseMap S hj m))]
    show _ = (g : Q →+* Q) _
    rw [← evalTsum_map (g : Q →+* Q) hg hsx (hasBoundedCoeffs_baseMap S hj m)]
    congr 1; funext m'; simp
  have hpair : DeckTransformations.SameBetaValues S' hj a a' ↔ DeckTransformations.SameBetaValues S hj (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)))
      (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a' (σ m))) := by
    unfold DeckTransformations.SameBetaValues
    simp only [ha, ha', hs a ha, hs a' ha', true_and, hev a ha, hev a' ha']
    exact forall_congr' fun m => g.injective.eq_iff
  let toS : S'.M → S.M := fun x => ⟨x, hM ▸ x.2⟩
  let toS' : S.M → S'.M := fun x => ⟨x, hM.symm ▸ x.2⟩
  have hbl : ∀ x : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → ∀ (r : ℕ) (c : Fin r → Q) (h : Fin r → S'.M),
      DeckTransformations.blockNorm S' hj x c h = DeckTransformations.blockNorm S hj (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum x (σ m)))
        (fun s => g.symm (c s)) (fun s => toS (h s)) := by
    intro x hx r c h
    exact supNorm_sum_smul_fiberAt_subst_map hQ hj hτ.1 hτ.2 hσ.1 hτσ g hg (fun s => S.Φ (toS (h s))) (fun s => S'.Φ (h s))
      (fun s => hasBoundedCoeffs_seriesMap S _) (fun s => hΦ _ _ rfl) c hx
  cases κ with
  | top =>
    show (Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ a = a') ↔ (Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc _ ∧ _ = _)
    rw [hinj a a' ha ha']
    simp [ha, hs a ha]
  | flat => exact hpair
  | inv =>
    show (DeckTransformations.SameBetaValues S' hj a a' ∧ _) ↔ (DeckTransformations.SameBetaValues S hj _ _ ∧ _)
    rw [hpair]
    refine and_congr_right fun _ => ⟨fun H r c h => ?_, fun H r c h => ?_⟩
    · have e1 := hbl a ha r (fun s => g (c s)) (fun s => toS' (h s))
      have e2 := hbl a' ha' r (fun s => g (c s)) (fun s => toS' (h s))
      simp only [AlgEquiv.symm_apply_apply] at e1 e2
      have ee : (fun s => toS (toS' (h s))) = h := funext fun s => rfl
      rw [ee] at e1 e2
      rw [← e1, ← e2]
      exact H r _ _
    · rw [hbl a ha, hbl a' ha']
      exact H r _ _

end
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
