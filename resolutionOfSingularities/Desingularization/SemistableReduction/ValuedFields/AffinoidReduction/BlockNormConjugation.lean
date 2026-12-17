import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockDiagonalEvaluation
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConjugacyPartitions
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type u} [Field k] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {n j : ℕ}

lemma bdd_blockDiagonal (hj : j ≤ n) [CompleteSpace Q] {a : Fin j → Q} (ha : IsInDomain a) {r : ℕ} (c : Fin r → Q)
    (F : Fin r → series n Q) (hF : ∀ s, IsBounded (F s)) : IsBounded (∑ s, c s • AffineSemistableModels.fiberAt hj a (F s)) :=
  hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ (bdd_fiber hj ha (hF s))

lemma point_injective {σ : Fin j → series j Q} [CompleteSpace Q] (hσ : IsAutomorphism σ) {x y : Fin j → Q} (hx : IsInDomain x)
    (hy : IsInDomain y) (h : (fun m => evalAt x (σ m)) = fun m => evalAt y (σ m)) : x = y := by
  obtain ⟨σi, hσi, hd1, -⟩ := isAutomorphism_inv hσ
  have e1 := point_comp hσi hσ hd1 hx
  have e2 := point_comp hσi hσ hd1 hy
  rw [← e1, ← e2, h]

theorem blockNorm_conj (hQ : LargeAction k Q) (hj : j ≤ n) {τ : Fin n → series n Q} (hτ : IsAutomorphism τ)
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) {σ : Fin j → series j Q} (hσ : IsAutomorphism σ)
    (hτσ : ∀ m, τ (Fin.castLE hj m) = AffineSemistableModels.chartLift hj (σ m)) (g : Q ≃ₐ[k] Q) (hg : iso g) {r : ℕ}
    (F F' : Fin r → series n Q) (hF : ∀ s, IsBounded (F s))
    (hFF : ∀ s, F' s = subst τ (map (g : Q →+* Q) (F s))) (c : Fin r → Q) {a : Fin j → Q} (ha : IsInDomain a) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • AffineSemistableModels.fiberAt hj a (F' s)) =
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, g.symm (c s) • AffineSemistableModels.fiberAt hj (fun m => g.symm (evalAt a (σ m))) (F s)) := by
  haveI := completeSpace_of_sphericallyComplete hQ.sph
  have hgs := equiv_symm g hg
  have hF' : ∀ s, IsBounded (F' s) := fun s => by
    rw [hFF s]; exact bdd_subst_map hτ hτ0 g hg (hF s)
  have hsa : IsInDomain fun m => evalAt a (σ m) := mem_domain_twist hσ ha
  have has : IsInDomain fun m => g.symm (evalAt a (σ m)) := fun m => by rw [hgs]; exact hsa m
  have hB1 := bdd_blockDiagonal hj ha c F' hF'
  have hB2 := bdd_blockDiagonal hj has (fun s => g.symm (c s)) F hF
  apply le_antisymm
  · refine supNorm_le_of_forall_point hQ hB1 hB2 fun b hb =>
      ⟨fun l => g.symm (evalAt (point a b) (τ l.1)), fun l => ?_, ?_⟩
    · rw [hgs]; exact mem_domain_twist hτ (point_mem_domain ha hb) _
    · rw [eval_blockDiagonal hj hτ hτ0 hσ hτσ g hg F F' hF hFF c ha hb, hg]
  · refine supNorm_le_of_forall_point hQ hB2 hB1 fun bs hbs => ?_
    obtain ⟨τi, hτi, -, hc2⟩ := isAutomorphism_inv hτ
    set x : Fin n → Q := point (fun m => evalAt a (σ m)) (fun l : valuationVector n j => g (bs l)) with hxdef
    have hx : IsInDomain x := point_mem_domain hsa fun l => by rw [hg]; exact hbs l
    set q : Fin n → Q := fun m => evalAt x (τi m) with hqdef
    have hq : IsInDomain q := mem_domain_twist hτi hx
    have hqx : (fun m => evalAt q (τ m)) = x := point_comp hτ hτi hc2 hx
    have hqs := point_sumElim hj q
    set qb : Fin j → Q := fun m => q (Fin.castLE hj m)
    set qv : valuationVector n j → Q := fun l => q l.1
    have hqb : IsInDomain qb := fun m => hq _
    have hqv : ∀ l, ‖qv l‖ < 1 := fun l => hq _
    have hbase : qb = a := by
      refine point_injective hσ hqb ha (funext fun m => ?_)
      have h1 := congrFun hqx (Fin.castLE hj m)
      rw [hqs, hτσ, eval_lift_point hj hqb hqv (hσ.1 m).1.isBounded, hxdef, point_base] at h1
      exact h1
    refine ⟨qv, hqv, ?_⟩
    rw [eval_blockDiagonal hj hτ hτ0 hσ hτσ g hg F F' hF hFF c ha hqv, hg]
    apply le_of_eq
    congr 2
    funext l
    have h1 := congrFun hqx l.1
    rw [hqs, hxdef, point_translate] at h1
    rw [← hbase, h1, AlgEquiv.symm_apply_apply]

end

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] {p n j : ℕ} {t : Fin n → K} {η η' : K →ₐ[k] Q}

lemma bdd_changeOfVariables (S : ChartPredatum p η t j) (h : S.M) : IsBounded (S.Φ h) := ⟨_, S.vc.contr h⟩

lemma bdd_translationCoeffs (S : ChartPredatum p η t j) (hj : j ≤ n) (m : Fin j) : IsBounded (AffineSemistableModels.beta S hj m) := by
  obtain ⟨C, hC⟩ := bdd_changeOfVariables S ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  exact ⟨C, fun J => hC _⟩

theorem conj_related (hQ : LargeAction k Q) (hj : j ≤ n) (S : ChartPredatum p η t j) (S' : ChartPredatum p η' t j) (hM : S'.M = S.M)
    (g : Q ≃ₐ[k] Q) (hg : iso g) {τ : Fin n → series n Q} (hτ : autIdentityComponent τ) {σ : Fin j → series j Q}
    (hσ : autIdentityComponent σ) (hτσ : ∀ m, τ (Fin.castLE hj m) = AffineSemistableModels.chartLift hj (σ m))
    (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = subst τ (map (g : Q →+* Q) (S.Φ h)))
    (hβ : ∀ m, AffineSemistableModels.beta S' hj m = subst σ (map (g : Q →+* Q) (AffineSemistableModels.beta S hj m))) :
    ∀ κ a a', IsInDomain a → IsInDomain a' → (AffineSemistableModels.IsRelated S' hj κ a a' ↔
      AffineSemistableModels.IsRelated S hj κ (fun m => g.symm (evalAt a (σ m))) fun m => g.symm (evalAt a' (σ m))) := by
  haveI := completeSpace_of_sphericallyComplete hQ.sph
  have hgs := equiv_symm g hg
  intro κ a a' ha ha'
  have hs : ∀ x : Fin j → Q, IsInDomain x → IsInDomain fun m => g.symm (evalAt x (σ m)) := fun x hx m => by
    rw [hgs]; exact mem_domain_twist hσ.1 hx m
  have hinj : ∀ x y : Fin j → Q, IsInDomain x → IsInDomain y →
      ((fun m => g.symm (evalAt x (σ m))) = (fun m => g.symm (evalAt y (σ m))) ↔ x = y) := by
    intro x y hx hy
    refine ⟨fun h => point_injective hσ.1 hx hy (funext fun m => ?_), fun h => h ▸ rfl⟩
    have := congrFun h m
    exact g.symm.injective this
  have hev : ∀ x : Fin j → Q, IsInDomain x → ∀ m, evalAt x (AffineSemistableModels.beta S' hj m) =
      g (evalAt (fun m => g.symm (evalAt x (σ m))) (AffineSemistableModels.beta S hj m)) := by
    intro x hx m
    have hsx := hs x hx
    rw [hβ, ← SeriesComposition.comp_eq_subst hσ.2, eval_comp hσ.1 hx (bdd_map g hg (bdd_translationCoeffs S hj m))]
    show _ = (g : Q →+* Q) _
    rw [← eval_map (g : Q →+* Q) hg hsx (bdd_translationCoeffs S hj m)]
    congr 1; funext m'; simp
  have hpair : AffineSemistableModels.pairing S' hj a a' ↔ AffineSemistableModels.pairing S hj (fun m => g.symm (evalAt a (σ m)))
      (fun m => g.symm (evalAt a' (σ m))) := by
    unfold AffineSemistableModels.pairing
    simp only [ha, ha', hs a ha, hs a' ha', true_and, hev a ha, hev a' ha']
    exact forall_congr' fun m => g.injective.eq_iff
  let toS : S'.M → S.M := fun x => ⟨x, hM ▸ x.2⟩
  let toS' : S.M → S'.M := fun x => ⟨x, hM.symm ▸ x.2⟩
  have hbl : ∀ x : Fin j → Q, IsInDomain x → ∀ (r : ℕ) (c : Fin r → Q) (h : Fin r → S'.M),
      AffineSemistableModels.blockBound S' hj x c h = AffineSemistableModels.blockBound S hj (fun m => g.symm (evalAt x (σ m)))
        (fun s => g.symm (c s)) (fun s => toS (h s)) := by
    intro x hx r c h
    exact blockNorm_conj hQ hj hτ.1 hτ.2 hσ.1 hτσ g hg (fun s => S.Φ (toS (h s))) (fun s => S'.Φ (h s))
      (fun s => bdd_changeOfVariables S _) (fun s => hΦ _ _ rfl) c hx
  cases κ with
  | top =>
    show (IsInDomain a ∧ a = a') ↔ (IsInDomain _ ∧ _ = _)
    rw [hinj a a' ha ha']
    simp [ha, hs a ha]
  | flat => exact hpair
  | inv =>
    show (AffineSemistableModels.pairing S' hj a a' ∧ _) ↔ (AffineSemistableModels.pairing S hj _ _ ∧ _)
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
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConjugacyPartitions
