import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.SpecializationZero
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.BasePolynomialRoots
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y}

theorem action_apply [Fact p.Prime] [CharP k p] (Z : InitialData W) (horth : Y.T.toReductionSetting.orthogonalComplement)
    (χ : Fin (j + 1) → series (j + 1) Z.E.Q) (hχA : autIdentityComponent χ)
    (hχ : ∀ l, specializationZero Z l = specializationOf (fun l' => map (Z.E.i : P →+* Z.E.Q) (Y.T.st l'))
      (fun l' => map (Z.E.i : P →+* Z.E.Q) (W.φ l')) χ l)
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (htay' : ∀ m, Y.tay' (tt m) = Y.β' m)
    (hspan : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial tt I * c I ^ p)
    (E : FieldExtensionData k Z.E.Q) (g : E.Q ≃ₐ[k] E.Q) (hg : IsIsoOver (Set.range fun h => E.i (Z.E.i (η h))) g) :
    ∃ (τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) E.Q) (σ : Fin (j + 1) → series (j + 1) E.Q),
      (∀ m, IntegralityCondition (τ m) ∧ constantCoeff (τ m) = 0) ∧
      ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 ∧ IsAutomorphism σ ∧
      (∀ i, constantCoeff (σ i) = 0) ∧
      (∀ (h : K) (x : Z.N), (x : Z.E.Q) = Z.E.i (η h) →
        subst τ (map ((g : E.Q →+* E.Q).comp (E.i : Z.E.Q →+* E.Q)) (Z.taylorExpansion x)) = map (E.i : Z.E.Q →+* E.Q) (Z.taylorExpansion x)) ∧
      (∀ l, subst τ (map ((g : E.Q →+* E.Q).comp (E.i : Z.E.Q →+* E.Q)) (specializationZero Z l)) =
        subst (fun l' => map (E.i : Z.E.Q →+* E.Q) (specializationZero Z l')) (σ l)) ∧
      (∀ (x : Z.N) (c' : Y.T.K'), (c' : P) = η (pointSection t hj) → (x : Z.E.Q) = Z.κ c' →
        subst τ (map ((g : E.Q →+* E.Q).comp (E.i : Z.E.Q →+* E.Q)) (Z.taylorExpansion x)) - C (g (E.i x)) =
          map (E.i : Z.E.Q →+* E.Q) (Z.taylorExpansion x - C (x : Z.E.Q))) := by
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  haveI : CompleteSpace E.Q := completeSpace_of_sphericallyComplete E.big.sph
  obtain ⟨τ₀, σ₀, hτ₀, hdet₀, hσ₀, hσ₀0, htay₀, hst₀⟩ := Y.T.act (extensionComp Z.E E) g hg
  have hbeta := betaMap_eq_self (extensionComp Z.E E) g τ₀ σ₀ hτ₀ hσ₀ hσ₀0 htay₀ hst₀ (orthogonal_one horth _) hg.1 tt htt htay'
  let ei : P →+* Z.E.Q := (Z.E.i : P →+* Z.E.Q)
  let g'' : Z.E.Q →+* E.Q := (g : E.Q →+* E.Q).comp (E.i : Z.E.Q →+* E.Q)
  let e₁ : P →+* E.Q := (E.i : Z.E.Q →+* E.Q).comp ei
  let g₁ : P →+* E.Q := g''.comp ei
  change ∀ m, subst σ₀ (map g₁ (Y.β' m)) = map e₁ (Y.β' m) at hbeta
  change ∀ i, subst τ₀ (map g₁ (Y.T.st i)) = subst (fun i' => map e₁ (Y.T.st i')) (σ₀ i) at hst₀
  change ∀ h, subst τ₀ (map g₁ (Y.T.taylorExpansion ⟨η h, Y.T.L_le h⟩)) = map e₁ (Y.T.taylorExpansion ⟨η h, Y.T.L_le h⟩) at htay₀
  have hgi : ∀ x, ‖g x‖ = ‖x‖ := hg.1
  have hg''i : ∀ x, ‖g'' x‖ = ‖x‖ := fun x => by show ‖g (E.i x)‖ = _; rw [hgi, E.iso]
  have hg₁i : ∀ x, ‖g₁ x‖ = ‖x‖ := fun x => by show ‖g (E.i (Z.E.i x))‖ = _; rw [hgi, E.iso, Z.E.iso]
  have he₁i : ∀ x, ‖e₁ x‖ = ‖x‖ := fun x => by show ‖E.i (Z.E.i x)‖ = _; rw [E.iso, Z.E.iso]
  have hlam0 : (W.lam : P) ≠ 0 := fun h => W.lam_mem.2 (Subtype.ext h)
  have hlam : g₁ (W.lam : P) ≠ 0 := fun h => hlam0 ((map_eq_zero_iff g₁ g₁.injective).1 h)
  set c : E.Q := e₁ (W.lam : P) / g₁ (W.lam : P) with hc
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_div]
    have : ‖g₁ (W.lam : P)‖ = ‖e₁ (W.lam : P)‖ := by rw [hg₁i, he₁i]
    rw [this, div_self]
    rw [Ne, norm_eq_zero]; exact fun h => hlam0 ((map_eq_zero_iff e₁ e₁.injective).1 h)
  have hflow := flow_eq_self W g₁ e₁ σ₀ hσ₀0 hbeta hlam tt htay' hspan
  have hτ₀0 : ∀ m, constantCoeff (τ₀ m) = 0 := fun m => (hτ₀ m).2
  have hτc : ∀ v, constantCoeff (tauSpecialization τ₀ c v) = 0 := translation_constantCoeff hτ₀0
  have hsτ : HasSubst (tauSpecialization τ₀ c) := hasSubst_of_constantCoeff_zero hτc
  have heχ : autIdentityComponent fun m => map (E.i : Z.E.Q →+* E.Q) (χ m) :=
    ⟨QuotientAdmissibility.isAutomorphism_map _ E.iso hχA.1, fun m => by rw [constantCoeff_map, hχA.2, map_zero]⟩
  obtain ⟨G, hGA, hG0, hG1, -⟩ := automorphism_rightInverse heχ
  have hgχA : IsAutomorphism fun m => map g'' (χ m) := QuotientAdmissibility.isAutomorphism_map _ hg''i hχA.1
  have hgχ0 : ∀ m, constantCoeff (map g'' (χ m)) = 0 := fun m => by rw [constantCoeff_map, hχA.2, map_zero]
  have hsσ₀ : HasSubst σ₀ := hasSubst_of_constantCoeff_zero hσ₀0
  have hsG : HasSubst G := hasSubst_of_constantCoeff_zero hG0
  have heχ0 := heχ.2
  have hseχ : HasSubst fun m => map (E.i : Z.E.Q →+* E.Q) (χ m) := hasSubst_of_constantCoeff_zero heχ0
  let σ : Fin (j + 1) → series (j + 1) E.Q := fun l => subst G (subst σ₀ (map g'' (χ l)))
  have hσ0 : ∀ l, constantCoeff (σ l) = 0 := fun l =>
    constantCoeff_subst_eq_zero hsG hG0 (constantCoeff_subst_eq_zero hsσ₀ hσ₀0 (hgχ0 l))
  have hσA : IsAutomorphism σ := by
    have e : σ = ConstantDisplacement.comp G (ConstantDisplacement.comp σ₀ fun m => map g'' (χ m)) := by
      funext l
      simp only [σ, ConstantDisplacement.comp, comp_eq_subst hσ₀0, comp_eq_subst hG0]
    rw [e]
    exact FlatTower.isAutomorphism_comp hGA (FlatTower.isAutomorphism_comp hσ₀ hgχA)
  have hS0 : ∀ l, constantCoeff (Y.T.st l) = 0 := constantCoeff_standardFormY
  have hφ0 : ∀ l, constantCoeff (W.φ l) = 0 := fun l => (W.flow.1 l).2
  have htayZ : ∀ h, subst (tauSpecialization τ₀ c) (map g'' (relabel (map ei (Y.T.taylorExpansion ⟨η h, Y.T.L_le h⟩)))) =
      map (E.i : Z.E.Q →+* E.Q) (relabel (map ei (Y.T.taylorExpansion ⟨η h, Y.T.L_le h⟩))) := by
    intro h
    rw [map_reindex, map_reindex, map_map, map_map, subst_reindex hsτ hτ₀0 (fun m => rfl)]
    exact congrArg relabel (htay₀ h)
  refine ⟨tauSpecialization τ₀ c, σ, fun m => ⟨translation_isIntegral (fun m => (hτ₀ m).1) hc1.le m, hτc m⟩, ?_, hσA, hσ0, ?_, ?_, ?_⟩
  · rw [translation_det, hdet₀, hc1, one_mul]
  · intro h x hx
    have h1 := Z.tay₀ ⟨η h, Y.T.L_le h⟩ x hx
    change Z.taylorExpansion x = relabel (map ei (Y.T.taylorExpansion ⟨η h, Y.T.L_le h⟩)) at h1
    rw [h1]; exact htayZ h
  · intro l
    have hS0i : ∀ l, constantCoeff (map ei (Y.T.st l)) = 0 := fun l => by rw [constantCoeff_map, hS0, map_zero]
    have hφ0i : ∀ l, constantCoeff (map ei (W.φ l)) = 0 := fun l => by rw [constantCoeff_map, hφ0, map_zero]
    have hR : ∀ l', map (E.i : Z.E.Q →+* E.Q) (specializationZero Z l') = specializationOf (fun l => map e₁ (Y.T.st l))
        (fun l => map e₁ (W.φ l)) (fun m => map (E.i : Z.E.Q →+* E.Q) (χ m)) l' := by
      intro l'; rw [hχ, map_standardFormOf _ hS0i hφ0i]; simp only [map_map]; rfl
    have hL : map g'' (specializationZero Z l) = specializationOf (fun l => map g₁ (Y.T.st l))
        (fun l => map g₁ (W.φ l)) (fun m => map g'' (χ m)) l := by
      rw [hχ, map_standardFormOf _ hS0i hφ0i]; simp only [map_map]; rfl
    have hS1 : ∀ l, constantCoeff (map g₁ (Y.T.st l)) = 0 := fun l => by rw [constantCoeff_map, hS0, map_zero]
    have hS2 : ∀ l, constantCoeff (map e₁ (Y.T.st l)) = 0 := fun l => by rw [constantCoeff_map, hS0, map_zero]
    have hφ1 : ∀ l, constantCoeff (map g₁ (W.φ l)) = 0 := fun l => by rw [constantCoeff_map, hφ0, map_zero]
    have hφ2 : ∀ l, constantCoeff (map e₁ (W.φ l)) = 0 := fun l => by rw [constantCoeff_map, hφ0, map_zero]
    rw [hL, funext hR, subst_translation_standardFormOf (tauSpecialization τ₀ c) τ₀ c hτ₀0 hτc (fun m => rfl) rfl hS1 hS2 hσ₀0 hst₀
      hφ1 hφ2 (fun l => congrFun hflow l) _ hgχ0 l]
    have hsP2 : HasSubst (psi fun l => map e₁ (Y.T.st l)) := hasSubst_of_constantCoeff_zero (constantCoeff_substHom hS2)
    have hsGe : HasSubst fun m => subst (psi fun l => map e₁ (Y.T.st l)) (map e₁ (W.φ m)) :=
      hasSubst_of_constantCoeff_zero fun m => constantCoeff_subst_eq_zero hsP2 (constantCoeff_substHom hS2) (hφ2 m)
    have hR2 : specializationOf (fun l => map e₁ (Y.T.st l)) (fun l => map e₁ (W.φ l))
        (fun m => map (E.i : Z.E.Q →+* E.Q) (χ m)) = fun l' =>
          subst (fun m => subst (psi fun l => map e₁ (Y.T.st l)) (map e₁ (W.φ m)))
            (map (E.i : Z.E.Q →+* E.Q) (χ l')) := rfl
    rw [hR2, ← subst_comp_subst_apply hsσ₀ hsGe, ← subst_comp_subst_apply hseχ hsGe]
    congr 1
    simp only [σ]
    rw [subst_comp_subst_apply hsG hseχ, funext hG1, subst_self]
    rfl
  · intro x c' hc' hx
    have hks := taylor_kappa Z x c' hc' hx
    set A := relabel (map ei (Y.T.taylorExpansion ⟨η (pointSection t hj), Y.T.L_le _⟩)) with hA
    have e1 : Z.taylorExpansion x = A - C (Z.E.i (η (pointSection t hj))) - C (Z.E.i (W.lam : P)) * X (Sum.inr 0) +
        C (x : Z.E.Q) := by rw [← hks]; ring
    have hfix : g (E.i (Z.E.i (η (pointSection t hj)))) = E.i (Z.E.i (η (pointSection t hj))) := hg.2 _ ⟨_, rfl⟩
    rw [hks, e1]
    simp only [map_add, map_sub, map_mul, map_C, map_X]
    rw [← coe_substAlgHom (R := E.Q) hsτ]
    simp only [map_add, map_sub, map_mul]
    rw [coe_substAlgHom, htayZ, subst_C, subst_C, subst_C, subst_X hsτ]
    simp only [tauSpecialization, Sum.elim_inr]
    have hgx : g'' (Z.E.i (W.lam : P)) * c = e₁ (W.lam : P) := by
      rw [hc]; exact mul_div_cancel₀ _ hlam
    have hgs : g'' (Z.E.i (η (pointSection t hj))) = E.i (Z.E.i (η (pointSection t hj))) := hfix
    rw [hgs, ← mul_assoc, ← map_mul, hgx]
    have h5 : ((g : E.Q →+* E.Q).comp (E.i : Z.E.Q →+* E.Q)) (x : Z.E.Q) = g'' (x : Z.E.Q) := rfl
    have h6 : e₁ (W.lam : P) = E.i (Z.E.i (W.lam : P)) := rfl
    have h7 : g (E.i (x : Z.E.Q)) = g'' (x : Z.E.Q) := rfl
    have h8 : (E.i : Z.E.Q →+* E.Q) (Z.E.i (W.lam : P)) = E.i (Z.E.i (W.lam : P)) := rfl
    have h9 : (E.i : Z.E.Q →+* E.Q) (Z.E.i (η (pointSection t hj))) = E.i (Z.E.i (η (pointSection t hj))) := rfl
    rw [h5, h6, h7, h8, h9, hA]
    ring

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
