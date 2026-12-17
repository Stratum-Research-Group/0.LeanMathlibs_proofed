import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.FibrationMap
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EtaleFibration
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra k P] {M : IntermediateField k K}

theorem isFibration_fibrationMap {p : ℕ} (η : K →ₐ[k] P) (Φ : M →ₐ[k] series n P) (hvc : IsValuationCompatible p (η.comp M.val) Φ)
    (hj : j + 1 ≤ n) (tb : Fin (j + 1) → M) (yv : valuationVector n (j + 1) → M) (B : IntermediateField k M)
    (hB : B = IntermediateField.adjoin k (Set.range fun m : Fin j => tb m.castSucc))
    (w β' : Fin (j + 1) → series (j + 1) P) (U u : Fin (j + 1) → PowerSeries P) (A : PowerSeries P)
    (lam : P) (hlam : lam ≠ 0) (hw0 : ∀ l, constantCoeff (w l) = 0)
    (honly : ∀ m, SupportedIn {m' : Fin n | (m' : ℕ) < j + 1} (Φ (tb m)))
    (hβ : ∀ m, AffineSemistableModels.coordinateValuation hj (Φ (tb m)) 0 = subst w (β' m))
    (hU : ∀ m, IntegralityCondition (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) = PowerSeries.C (constantCoeff (β' m)) +
      if m = Fin.last j then PowerSeries.C lam * PowerSeries.X else 0)
    (hleaf : IsLeaf w U u A)
    (hjac : (Matrix.of fun m l => coeff (Finsupp.single l 1) (β' m)).det ≠ 0)
    (t0 : Fin n → M) (hfib0 : IsFibration ⊥ t0 (η.comp M.val) Φ)
    (hdet : (Matrix.of fun a b : valuationVector n (j + 1) => coeff (Finsupp.single b.1 1) (Φ (yv a))).det ≠ 0)
    (hdisp : ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q),
      iso i → ∀ (σ' : Type) [Fintype σ'] (Ψ' : M →ₐ[k] MvPowerSeries σ' Q),
      IsContraction B (i.comp (η.comp M.val)) Ψ' → IntegralityCondition (displacement Ψ' (tb (Fin.last j)) (i lam))) :
    IsFibration B (fiberPoint hj (tb (Fin.last j)) yv) (η.comp M.val) (PsiModule Φ hj u (fun m => (hleaf.1 m).2)) ∧
      PsiModule Φ hj u (fun m => (hleaf.1 m).2) (tb (Fin.last j)) =
        C (η (tb (Fin.last j))) + C lam * embedding (basePoint hj) A := by
  classical
  have hu : ∀ m, PowerSeries.constantCoeff (u m) = 0 := fun m => (hleaf.1 m).2
  obtain ⟨hu', hAI, hA0, hAn, hA1, hlw, huniv⟩ := hleaf
  have hcc : ∀ m, constantCoeff (β' m) = η (tb m) := by
    intro m
    rw [← const_subst_zero hw0, ← hβ m, ← coeff_zero_eq_constantCoeff_apply]
    show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val 0) (Φ (tb m)) = _
    rw [Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, add_zero, coeff_zero_eq_constantCoeff_apply,
      hvc.const]
    rfl
  have hbase : ∀ m, PsiModule Φ hj u hu (tb m) = C (η (tb m)) +
      if m = Fin.last j then C lam * embedding (basePoint hj) A else 0 := by
    intro m
    rw [fibrationMap_base Φ hj u hu w β' U A lam hw0 (fun l => (hU l).2) hA0 hline hlw (tb m) m (honly m) (hβ m),
      hcc]
  have hs : PsiModule Φ hj u hu (tb (Fin.last j)) = C (η (tb (Fin.last j))) + C lam * embedding (basePoint hj) A := by
    rw [hbase, if_pos rfl]
  refine ⟨⟨⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩, ?_, ?_⟩, hs⟩
  · rw [fibrationMap_apply, const_subst_zero (reduction_const hj hu)]; exact hvc.const h
  · rw [fibrationMap_apply]
    exact norm_coeff_subst_le (reduction_const hj hu) (reduction_mem_integers hj fun m => (hu' m).1) (norm_nonneg _)
      (hvc.contr h) I
  · rw [hB] at hb
    refine algHom_eqOn_adjoin (PsiModule Φ hj u hu)
      ((IsScalarTower.toAlgHom k P (series (n - j) P)).comp (η.comp M.val)) _ ?_ b hb
    rintro _ ⟨m, rfl⟩
    rw [hbase, if_neg (Fin.castSucc_ne_last m), add_zero]
    simp [MvPowerSeries.algebraMap_apply]
  · exact fibrationMap_etale Φ hj u hu A lam _ hlam hA1 (tb (Fin.last j)) hs yv hdet
  · intro Q _ _ _ i hi σ' _ Ψ' hΨ'
    obtain ⟨τ0, hτ0, hΨτ⟩ := hfib0.univ Q i hi σ' Ψ'
      ⟨hΨ'.const, hΨ'.contr, fun b hb => hΨ'.cst b ((bot_le : (⊥ : IntermediateField k M) ≤ B) hb)⟩
    set a : Fin (j + 1) → MvPowerSeries σ' Q := fun l => τ0 (Fin.castLE hj l) with ha_def
    have ha0 : ∀ l, constantCoeff (a l) = 0 := fun l => (hτ0 _).2
    have haI : ∀ l, IntegralityCondition (a l) := fun l => (hτ0 _).1
    have hiw0 : ∀ l, constantCoeff (map (i : P →+* Q) (w l)) = 0 := by
      intro l; rw [constantCoeff_map, hw0, map_zero]
    have hΨa : ∀ m, Ψ' (tb m) =
        subst (fun l => subst a (map (i : P →+* Q) (w l))) (map (i : P →+* Q) (β' m)) := by
      intro m
      rw [hΨτ, subst_reindex (Fin.castLE hj) (Fin.castLE_injective hj) (fun l => (hτ0 l).2) _
        (map (i : P →+* Q) (AffineSemistableModels.coordinateValuation hj (Φ (tb m)) 0))]
      · rw [hβ m, map_subst (eval_zero hw0)]; exact comp_zero hiw0 ha0 _
      · intro I
        rw [coeff_map, coeff_map]
        show i (coeff (Finsupp.mapDomain (Fin.castLE hj) I + Finsupp.mapDomain Subtype.val 0) _) = _
        rw [Finsupp.mapDomain_zero, add_zero]; rfl
      · intro K hK x hx
        rw [coeff_map] at hK
        exact ⟨⟨x, honly m K (fun h0 => hK (by rw [h0, map_zero])) x hx⟩, Fin.ext rfl⟩
    set f := displacement Ψ' (tb (Fin.last j)) (i lam) with hf_def
    have hil : i lam ≠ 0 := by
      rw [← norm_ne_zero_iff, hi, norm_ne_zero_iff]; exact hlam
    have hcΨ : ∀ h, constantCoeff (Ψ' h) = i (η h) := fun h => hΨ'.const h
    have hf0 : constantCoeff f = 0 := by
      simp only [hf_def, displacement, smul_eq_C_mul, map_mul, map_sub, constantCoeff_C, hcΨ, sub_self,
        mul_zero]
    have hΨs : Ψ' (tb (Fin.last j)) = C (i (η (tb (Fin.last j)))) + C (i lam) * f := by
      rw [hf_def, displacement, hcΨ, ← smul_eq_C_mul, smul_smul, mul_inv_cancel₀ hil, one_smul]; ring
    have hfI : IntegralityCondition f := hdisp Q i hi σ' Ψ' hΨ'
    have hiU0 : ∀ l, constantCoeff (map (i : P →+* Q) (U l)) = 0 := by
      intro l; rw [constantCoeff_map]; rw [show constantCoeff (U l) = 0 from (hU l).2, map_zero]
    set cU : Fin (j + 1) → MvPowerSeries σ' Q :=
      fun l => subst (fun _ : Unit => f) (map (i : P →+* Q) (U l)) with hcU_def
    have hc0 : ∀ l, constantCoeff (cU l) = 0 := by
      intro l; rw [hcU_def]; dsimp only; rw [const_subst_zero (fun _ => hf0), hiU0]
    have hb0 : ∀ l, constantCoeff (subst a (map (i : P →+* Q) (w l))) = 0 := by
      intro l; rw [const_subst_zero ha0, hiw0]
    have hΨm : ∀ m, Ψ' (tb m) = C (i (η (tb m))) +
        if m = Fin.last j then C (i lam) * f else 0 := by
      intro m
      split_ifs with hm
      · subst hm; rw [hΨs]
      · rw [add_zero]
        obtain ⟨m', rfl⟩ := Fin.exists_castSucc_eq.2 hm
        have hmem : tb m'.castSucc ∈ B := by
          rw [hB]; exact IntermediateField.subset_adjoin _ _ ⟨m', rfl⟩
        rw [hΨ'.cst _ hmem]; rfl
    have hcUm : ∀ m, subst cU (map (i : P →+* Q) (β' m)) = C (i (η (tb m))) +
        if m = Fin.last j then C (i lam) * f else 0 := by
      intro m
      rw [hcU_def, ← comp_zero hiU0 (fun _ => hf0), ← map_subst (eval_zero fun l => (hU l).2), hline m, hcc m,
        map_add, powerSeries_C, map_C, subst_add (fun _ => hf0), subst_C]
      congr 1
      split_ifs
      · rw [map_mul, powerSeries_C, powerSeries_X, map_C, map_X, subst_mul (fun _ => hf0), subst_C,
          subst_X (eval_zero fun _ => hf0)]
        rfl
      · rw [map_zero, ← coe_substAlgHom (eval_zero fun _ => hf0), map_zero]
    have hbc : (fun l => subst a (map (i : P →+* Q) (w l))) = cU := by
      refine subst_injective (fun m => map (i : P →+* Q) (β' m) - C (i (constantCoeff (β' m))))
        (fun m => by rw [map_sub, constantCoeff_map, constantCoeff_C]; exact sub_self _) ?_ hb0 hc0 ?_
      · have e : (Matrix.of fun m l => coeff (Finsupp.single l 1)
            (map (i : P →+* Q) (β' m) - C (i (constantCoeff (β' m))))) =
            (i : P →+* Q).mapMatrix (Matrix.of fun m l => coeff (Finsupp.single l 1) (β' m)) := by
          ext m l
          simp [coeff_map, coeff_C, Finsupp.single_ne_zero]
        rw [e, ← RingHom.map_det, ← norm_ne_zero_iff]
        show ‖i _‖ ≠ 0
        rw [hi, norm_ne_zero_iff]; exact hjac
      · intro m
        rw [subst_sub hb0, subst_sub hc0, subst_C, subst_C, ← hΨa, hΨm, hcUm]
    obtain ⟨θ, hθI, hθ0, -, hθu⟩ := huniv Q (i : P →+* Q) hi σ' a f (fun m => ⟨haI m, ha0 m⟩) hfI hf0
      (fun m => by rw [congrFun hbc m]; rfl)
    set τ : Fin (n - j) → MvPowerSeries σ' Q :=
      fun l => if h : (l : ℕ) = 0 then θ else τ0 ⟨j + l, by omega⟩ with hτ_def
    have hτc : ∀ l, constantCoeff (τ l) = 0 := by
      intro l; rw [hτ_def]; dsimp only; split_ifs
      · exact hθ0
      · exact (hτ0 _).2
    refine ⟨τ, fun l => ?_, fun h => ?_⟩
    · rw [hτ_def]; dsimp only; split_ifs
      · exact ⟨hθI, hθ0⟩
      · exact hτ0 _
    have hir0 : ∀ m, constantCoeff (map (i : P →+* Q) (rho hj u m)) = 0 := by
      intro m; rw [constantCoeff_map, reduction_const hj hu, map_zero]
    rw [hΨτ, fibrationMap_apply, map_subst (eval_zero (reduction_const hj hu)), comp_zero hir0 hτc]
    congr 1
    funext m
    unfold rho
    split_ifs with hm
    · unfold embedding
      rw [map_subst (eval_zero fun _ => constantCoeff_X _),
        comp_zero (fun _ => by rw [constantCoeff_map, constantCoeff_X, map_zero]) hτc]
      simp only [map_X, subst_X (eval_zero hτc)]
      have hz : τ (basePoint hj) = θ := by rw [hτ_def]; exact dif_pos rfl
      rw [hz]
      have := hθu ⟨m, hm⟩
      rw [powerSeries_subst] at this
      exact this
    · rw [map_X, subst_X (eval_zero hτc), hτ_def]
      dsimp only
      rw [dif_neg (show ¬ ((m : ℕ) - j = 0) by omega)]
      congr 1; apply Fin.ext; show (m : ℕ) = j + ((m : ℕ) - j); omega

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EtaleFibration
