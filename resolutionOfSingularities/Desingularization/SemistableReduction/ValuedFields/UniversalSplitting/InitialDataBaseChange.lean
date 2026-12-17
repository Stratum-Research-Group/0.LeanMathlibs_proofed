import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ExtensionCoefficients
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.BaseChangePullback
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} (Z : InitialData W) (E' : FieldExtensionData k Z.E.Q)

noncomputable def initialDataBaseChange : InitialData W :=
  haveI : CompleteSpace Z.E.Q := completeSpace_of_sphericallyComplete Z.E.big.sph
  { E := extensionCoefficients Z E'
    N₀ := Z.N₀.map (E'.i : Z.E.Q →+* E'.Q)
    N₀_eq := by rw [Z.N₀_eq, Subfield.map_map]; rfl
    N := Z.N.map (E'.i : Z.E.Q →+* E'.Q)
    Z := seriesFieldMap (index_eq_self Z E') Z.Z
    small := by
      have h1 := card_residueClasses_le (E'.i : Z.E.Q →+* E'.Q) (index_eq_self Z E')
      refine ⟨?_, lt_of_lt_of_le Z.small.2 h1⟩
      have h2 : Cardinal.mk ((Z.N.map (E'.i : Z.E.Q →+* E'.Q) : Subfield E'.Q) : Set E'.Q) =
          Cardinal.mk (Z.N : Set Z.E.Q) := by
        rw [Subfield.coe_map]
        exact Cardinal.mk_image_eq (RingHom.injective (E'.i : Z.E.Q →+* E'.Q))
      rw [h2]; exact lt_of_lt_of_le Z.small.1 h1
    b₀ := baseChangeEquiv (E'.i : Z.E.Q →+* E'.Q) Z.N Z.b₀
    b₀_eq := fun f hf => by
      show (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullback (index_eq_self Z E') Z.N₀ f)) = _
      rw [Z.b₀_eq _ (by simp only [pullback, hf, PowerSeries.map_X])]; rfl
    κ := RingHom.comp (E'.i : Z.E.Q →+* E'.Q) Z.κ
    κ_eq := fun x f hf => by
      show (E'.i : Z.E.Q →+* E'.Q) (Z.κ x) =
        (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullback (index_eq_self Z E') Z.N₀ f))
      congr 1
      refine Z.κ_eq x _ fun m => (RingHom.injective (E'.i : Z.E.Q →+* E'.Q)) ?_
      rw [coeff_pullback, hf m, map_mul, map_pow, map_neg, map_one]; rfl
    κ_iso := fun x => by rw [RingHom.comp_apply, index_eq_self, Z.κ_iso]
    Kb := Z.Kb.map (E'.i : Z.E.Q →+* E'.Q)
    Kb_le := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
      exact Subfield.mem_map.2 ⟨y, Z.Kb_le hy, rfl⟩
    Kb_closed := isClosed_image (index_eq_self Z E') Z.Kb Z.Kb_closed
    Kb_mem := fun f hf => by
      show (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullback (index_eq_self Z E') Z.N₀ f)) ∈
        Z.Kb.map (E'.i : Z.E.Q →+* E'.Q)
      refine mem_image_of (E'.i : Z.E.Q →+* E'.Q) _ (Z.Kb_mem _ fun m => ?_)
      obtain ⟨x, hx⟩ := hf m
      exact ⟨x, (RingHom.injective (E'.i : Z.E.Q →+* E'.Q)) (by rw [coeff_pullback, hx]; rfl)⟩
    Kb_dense := fun x hx ε hε => by
      obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
      obtain ⟨f, g, hfg, hlt⟩ := Z.Kb_dense y hy ε hε
      refine ⟨pushforward (index_eq_self Z E') Z.N₀ f, pushforward (index_eq_self Z E') Z.N₀ g, fun m => ⟨?_, ?_⟩, ?_⟩
      · obtain ⟨x, hx⟩ := (hfg m).1; exact ⟨x, by rw [coeff_pushforward, hx]; rfl⟩
      · obtain ⟨x, hx⟩ := (hfg m).2; exact ⟨x, by rw [coeff_pushforward, hx]; rfl⟩
      · show ‖(E'.i : Z.E.Q →+* E'.Q) y -
          (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullback _ _ (pushforward (index_eq_self Z E') _ f))) /
          (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullback _ _ (pushforward (index_eq_self Z E') _ g)))‖ < ε
        rw [pullback_pushforward, pullback_pushforward, ← map_div₀, ← map_sub, index_eq_self]; exact hlt
    us := fun a => baseChangeEquiv (E'.i : Z.E.Q →+* E'.Q) Z.Kb (Z.us a)
    us_eq := ⟨fun i => by simp [Z.us_eq.1 i], fun a => by simp [Z.us_eq.2 a]⟩
    opb_s := isOrthogonalBasis_map p (baseChangeEquiv (E'.i : Z.E.Q →+* E'.Q) Z.Kb) (fun x => index_eq_self Z E' x) Z.opb_s
    ue := fun a => baseChangeEquiv (E'.i : Z.E.Q →+* E'.Q) Z.Kb (Z.ue a)
    ue_eq := ⟨fun i => by simp [Z.ue_eq.1 i], fun a => by simp [Z.ue_eq.2 a]⟩
    opb_e := isOrthogonalBasis_map p (baseChangeEquiv (E'.i : Z.E.Q →+* E'.Q) Z.Kb) (fun x => index_eq_self Z E' x) Z.opb_e
    ε := fun a => baseChangeEquiv (E'.i : Z.E.Q →+* E'.Q) Z.N (Z.ε a)
    ε_eq := ⟨fun m => by simp [Z.ε_eq.1 m], fun a => by rw [Z.ε_eq.2 a]⟩
    opbN := isOrthogonalBasis_map p (baseChangeEquiv (E'.i : Z.E.Q →+* E'.Q) Z.N) (fun x => index_eq_self Z E' x) Z.opbN
    taylorExpansion := (MvPowerSeries.map (E'.i : Z.E.Q →+* E'.Q)).comp
      (Z.taylorExpansion.comp ((baseChangeEquiv (E'.i : Z.E.Q →+* E'.Q) Z.N).symm :
        Z.N.map (E'.i : Z.E.Q →+* E'.Q) →+* Z.N))
    taylorExpansion_coeff := fun x => by
      simp only [RingHom.comp_apply, constantCoeff_map, Z.taylorExpansion_coeff]
      exact coordEquiv_symm _ _ _
    taylorExpansion_approx := fun m => by
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Z.taylorExpansion_approx,
        map_add, map_C, map_X]
      rfl
    taylorExpansion_le := fun x I => by
      rw [RingHom.comp_apply, coeff_map, index_eq_self]
      exact (Z.taylorExpansion_le _ I).trans (le_of_eq (norm_coordEquiv_symm (index_eq_self Z E') Z.N x))
    taylorExpansion_mem := fun x I => by
      rw [RingHom.comp_apply, coeff_map]
      exact mem_image_of (E'.i : Z.E.Q →+* E'.Q) _ (Z.taylorExpansion_mem _ I)
    tay₀ := fun x x' hx => by
      have hy : (((baseChangeEquiv (E'.i : Z.E.Q →+* E'.Q) Z.N).symm x' : Z.N) : Z.E.Q) = Z.E.i (x : P) :=
        (RingHom.injective (E'.i : Z.E.Q →+* E'.Q)) (by rw [coordEquiv_symm, hx]; rfl)
      have hA : HasSubst (Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
          Fin.elim0) :=
        hasSubst_of_constantCoeff_zero fun a => by
          cases a with
          | inl b => simp
          | inr b => exact b.elim0
      show (MvPowerSeries.map (E'.i : Z.E.Q →+* E'.Q))
        (Z.taylorExpansion ((baseChangeEquiv (E'.i : Z.E.Q →+* E'.Q) Z.N).symm x')) = _
      rw [Z.tay₀ x _ hy, map_subst hA]
      congr 1
      · funext a
        cases a with
        | inl b => simp
        | inr b => exact b.elim0 }

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.BaseChangePullback
