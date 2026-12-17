import Desingularization.LogResolution.PolydiscSubstitutions.BoundedSeriesPushPull
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesIsometricMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) (E' : BigIsometricExtension k Z.E.Q)

noncomputable def mapExtension : FlowStartData W :=
  haveI : CompleteSpace Z.E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Z.E.big.sph
  { E := extensionComp Z E'
    N₀ := Z.N₀.map (E'.i : Z.E.Q →+* E'.Q)
    N₀_eq := by rw [Z.N₀_eq, Subfield.map_map]; rfl
    N := Z.N.map (E'.i : Z.E.Q →+* E'.Q)
    Z := boundedSeriesFieldMap (norm_embedding_apply Z E') Z.Z
    small := by
      have h1 := mk_normResidueField_le_of_isometry (E'.i : Z.E.Q →+* E'.Q) (norm_embedding_apply Z E')
      refine ⟨?_, lt_of_lt_of_le Z.small.2 h1⟩
      have h2 : Cardinal.mk ((Z.N.map (E'.i : Z.E.Q →+* E'.Q) : Subfield E'.Q) : Set E'.Q) =
          Cardinal.mk (Z.N : Set Z.E.Q) := by
        rw [Subfield.coe_map]
        exact Cardinal.mk_image_eq (RingHom.injective (E'.i : Z.E.Q →+* E'.Q))
      rw [h2]; exact lt_of_lt_of_le Z.small.1 h1
    b₀ := subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.N Z.b₀
    b₀_eq := fun f hf => by
      show (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullBoundedSeries (norm_embedding_apply Z E') Z.N₀ f)) = _
      rw [Z.b₀_eq _ (by simp only [pullBoundedSeries, hf, PowerSeries.map_X])]; rfl
    κ := RingHom.comp (E'.i : Z.E.Q →+* E'.Q) Z.κ
    κ_eq := fun x f hf => by
      show (E'.i : Z.E.Q →+* E'.Q) (Z.κ x) =
        (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullBoundedSeries (norm_embedding_apply Z E') Z.N₀ f))
      congr 1
      refine Z.κ_eq x _ fun m => (RingHom.injective (E'.i : Z.E.Q →+* E'.Q)) ?_
      rw [embedding_coeff_pullBoundedSeries, hf m, map_mul, map_pow, map_neg, map_one]; rfl
    κ_iso := fun x => by rw [RingHom.comp_apply, norm_embedding_apply, Z.κ_iso]
    Kb := Z.Kb.map (E'.i : Z.E.Q →+* E'.Q)
    Kb_le := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
      exact Subfield.mem_map.2 ⟨y, Z.Kb_le hy, rfl⟩
    Kb_closed := isClosed_subfieldMap_of_isClosed (norm_embedding_apply Z E') Z.Kb Z.Kb_closed
    Kb_mem := fun f hf => by
      show (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullBoundedSeries (norm_embedding_apply Z E') Z.N₀ f)) ∈
        Z.Kb.map (E'.i : Z.E.Q →+* E'.Q)
      refine apply_mem_map (E'.i : Z.E.Q →+* E'.Q) _ (Z.Kb_mem _ fun m => ?_)
      obtain ⟨x, hx⟩ := hf m
      exact ⟨x, (RingHom.injective (E'.i : Z.E.Q →+* E'.Q)) (by rw [embedding_coeff_pullBoundedSeries, hx]; rfl)⟩
    Kb_dense := fun x hx ε hε => by
      obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
      obtain ⟨f, g, hfg, hlt⟩ := Z.Kb_dense y hy ε hε
      refine ⟨pushBoundedSeries (norm_embedding_apply Z E') Z.N₀ f, pushBoundedSeries (norm_embedding_apply Z E') Z.N₀ g, fun m => ⟨?_, ?_⟩, ?_⟩
      · obtain ⟨x, hx⟩ := (hfg m).1; exact ⟨x, by rw [coeff_pushBoundedSeries, hx]; rfl⟩
      · obtain ⟨x, hx⟩ := (hfg m).2; exact ⟨x, by rw [coeff_pushBoundedSeries, hx]; rfl⟩
      · show ‖(E'.i : Z.E.Q →+* E'.Q) y -
          (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullBoundedSeries _ _ (pushBoundedSeries (norm_embedding_apply Z E') _ f))) /
          (E'.i : Z.E.Q →+* E'.Q) (Z.Z.ζ (pullBoundedSeries _ _ (pushBoundedSeries (norm_embedding_apply Z E') _ g)))‖ < ε
        rw [pullBoundedSeries_pushBoundedSeries, pullBoundedSeries_pushBoundedSeries, ← map_div₀, ← map_sub, norm_embedding_apply]; exact hlt
    us := fun a => subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.Kb (Z.us a)
    us_eq := ⟨fun i => by simp [Z.us_eq.1 i], fun a => by simp [Z.us_eq.2 a]⟩
    opb_s := isOrthonormalPBasis_map_of_isometry p (subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.Kb) (fun x => norm_embedding_apply Z E' x) Z.opb_s
    ue := fun a => subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.Kb (Z.ue a)
    ue_eq := ⟨fun i => by simp [Z.ue_eq.1 i], fun a => by simp [Z.ue_eq.2 a]⟩
    opb_e := isOrthonormalPBasis_map_of_isometry p (subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.Kb) (fun x => norm_embedding_apply Z E' x) Z.opb_e
    ε := fun a => subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.N (Z.ε a)
    ε_eq := ⟨fun m => by simp [Z.ε_eq.1 m], fun a => by rw [Z.ε_eq.2 a]⟩
    opbN := isOrthonormalPBasis_map_of_isometry p (subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.N) (fun x => norm_embedding_apply Z E' x) Z.opbN
    taylor := (MvPowerSeries.map (E'.i : Z.E.Q →+* E'.Q)).comp (Z.taylor.comp
      ((subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.N).symm : Z.N.map (E'.i : Z.E.Q →+* E'.Q) →+* Z.N))
    constantCoeff_taylor := fun x => by
      simp only [RingHom.comp_apply, constantCoeff_map, Z.constantCoeff_taylor]
      exact apply_subfieldEquivMap_symm _ _ _
    taylor_ambientCoords := fun m => by
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Z.taylor_ambientCoords,
        map_add, map_C, map_X]
      rfl
    norm_coeff_taylor_le := fun x I => by
      rw [RingHom.comp_apply, coeff_map, norm_embedding_apply]
      exact (Z.norm_coeff_taylor_le _ I).trans (le_of_eq (norm_subfieldEquivMap_symm (norm_embedding_apply Z E') Z.N x))
    coeff_taylor_mem := fun x I => by
      rw [RingHom.comp_apply, coeff_map]
      exact apply_mem_map (E'.i : Z.E.Q →+* E'.Q) _ (Z.coeff_taylor_mem _ I)
    tay₀ := fun x x' hx => by
      have hy : (((subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.N).symm x' : Z.N) : Z.E.Q) = Z.E.i (x : P) :=
        (RingHom.injective (E'.i : Z.E.Q →+* E'.Q)) (by rw [apply_subfieldEquivMap_symm, hx]; rfl)
      have hA : HasSubst (Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
          Fin.elim0) :=
        hasSubst_of_constantCoeff_zero fun a => by
          cases a with
          | inl b => simp
          | inr b => exact b.elim0
      show (MvPowerSeries.map (E'.i : Z.E.Q →+* E'.Q))
        (Z.taylor ((subfieldEquivMap (E'.i : Z.E.Q →+* E'.Q) Z.N).symm x')) = _
      rw [Z.tay₀ x _ hy, map_subst hA]
      congr 1
      · funext a
        cases a with
        | inl b => simp
        | inr b => exact b.elim0 }

end
end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesIsometricMap
