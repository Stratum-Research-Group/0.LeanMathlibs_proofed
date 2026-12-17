import Desingularization.LogResolution.PolydiscSubstitutions.TaylorOfOrthonormalPBasis
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows

noncomputable def sumFinZeroInclusion (n : ℕ) (Q : Type u) [CommRing Q] : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 1) Q :=
  Sum.elim (fun a => X (Sum.inl a)) Fin.elim0

lemma constantCoeff_sumFinZeroInclusion (n : ℕ) (Q : Type u) [CommRing Q] (s : Fin n ⊕ Fin 0) : constantCoeff (sumFinZeroInclusion n Q s) = 0 := by
  rcases s with s | s
  · simp [sumFinZeroInclusion]
  · exact s.elim0

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma constantCoeff_baseSeries (l : Fin (j + 1)) : constantCoeff (Y.T.st l) = 0 := by
  rw [Y.T.st_eq l, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self]

noncomputable def embeddedBaseSeries (l : Fin (j + 1)) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q :=
  subst (sumFinZeroInclusion n Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l))

lemma constantCoeff_embeddedBaseSeries (l : Fin (j + 1)) : constantCoeff (embeddedBaseSeries Z l) = 0 := by
  rw [embeddedBaseSeries, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_sumFinZeroInclusion n Z.E.Q), constantCoeff_map, constantCoeff_baseSeries, map_zero]

noncomputable def baseSeriesSumVar : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q :=
  Sum.elim (embeddedBaseSeries Z) fun _ => X (Sum.inr 0)

lemma constantCoeff_baseSeriesSumVar (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (baseSeriesSumVar Z s) = 0 := by
  rcases s with s | s
  · exact constantCoeff_embeddedBaseSeries Z s
  · simp [baseSeriesSumVar]

lemma embedding_mem_imageAmbientField (y : Y.T.K') : Z.E.i (y : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact Subfield.mem_map.2 ⟨(y : P), Y.T.le₂ y.2, rfl⟩

lemma hasBoundedCoeffs_C (c : Z.N₀) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.C c : PowerSeries Z.N₀) := by
  refine ⟨‖c‖, fun I => ?_⟩
  rw [show (PowerSeries.C c : PowerSeries Z.N₀) = MvPowerSeries.C c from rfl, coeff_C]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

lemma embedding_mem_coeffSubfield (y : Y.T.K') : Z.E.i (y : P) ∈ Z.Kb := by
  have h := Z.Kb_mem ⟨PowerSeries.C ⟨Z.E.i y, embedding_mem_imageAmbientField Z y⟩, hasBoundedCoeffs_C Z _⟩ (fun m => by
    by_cases hm : m = 0
    · subst hm; exact ⟨y, by simp⟩
    · exact ⟨0, by simp [PowerSeries.coeff_C, hm]⟩)
  rwa [Z.Z.cst ⟨Z.E.i y, embedding_mem_imageAmbientField Z y⟩ _ rfl] at h

noncomputable def embeddingToCoeffSubfield : Y.T.K' →+* Z.Kb :=
  ((Z.E.i : P →+* Z.E.Q).comp Y.T.K'.subtype).codRestrict Z.Kb fun y => embedding_mem_coeffSubfield Z y

@[simp] lemma coe_embeddingToCoeffSubfield (y : Y.T.K') : (embeddingToCoeffSubfield Z y : Z.E.Q) = Z.E.i (y : P) := rfl

noncomputable def kappaBoundedSeries (x : Y.T.K') : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
  ⟨PowerSeries.mk fun m => ⟨(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P),
    mul_mem (pow_mem (neg_mem (one_mem _)) _) (embedding_mem_imageAmbientField Z _)⟩, ‖x‖, fun I => by
      show ‖(⟨(-1) ^ (I ()) * Z.E.i ((PowerSeries.coeff (I ()) (W.ψ x) : Y.T.K') : P), _⟩ : Z.N₀)‖ ≤ ‖x‖
      have h := W.le x (I ())
      have : ‖(-1 : Z.E.Q) ^ (I ()) * Z.E.i ((PowerSeries.coeff (I ()) (W.ψ x) : Y.T.K') : P)‖ =
          ‖((PowerSeries.coeff (I ()) (W.ψ x) : Y.T.K') : P)‖ := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
      exact this.trans_le h⟩

lemma coeffFieldEmbedding_eq_eval_kappaBoundedSeries (x : Y.T.K') : Z.κ x = Z.Z.ζ (kappaBoundedSeries Z x) :=
  Z.κ_eq x (kappaBoundedSeries Z x) fun m => by simp [kappaBoundedSeries]

lemma coeffFieldEmbedding_mem_coeffSubfield (x : Y.T.K') : Z.κ x ∈ Z.Kb := by
  rw [coeffFieldEmbedding_eq_eval_kappaBoundedSeries]
  refine Z.Kb_mem _ fun m => ⟨(-1) ^ m * PowerSeries.coeff m (W.ψ x), ?_⟩
  simp [kappaBoundedSeries]

noncomputable def coeffFieldEmbeddingToCoeffSubfield : Y.T.K' →+* Z.Kb := Z.κ.codRestrict Z.Kb fun x => coeffFieldEmbedding_mem_coeffSubfield Z x

@[simp] lemma coe_coeffFieldEmbeddingToCoeffSubfield (y : Y.T.K') : (coeffFieldEmbeddingToCoeffSubfield Z y : Z.E.Q) = Z.κ y := rfl

variable [CharP Z.E.Q p]

noncomputable def taylorEmbeddedCoords (hT : ExistsUniqueTaylorMap.{u} p) : Z.Kb →+* MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorOfOrthonormalPBasis hT Z.Kb Z.ue Z.opb_e

noncomputable def taylorCoeffCoords (hT : ExistsUniqueTaylorMap.{u} p) : Z.Kb →+* MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorOfOrthonormalPBasis hT Z.Kb Z.us Z.opb_s

variable [Fact p.Prime] (hT : ExistsUniqueTaylorMap.{u} p)

theorem taylor_inclusion_coeffSubfield (x : Z.Kb) : Z.taylor (Subfield.inclusion Z.Kb_le x) = subst (baseSeriesSumVar Z) (taylorEmbeddedCoords Z hT x) := by
  have hA : HasSubst (baseSeriesSumVar Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_baseSeriesSumVar Z)
  have h0 : HasSubst (Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      Fin.elim0) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_sumFinZeroInclusion n Z.E.Q)
  have := ringHom_ext_of_pBasis (τ := Fin n ⊕ Fin 1) p Z.ue Z.opb_e.1 (Z.taylor.comp (Subfield.inclusion Z.Kb_le))
    ((substAlgHom hA).toRingHom.comp (taylorEmbeddedCoords Z hT)) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F x) this
  · rintro (l | a)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis, subst_add hA, subst_C, subst_X hA]
      have hv : ((Subfield.inclusion Z.Kb_le (Z.ue (Sum.inl l)) : Z.N) : Z.E.Q) =
          Z.E.i ((⟨(Y.T.u l : P), Y.T.le₂ (Y.T.u l).2⟩ : Y.T.KK) : P) := Z.ue_eq.1 l
      have hst : Y.T.taylor ⟨(Y.T.u l : P), Y.T.le₂ (Y.T.u l).2⟩ = Y.T.st l + C ((Y.T.u l : Y.T.K') : P) := by
        rw [Y.T.st_eq l]; ring
      rw [Z.tay₀ _ _ hv, hst, map_add, map_C, subst_add h0, subst_C]
      simp only [baseSeriesSumVar, embeddedBaseSeries, sumFinZeroInclusion, Sum.elim_inl]
      rw [Z.ue_eq.1 l, add_comm]; rfl
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis, subst_add hA, subst_C, subst_X hA]
      have ha : a = 0 := Subsingleton.elim _ _
      subst ha
      have he : Subfield.inclusion Z.Kb_le (Z.ue (Sum.inr 0)) = Z.ε (Sum.inr 0) := by
        apply Subtype.ext
        rw [Z.ε_eq.2 0]
        exact Z.ue_eq.2 0
      rw [he, Z.taylor_ambientCoords, Z.ε_eq.2 0, Z.ue_eq.2 0]
      rfl
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [Z.constantCoeff_taylor, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_baseSeriesSumVar Z), taylorEmbeddedCoords, constantCoeff_taylorOfOrthonormalPBasis]
    rfl

lemma hasSubst_X_inl : HasSubst (fun l : Fin (j + 1) => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q)) :=
  hasSubst_of_constantCoeff_eq_zero fun l => constantCoeff_X _

theorem taylorEmbeddedCoords_embeddingToCoeffSubfield (y : Y.T.K') : taylorEmbeddedCoords Z hT (embeddingToCoeffSubfield Z y) =
    subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.tay' y)) := by
  have hI := hasSubst_X_inl Z
  have := ringHom_ext_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p Y.T.u Y.T.opb.1 ((taylorEmbeddedCoords Z hT).comp (embeddingToCoeffSubfield Z))
    ((substAlgHom hI).toRingHom.comp ((map (Z.E.i : P →+* Z.E.Q)).comp Y.tay')) ?_ ?_
  · simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      using congrArg (fun F => F y) this
  · intro l
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    have he : embeddingToCoeffSubfield Z (Y.T.u l) = Z.ue (Sum.inl l) := Subtype.ext (Z.ue_eq.1 l).symm
    rw [he, taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis, Y.tay'_u, map_add, map_C, map_X, subst_add hI, subst_C, subst_X hI, Z.ue_eq.1 l]
    rfl
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [taylorEmbeddedCoords, constantCoeff_taylorOfOrthonormalPBasis, constantCoeff_subst_of_constantCoeff_eq_zero (fun l => constantCoeff_X _), constantCoeff_map, Y.tay'_c]
    rfl

theorem taylorEmbeddedCoords_embeddingToCoeffSubfield_of_mem (y : Y.T.K') (hy : (y : P) ∈ Y.T.P₀) : taylorEmbeddedCoords Z hT (embeddingToCoeffSubfield Z y) = C (Z.E.i (y : P)) := by
  have h := eq_C_constantCoeff_of_forall_exists_pow_eq p ((taylorEmbeddedCoords Z hT).comp (embeddingToCoeffSubfield Z)) {x | (x : P) ∈ Y.T.P₀} (fun x hx => by
    obtain ⟨z, hz, hzx⟩ := Y.T.P₀_perf x hx
    exact ⟨⟨z, Y.T.le₁ hz⟩, hz, Subtype.ext (by simpa using hzx)⟩) y hy
  rw [RingHom.comp_apply] at h
  rw [h, taylorEmbeddedCoords, constantCoeff_taylorOfOrthonormalPBasis]
  rfl

end
end Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
