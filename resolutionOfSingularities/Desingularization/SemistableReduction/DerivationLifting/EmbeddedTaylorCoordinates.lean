import Desingularization.SemistableReduction.DerivationLifting.TaylorExpansionOfPBasis
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LastVariableCoordinates
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs

noncomputable def inclusionVars (n : ℕ) (Q : Type u) [CommRing Q] : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 1) Q :=
  Sum.elim (fun a => X (Sum.inl a)) Fin.elim0

lemma constantCoeff_inclusionVars (n : ℕ) (Q : Type u) [CommRing Q] (s : Fin n ⊕ Fin 0) : constantCoeff (inclusionVars n Q s) = 0 := by
  rcases s with s | s
  · simp [inclusionVars]
  · exact s.elim0

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma constantCoeff_toDisc (l : Fin (j + 1)) : constantCoeff (Y.T.st l) = 0 := by
  rw [Y.T.st_eq l, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self]

noncomputable def embeddedToDisc (l : Fin (j + 1)) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q :=
  subst (inclusionVars n Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l))

lemma constantCoeff_embeddedToDisc (l : Fin (j + 1)) : constantCoeff (embeddedToDisc Z l) = 0 := by
  rw [embeddedToDisc, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_inclusionVars n Z.E.Q), constantCoeff_map, constantCoeff_toDisc, map_zero]

noncomputable def embeddedCoordsWithLast : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q :=
  Sum.elim (embeddedToDisc Z) fun _ => X (Sum.inr 0)

lemma constantCoeff_embeddedCoordsWithLast (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (embeddedCoordsWithLast Z s) = 0 := by
  rcases s with s | s
  · exact constantCoeff_embeddedToDisc Z s
  · simp [embeddedCoordsWithLast]

lemma embedding_mem_coeffField (y : Y.T.K') : Z.E.i (y : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact Subfield.mem_map.2 ⟨(y : P), Y.T.le₂ y.2, rfl⟩

lemma isBdd_C (c : Z.N₀) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.C c : PowerSeries Z.N₀) := by
  refine ⟨‖c‖, fun I => ?_⟩
  rw [show (PowerSeries.C c : PowerSeries Z.N₀) = MvPowerSeries.C c from rfl, coeff_C]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

lemma embedding_mem_baseField (y : Y.T.K') : Z.E.i (y : P) ∈ Z.Kb := by
  have h := Z.Kb_mem ⟨PowerSeries.C ⟨Z.E.i y, embedding_mem_coeffField Z y⟩, isBdd_C Z _⟩ (fun m => by
    by_cases hm : m = 0
    · subst hm; exact ⟨y, by simp⟩
    · exact ⟨0, by simp [PowerSeries.coeff_C, hm]⟩)
  rwa [Z.Z.cst ⟨Z.E.i y, embedding_mem_coeffField Z y⟩ _ rfl] at h

noncomputable def embeddingToBaseField : Y.T.K' →+* Z.Kb :=
  ((Z.E.i : P →+* Z.E.Q).comp Y.T.K'.subtype).codRestrict Z.Kb fun y => embedding_mem_baseField Z y

@[simp] lemma coe_embeddingToBaseField (y : Y.T.K') : (embeddingToBaseField Z y : Z.E.Q) = Z.E.i (y : P) := rfl

noncomputable def coeffEmbeddingBoundedSeries (x : Y.T.K') : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
  ⟨PowerSeries.mk fun m => ⟨(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P),
    mul_mem (pow_mem (neg_mem (one_mem _)) _) (embedding_mem_coeffField Z _)⟩, ‖x‖, fun I => by
      show ‖(⟨(-1) ^ (I ()) * Z.E.i ((PowerSeries.coeff (I ()) (W.ψ x) : Y.T.K') : P), _⟩ : Z.N₀)‖ ≤ ‖x‖
      have h := W.le x (I ())
      have : ‖(-1 : Z.E.Q) ^ (I ()) * Z.E.i ((PowerSeries.coeff (I ()) (W.ψ x) : Y.T.K') : P)‖ =
          ‖((PowerSeries.coeff (I ()) (W.ψ x) : Y.T.K') : P)‖ := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
      exact this.trans_le h⟩

lemma coeffEmbedding_eq_seriesEvaluation (x : Y.T.K') : Z.κ x = Z.Z.ζ (coeffEmbeddingBoundedSeries Z x) :=
  Z.κ_eq x (coeffEmbeddingBoundedSeries Z x) fun m => by simp [coeffEmbeddingBoundedSeries]

lemma coeffEmbedding_mem_baseField (x : Y.T.K') : Z.κ x ∈ Z.Kb := by
  rw [coeffEmbedding_eq_seriesEvaluation]
  refine Z.Kb_mem _ fun m => ⟨(-1) ^ m * PowerSeries.coeff m (W.ψ x), ?_⟩
  simp [coeffEmbeddingBoundedSeries]

noncomputable def coeffEmbeddingToBaseField : Y.T.K' →+* Z.Kb := Z.κ.codRestrict Z.Kb fun x => coeffEmbedding_mem_baseField Z x

@[simp] lemma coe_coeffEmbeddingToBaseField (y : Y.T.K') : (coeffEmbeddingToBaseField Z y : Z.E.Q) = Z.κ y := rfl

variable [CharP Z.E.Q p]

noncomputable def taylorEmbeddedBase (hT : ExistsUniqueTaylorMap.{u} p) : Z.Kb →+* MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorOfPBasis hT Z.Kb Z.ue Z.opb_e

noncomputable def taylorCoeffBase (hT : ExistsUniqueTaylorMap.{u} p) : Z.Kb →+* MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorOfPBasis hT Z.Kb Z.us Z.opb_s

variable [Fact p.Prime] (hT : ExistsUniqueTaylorMap.{u} p)

theorem taylor_baseField_eq_subst (x : Z.Kb) : Z.taylor (Subfield.inclusion Z.Kb_le x) = subst (embeddedCoordsWithLast Z) (taylorEmbeddedBase Z hT x) := by
  have hA : HasSubst (embeddedCoordsWithLast Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_embeddedCoordsWithLast Z)
  have h0 : HasSubst (Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      Fin.elim0) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_inclusionVars n Z.E.Q)
  have := ringHom_ext_of_pBasis (τ := Fin n ⊕ Fin 1) p Z.ue Z.opb_e.1 (Z.taylor.comp (Subfield.inclusion Z.Kb_le))
    ((substAlgHom hA).toRingHom.comp (taylorEmbeddedBase Z hT)) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F x) this
  · rintro (l | a)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorEmbeddedBase, taylorOfPBasis_apply_coord, subst_add hA, subst_C, subst_X hA]
      have hv : ((Subfield.inclusion Z.Kb_le (Z.ue (Sum.inl l)) : Z.N) : Z.E.Q) =
          Z.E.i ((⟨(Y.T.u l : P), Y.T.le₂ (Y.T.u l).2⟩ : Y.T.KK) : P) := Z.ue_eq.1 l
      have hst : Y.T.taylor ⟨(Y.T.u l : P), Y.T.le₂ (Y.T.u l).2⟩ = Y.T.st l + C ((Y.T.u l : Y.T.K') : P) := by
        rw [Y.T.st_eq l]; ring
      rw [Z.tay₀ _ _ hv, hst, map_add, map_C, subst_add h0, subst_C]
      simp only [embeddedCoordsWithLast, embeddedToDisc, inclusionVars, Sum.elim_inl]
      rw [Z.ue_eq.1 l, add_comm]; rfl
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorEmbeddedBase, taylorOfPBasis_apply_coord, subst_add hA, subst_C, subst_X hA]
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
    rw [Z.constantCoeff_taylor, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_embeddedCoordsWithLast Z), taylorEmbeddedBase, constantCoeff_taylorOfPBasis]
    rfl

lemma hasSubst_X_inl : HasSubst (fun l : Fin (j + 1) => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q)) :=
  hasSubst_of_constantCoeff_eq_zero fun l => constantCoeff_X _

theorem taylorEmbeddedBase_embeddingToBaseField (y : Y.T.K') : taylorEmbeddedBase Z hT (embeddingToBaseField Z y) =
    subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.tay' y)) := by
  have hI := hasSubst_X_inl Z
  have := ringHom_ext_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p Y.T.u Y.T.opb.1 ((taylorEmbeddedBase Z hT).comp (embeddingToBaseField Z))
    ((substAlgHom hI).toRingHom.comp ((map (Z.E.i : P →+* Z.E.Q)).comp Y.tay')) ?_ ?_
  · simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      using congrArg (fun F => F y) this
  · intro l
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    have he : embeddingToBaseField Z (Y.T.u l) = Z.ue (Sum.inl l) := Subtype.ext (Z.ue_eq.1 l).symm
    rw [he, taylorEmbeddedBase, taylorOfPBasis_apply_coord, Y.tay'_u, map_add, map_C, map_X, subst_add hI, subst_C, subst_X hI, Z.ue_eq.1 l]
    rfl
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [taylorEmbeddedBase, constantCoeff_taylorOfPBasis, constantCoeff_subst_of_constantCoeff_eq_zero (fun l => constantCoeff_X _), constantCoeff_map, Y.tay'_c]
    rfl

theorem taylorEmbeddedBase_embeddingToBaseField_of_mem_perfectField (y : Y.T.K') (hy : (y : P) ∈ Y.T.P₀) : taylorEmbeddedBase Z hT (embeddingToBaseField Z y) = C (Z.E.i (y : P)) := by
  have h := eq_C_constantCoeff_of_forall_exists_pow_char_eq p ((taylorEmbeddedBase Z hT).comp (embeddingToBaseField Z)) {x | (x : P) ∈ Y.T.P₀} (fun x hx => by
    obtain ⟨z, hz, hzx⟩ := Y.T.P₀_perf x hx
    exact ⟨⟨z, Y.T.le₁ hz⟩, hz, Subtype.ext (by simpa using hzx)⟩) y hy
  rw [RingHom.comp_apply] at h
  rw [h, taylorEmbeddedBase, constantCoeff_taylorOfPBasis]
  rfl

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.LastVariableCoordinates
