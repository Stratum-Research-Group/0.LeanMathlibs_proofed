import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.OrderFunction
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.StandardCoordinates
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting

noncomputable def inclusionZero (n : ℕ) (Q : Type u) [CommRing Q] : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 1) Q :=
  Sum.elim (fun a => X (Sum.inl a)) Fin.elim0

lemma inclusion_const (n : ℕ) (Q : Type u) [CommRing Q] (s : Fin n ⊕ Fin 0) : constantCoeff (inclusionZero n Q s) = 0 := by
  rcases s with s | s
  · simp [inclusionZero]
  · exact s.elim0

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} (Z : InitialData W)

lemma standardForm_const (l : Fin (j + 1)) : constantCoeff (Y.T.st l) = 0 := by
  rw [Y.T.st_eq l, map_sub, Y.T.taylorExpansion_coeff, constantCoeff_C, sub_self]

noncomputable def exponent (l : Fin (j + 1)) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q :=
  subst (inclusionZero n Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l))

lemma errorTerm_const (l : Fin (j + 1)) : constantCoeff (exponent Z l) = 0 := by
  rw [exponent, constantCoeff_subst_zero (inclusion_const n Z.E.Q), constantCoeff_map, standardForm_const, map_zero]

noncomputable def CoordinateAlgebra : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q :=
  Sum.elim (exponent Z) fun _ => X (Sum.inr 0)

lemma coordinateMatrix_const (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (CoordinateAlgebra Z s) = 0 := by
  rcases s with s | s
  · exact errorTerm_const Z s
  · simp [CoordinateAlgebra]

lemma firstCoord_mem_maximalIdeal (y : Y.T.K') : Z.E.i (y : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact Subfield.mem_map.2 ⟨(y : P), Y.T.le₂ y.2, rfl⟩

lemma isBounded_C (c : Z.N₀) : IsBounded (PowerSeries.C c : PowerSeries Z.N₀) := by
  refine ⟨‖c‖, fun I => ?_⟩
  rw [show (PowerSeries.C c : PowerSeries Z.N₀) = MvPowerSeries.C c from rfl, coeff_C]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

lemma firstCoord_mem_ker (y : Y.T.K') : Z.E.i (y : P) ∈ Z.Kb := by
  have h := Z.Kb_mem ⟨PowerSeries.C ⟨Z.E.i y, firstCoord_mem_maximalIdeal Z y⟩, isBounded_C Z _⟩ (fun m => by
    by_cases hm : m = 0
    · subst hm; exact ⟨y, by simp⟩
    · exact ⟨0, by simp [PowerSeries.coeff_C, hm]⟩)
  rwa [Z.Z.cst ⟨Z.E.i y, firstCoord_mem_maximalIdeal Z y⟩ _ rfl] at h

noncomputable def inclusionField : Y.T.K' →+* Z.Kb :=
  ((Z.E.i : P →+* Z.E.Q).comp Y.T.K'.subtype).codRestrict Z.Kb fun y => firstCoord_mem_ker Z y

@[simp] lemma secondCoord_valuation (y : Y.T.K') : (inclusionField Z y : Z.E.Q) = Z.E.i (y : P) := rfl

noncomputable def coefficient (x : Y.T.K') : {f : PowerSeries Z.N₀ // IsBounded f} :=
  ⟨PowerSeries.mk fun m => ⟨(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P),
    mul_mem (pow_mem (neg_mem (one_mem _)) _) (firstCoord_mem_maximalIdeal Z _)⟩, ‖x‖, fun I => by
      show ‖(⟨(-1) ^ (I ()) * Z.E.i ((PowerSeries.coeff (I ()) (W.ψ x) : Y.T.K') : P), _⟩ : Z.N₀)‖ ≤ ‖x‖
      have h := W.le x (I ())
      have : ‖(-1 : Z.E.Q) ^ (I ()) * Z.E.i ((PowerSeries.coeff (I ()) (W.ψ x) : Y.T.K') : P)‖ =
          ‖((PowerSeries.coeff (I ()) (W.ψ x) : Y.T.K') : P)‖ := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
      exact this.trans_le h⟩

lemma thirdCoord_eq (x : Y.T.K') : Z.κ x = Z.Z.ζ (coefficient Z x) :=
  Z.κ_eq x (coefficient Z x) fun m => by simp [coefficient]

lemma thirdCoord_mem_ker (x : Y.T.K') : Z.κ x ∈ Z.Kb := by
  rw [thirdCoord_eq]
  refine Z.Kb_mem _ fun m => ⟨(-1) ^ m * PowerSeries.coeff m (W.ψ x), ?_⟩
  simp [coefficient]

noncomputable def compositumField : Y.T.K' →+* Z.Kb := Z.κ.codRestrict Z.Kb fun x => thirdCoord_mem_ker Z x

@[simp] lemma thirdCoord_valuation (y : Y.T.K') : (compositumField Z y : Z.E.Q) = Z.κ y := rfl

variable [CharP Z.E.Q p]

noncomputable def TaylorExtension (hT : taylorExpansion.{u} p) : Z.Kb →+* MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorExpansionOf hT Z.Kb Z.ue Z.opb_e

noncomputable def TaylorSeries (hT : taylorExpansion.{u} p) : Z.Kb →+* MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorExpansionOf hT Z.Kb Z.us Z.opb_s

variable [Fact p.Prime] (hT : taylorExpansion.{u} p)

theorem coordinateExpansion_mem_ker (x : Z.Kb) : Z.taylorExpansion (Subfield.inclusion Z.Kb_le x) = subst (CoordinateAlgebra Z) (TaylorExtension Z hT x) := by
  have hA : HasSubst (CoordinateAlgebra Z) := hasSubst_zero (coordinateMatrix_const Z)
  have h0 : HasSubst (Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      Fin.elim0) := hasSubst_zero (inclusion_const n Z.E.Q)
  have := eq_of_pBasis (τ := Fin n ⊕ Fin 1) p Z.ue Z.opb_e.1 (Z.taylorExpansion.comp (Subfield.inclusion Z.Kb_le))
    ((substAlgHom hA).toRingHom.comp (TaylorExtension Z hT)) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F x) this
  · rintro (l | a)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [TaylorExtension, coordinateExpansion_generator, subst_add hA, subst_C, subst_X hA]
      have hv : ((Subfield.inclusion Z.Kb_le (Z.ue (Sum.inl l)) : Z.N) : Z.E.Q) =
          Z.E.i ((⟨(Y.T.u l : P), Y.T.le₂ (Y.T.u l).2⟩ : Y.T.KK) : P) := Z.ue_eq.1 l
      have hst : Y.T.taylorExpansion ⟨(Y.T.u l : P), Y.T.le₂ (Y.T.u l).2⟩ = Y.T.st l + C ((Y.T.u l : Y.T.K') : P) := by
        rw [Y.T.st_eq l]; ring
      rw [Z.tay₀ _ _ hv, hst, map_add, map_C, subst_add h0, subst_C]
      simp only [CoordinateAlgebra, exponent, inclusionZero, Sum.elim_inl]
      rw [Z.ue_eq.1 l, add_comm]; rfl
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [TaylorExtension, coordinateExpansion_generator, subst_add hA, subst_C, subst_X hA]
      have ha : a = 0 := Subsingleton.elim _ _
      subst ha
      have he : Subfield.inclusion Z.Kb_le (Z.ue (Sum.inr 0)) = Z.ε (Sum.inr 0) := by
        apply Subtype.ext
        rw [Z.ε_eq.2 0]
        exact Z.ue_eq.2 0
      rw [he, Z.taylorExpansion_approx, Z.ε_eq.2 0, Z.ue_eq.2 0]
      rfl
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [Z.taylorExpansion_coeff, constantCoeff_subst_zero (coordinateMatrix_const Z), TaylorExtension, coordinateExpansion_const]
    rfl

lemma hasSubst_inl : HasSubst (fun l : Fin (j + 1) => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q)) :=
  hasSubst_zero fun l => constantCoeff_X _

theorem truncation_secondCoord (y : Y.T.K') : TaylorExtension Z hT (inclusionField Z y) =
    subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.tay' y)) := by
  have hI := hasSubst_inl Z
  have := eq_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p Y.T.u Y.T.opb.1 ((TaylorExtension Z hT).comp (inclusionField Z))
    ((substAlgHom hI).toRingHom.comp ((map (Z.E.i : P →+* Z.E.Q)).comp Y.tay')) ?_ ?_
  · simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      using congrArg (fun F => F y) this
  · intro l
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    have he : inclusionField Z (Y.T.u l) = Z.ue (Sum.inl l) := Subtype.ext (Z.ue_eq.1 l).symm
    rw [he, TaylorExtension, coordinateExpansion_generator, Y.tay'_u, map_add, map_C, map_X, subst_add hI, subst_C, subst_X hI, Z.ue_eq.1 l]
    rfl
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [TaylorExtension, coordinateExpansion_const, constantCoeff_subst_zero (fun l => constantCoeff_X _), constantCoeff_map, Y.tay'_c]
    rfl

theorem truncation_secondCoord_initialSeries (y : Y.T.K') (hy : (y : P) ∈ Y.T.P₀) : TaylorExtension Z hT (inclusionField Z y) = C (Z.E.i (y : P)) := by
  have h := eq_C_of_perfectRing p ((TaylorExtension Z hT).comp (inclusionField Z)) {x | (x : P) ∈ Y.T.P₀} (fun x hx => by
    obtain ⟨z, hz, hzx⟩ := Y.T.P₀_perf x hx
    exact ⟨⟨z, Y.T.le₁ hz⟩, hz, Subtype.ext (by simpa using hzx)⟩) y hy
  rw [RingHom.comp_apply] at h
  rw [h, TaylorExtension, coordinateExpansion_const]
  rfl

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.StandardCoordinates
