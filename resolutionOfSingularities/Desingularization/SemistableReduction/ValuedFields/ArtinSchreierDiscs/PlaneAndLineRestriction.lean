import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.GeneratorLift
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RestrictionApproximation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PlaneLineRestriction

section
variable {k P Q : Type u} [Field k] [NormedField P] [NormedField Q] [Algebra k P] [Algebra k Q]

noncomputable def mapAlgebra {σ : Type} (i : P →ₐ[k] Q) : MvPowerSeries σ P →ₐ[k] MvPowerSeries σ Q :=
  { MvPowerSeries.map (i : P →+* Q) with
    commutes' := fun c => by
      ext I
      simp only [MvPowerSeries.algebraMap_apply, RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe,
        MonoidHom.toOneHom_coe, MonoidHom.coe_coe, MvPowerSeries.map_C, RingHom.coe_coe, AlgHom.commutes] }

lemma mapAlgebra_apply {σ : Type} (i : P →ₐ[k] Q) (f : MvPowerSeries σ P) :
    mapAlgebra i f = MvPowerSeries.map (i : P →+* Q) f := rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} (Z : InitialData W)

noncomputable def hull : K →ₐ[k] series (n - (j + 1)) Z.E.Q :=
  (mapAlgebra Z.E.i).comp (Y.T.H.ex.comp (IntermediateField.topEquiv (F := k) (E := K)).symm.toAlgHom)

lemma rationalHull_apply (h : K) : hull Z h = map (Z.E.i : P →+* Z.E.Q) (Y.T.H.ex ⟨h, trivial⟩) := rfl

lemma bound_le : chartBasis k t j ≤ chartBasis k t (j + 1) :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono fun m (hm : (m : ℕ) < j) => by
    show (m : ℕ) < j + 1; omega)

lemma rationalHull_base {b : K} (hb : b ∈ chartBasis k t (j + 1)) :
    hull Z b = C (Z.E.i (η b)) := by
  rw [rationalHull_apply, Y.T.H.base ⟨b, trivial⟩ (Y.B₀_eq ▸ hb), map_C]; rfl

lemma rationalHull_center : IsContraction (chartBasis k t j) (Z.E.i.comp η) (hull Z) where
  const h := by rw [rationalHull_apply, constantCoeff_map, Y.T.H.const]; rfl
  contr h I := by
    rw [rationalHull_apply, coeff_map]
    show ‖Z.E.i (coeff I (Y.T.H.ex ⟨h, trivial⟩))‖ ≤ ‖Z.E.i (η h)‖
    rw [Z.E.iso, Z.E.iso]
    by_cases h0 : h = 0
    · subst h0
      have : (⟨0, trivial⟩ : (⊤ : IntermediateField k K)) = 0 := rfl
      rw [this, map_zero, map_zero, norm_zero]; exact norm_nonneg _
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, Y.T.H.const]
    · exact (Y.T.H.cls ⟨h, trivial⟩ (fun e => h0 (congrArg Subtype.val e)) I hI).le
  cst b hb := by rw [rationalHull_base Z (bound_le hb)]; rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} (Z : InitialData W) {m : ℕ} (Ψ : K →ₐ[k] series m P)
  (l : Fin n ⊕ Fin 1 → series m Z.E.Q) (hl : Z.IsLift (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l)

noncomputable def residueRing : Z.N →+* series m Z.E.Q := substitution (fun a => (hl.1 a).2) Z.taylorExpansion

lemma lineRestrict_apply (x : Z.N) : residueRing Z Ψ l hl x = subst l (Z.taylorExpansion x) := substHom_apply _ _ _

lemma lineRestrict_le (x : Z.N) (I : Fin m →₀ ℕ) : ‖coeff I (residueRing Z Ψ l hl x)‖ ≤ ‖x‖ :=
  substHom_le _ (fun a => (hl.1 a).1) Z.taylorExpansion x (norm_nonneg _) (Z.taylorExpansion_le x) I

lemma lineRestrict_constantCoeff (x : Z.N) : constantCoeff (residueRing Z Ψ l hl x) = x := by
  rw [residueRing, substHom_constantCoeff, Z.taylorExpansion_coeff]

lemma lineRestrict_residueField (x : Z.N) (g : Y.T.K') (hx : (x : Z.E.Q) = Z.κ g) : residueRing Z Ψ l hl x = C (x : Z.E.Q) := by
  rw [lineRestrict_apply]; exact hl.2.2.1 g x hx

lemma lineRestrict_root (x : Z.N) (h : K) (hx : (x : Z.E.Q) = Z.E.i (η h)) :
    residueRing Z Ψ l hl x = map (Z.E.i : P →+* Z.E.Q) (Ψ h) := by
  rw [lineRestrict_apply]; exact hl.2.1 h x hx

lemma lineRestrict_base_zero : residueRing Z Ψ l hl Z.b₀ = C (Z.b₀ : Z.E.Q) + (Z.E.i W.lam)⁻¹ •
    (map (Z.E.i : P →+* Z.E.Q) (Ψ (pointSection t hj)) - C (Z.E.i (η (pointSection t hj)))) := by
  have hb : Z.b₀ = Z.ε (.inr 0) := (Z.ε_eq.2 0).symm
  have ha := hasSubst_of_constantCoeff_zero fun a => (hl.1 a).2
  rw [lineRestrict_apply, hb, Z.taylorExpansion_approx, subst_add ha, subst_C, subst_X ha, hl.2.2.2 0]

variable (τ : Fin m → series (n - (j + 1)) Z.E.Q) (hτ : ∀ a, IntegralityCondition (τ a) ∧ constantCoeff (τ a) = 0)
  (hτΨ : ∀ h, hull Z h = subst τ (map (Z.E.i : P →+* Z.E.Q) (Ψ h)))

noncomputable def localRing : Z.N →+* series (n - (j + 1)) Z.E.Q := substitution (fun a => (hτ a).2) (residueRing Z Ψ l hl)

lemma planeRestrict_apply (x : Z.N) : localRing Z Ψ l hl τ hτ x = subst τ (residueRing Z Ψ l hl x) := substHom_apply _ _ _

lemma planeRestrict_constantCoeff (x : Z.N) : constantCoeff (localRing Z Ψ l hl τ hτ x) = x := by
  rw [localRing, substHom_constantCoeff, lineRestrict_constantCoeff]

lemma planeRestrict_residueField (x : Z.N) (g : Y.T.K') (hx : (x : Z.E.Q) = Z.κ g) :
    localRing Z Ψ l hl τ hτ x = C (x : Z.E.Q) := by
  rw [planeRestrict_apply, lineRestrict_residueField Z Ψ l hl x g hx, subst_C]

include hτΨ in
lemma planeRestrict_root (x : Z.N) (h : K) (hx : (x : Z.E.Q) = Z.E.i (η h)) :
    localRing Z Ψ l hl τ hτ x = map (Z.E.i : P →+* Z.E.Q) (Y.T.H.ex ⟨h, trivial⟩) := by
  rw [planeRestrict_apply, lineRestrict_root Z Ψ l hl x h hx, ← hτΨ, rationalHull_apply]

include hτΨ in
lemma planeRestrict_base_zero : localRing Z Ψ l hl τ hτ Z.b₀ = C (Z.b₀ : Z.E.Q) := by
  have ha := hasSubst_of_constantCoeff_zero fun a => (hτ a).2
  have hs : pointSection t hj ∈ chartBasis k t (j + 1) := variable_mem_span _ (by simp)
  rw [planeRestrict_apply, lineRestrict_base_zero, subst_add ha, subst_C, subst_smul ha, subst_sub ha, ← hτΨ, subst_C,
    rationalHull_base Z hs, sub_self, smul_zero, add_zero]

include hτΨ in
lemma planeRestrict_ker [Fact p.Prime] [CharP k p] (x : Z.N) (hx : (x : Z.E.Q) ∈ Z.Kb) :
    localRing Z Ψ l hl τ hτ x = C (x : Z.E.Q) := by
  classical
  haveI : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  let φ : Z.Kb →+* series (n - (j + 1)) Z.E.Q := (localRing Z Ψ l hl τ hτ).comp (Subfield.inclusion Z.Kb_le)
  have key := eq_C_of_pullback (p := p) φ Z.Kb.subtype (fun z => planeRestrict_constantCoeff Z Ψ l hl τ hτ _) Z.us Z.opb_s.1
    (fun a => by
      rcases a with a | a
      · exact planeRestrict_residueField Z Ψ l hl τ hτ _ (Y.T.u a) (Z.us_eq.1 a)
      · have e : Subfield.inclusion Z.Kb_le (Z.us (.inr a)) = Z.b₀ :=
          Subtype.ext (Z.us_eq.2 a)
        show localRing Z Ψ l hl τ hτ (Subfield.inclusion Z.Kb_le (Z.us (.inr a))) = _
        rw [e, planeRestrict_base_zero Z Ψ l hl τ hτ hτΨ]
        exact congrArg C (Z.us_eq.2 a).symm) ⟨x, hx⟩
  exact key

noncomputable def restrictRing : Y.T.KK →+* series (n - (j + 1)) P := substitution (fun a => (Y.T.lift_int a).2) Y.T.taylorExpansion

lemma restrictRing_eq (x : Y.T.KK) : restrictRing (Y := Y) x = Y.T.restriction x := substHom_apply _ _ _

lemma apply_mem_field (F : OrthogonalFrame Y.T.toReductionSetting) (b : Fin F.M) : F.x b ∈ Y.T.KK := by
  rw [F.x_eq]
  exact Y.T.KK.sum_mem fun l _ => Y.T.KK.mul_mem (Y.T.le₂ (F.A_mem b l)) (Y.T.L_le _)

include hτΨ in
lemma planeRestrict_eval [Fact p.Prime] [CharP k p] (hK' : ∀ x : Y.T.KK, x.1 ∈ Y.T.K' → Y.T.restriction x = C x.1)
    (F : OrthogonalFrame Y.T.toReductionSetting) (b : Fin F.M) (w : Z.N) (hw : (w : Z.E.Q) = Z.E.i (F.x b)) :
    localRing Z Ψ l hl τ hτ w = map (Z.E.i : P →+* Z.E.Q) (Y.T.restriction ⟨F.x b, apply_mem_field F b⟩) := by
  have hw' : w = ∑ l', (⟨Z.E.i (F.A b l'), Z.Kb_le (embedding_mem_closure Z ⟨_, F.A_mem b l'⟩)⟩ : Z.N) *
      ⟨Z.E.i (η (F.h l')), embedding_mem_subfield Z (Y.T.L_le _)⟩ := Subtype.ext (by simp [hw, F.x_eq, map_sum])
  have hx' : (⟨F.x b, apply_mem_field F b⟩ : Y.T.KK) = ∑ l', (⟨F.A b l', Y.T.le₂ (F.A_mem b l')⟩ : Y.T.KK) *
      ⟨η (F.h l'), Y.T.L_le _⟩ := Subtype.ext (by simp [F.x_eq])
  rw [hw', map_sum, ← restrictRing_eq, hx', map_sum, map_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [map_mul, map_mul, map_mul, planeRestrict_ker Z Ψ l hl τ hτ hτΨ _ (embedding_mem_closure Z ⟨_, F.A_mem b l'⟩),
    planeRestrict_root Z Ψ l hl τ hτ hτΨ _ (F.h l') rfl, restrictRing_eq, restrictRing_eq, hK' _ (F.A_mem b l'), map_C]
  congr 1
  rw [LiftedReductionData.restriction]; exact congrArg _ (Y.T.lift_L (F.h l')).symm

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PlaneLineRestriction
