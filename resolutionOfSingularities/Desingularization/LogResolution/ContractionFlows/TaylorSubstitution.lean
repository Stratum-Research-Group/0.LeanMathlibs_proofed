import Desingularization.LogResolution.ContractionFlows.CompositumSubfield
import Desingularization.LogResolution.ContractionFlows.RestrictedTaylorHom
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

section
variable {k P Q : Type u} [Field k] [NormedField P] [NormedField Q] [Algebra k P] [Algebra k Q]

noncomputable def mapAlgHom {σ : Type} (i : P →ₐ[k] Q) : MvPowerSeries σ P →ₐ[k] MvPowerSeries σ Q :=
  { MvPowerSeries.map (i : P →+* Q) with
    commutes' := fun c => by
      ext I
      simp only [MvPowerSeries.algebraMap_apply, RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe,
        MonoidHom.toOneHom_coe, MonoidHom.coe_coe, MvPowerSeries.map_C, RingHom.coe_coe, AlgHom.commutes] }

lemma mapAlgHom_apply {σ : Type} (i : P →ₐ[k] Q) (f : MvPowerSeries σ P) :
    mapAlgHom i f = MvPowerSeries.map (i : P →+* Q) f := rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

noncomputable def hullExpansionInExt : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q :=
  (mapAlgHom Z.E.i).comp (Y.T.H.ex.comp (IntermediateField.topEquiv (F := k) (E := K)).symm.toAlgHom)

lemma hullExpansionInExt_apply (h : K) : hullExpansionInExt Z h = map (Z.E.i : P →+* Z.E.Q) (Y.T.H.ex ⟨h, trivial⟩) := rfl

lemma baseSubfield_le_succ : baseSubfield k t j ≤ baseSubfield k t (j + 1) :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono fun m (hm : (m : ℕ) < j) => by
    show (m : ℕ) < j + 1; omega)

lemma hullExpansionInExt_of_mem_baseSubfield_succ {b : K} (hb : b ∈ baseSubfield k t (j + 1)) :
    hullExpansionInExt Z b = C (Z.E.i (η b)) := by
  rw [hullExpansionInExt_apply, Y.T.H.base ⟨b, trivial⟩ (Y.B₀_eq ▸ hb), map_C]; rfl

lemma isContractingPolydisc_hullExpansionInExt : IsContractingPolydisc (baseSubfield k t j) (Z.E.i.comp η) (hullExpansionInExt Z) where
  const h := by rw [hullExpansionInExt_apply, constantCoeff_map, Y.T.H.const]; rfl
  contr h I := by
    rw [hullExpansionInExt_apply, coeff_map]
    show ‖Z.E.i (coeff I (Y.T.H.ex ⟨h, trivial⟩))‖ ≤ ‖Z.E.i (η h)‖
    rw [Z.E.iso, Z.E.iso]
    by_cases h0 : h = 0
    · subst h0
      have : (⟨0, trivial⟩ : (⊤ : IntermediateField k K)) = 0 := rfl
      rw [this, map_zero, map_zero, norm_zero]; exact norm_nonneg _
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, Y.T.H.const]
    · exact (Y.T.H.cls ⟨h, trivial⟩ (fun e => h0 (congrArg Subtype.val e)) I hI).le
  cst b hb := by rw [hullExpansionInExt_of_mem_baseSubfield_succ Z (baseSubfield_le_succ hb)]; rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) {m : ℕ} (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
  (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) (hl : Z.IsLiftToFiber (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l)

noncomputable def lineSubstTaylor : Z.N →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q := compSubst (fun a => (hl.1 a).2) Z.taylor

lemma lineSubstTaylor_apply (x : Z.N) : lineSubstTaylor Z Ψ l hl x = subst l (Z.taylor x) := compSubst_apply _ _ _

lemma norm_coeff_lineSubstTaylor_le (x : Z.N) (I : Fin m →₀ ℕ) : ‖coeff I (lineSubstTaylor Z Ψ l hl x)‖ ≤ ‖x‖ :=
  norm_coeff_compSubst_le _ (fun a => (hl.1 a).1) Z.taylor x (norm_nonneg _) (Z.norm_coeff_taylor_le x) I

lemma constantCoeff_lineSubstTaylor (x : Z.N) : constantCoeff (lineSubstTaylor Z Ψ l hl x) = x := by
  rw [lineSubstTaylor, constantCoeff_compSubst, Z.constantCoeff_taylor]

lemma lineSubstTaylor_of_eq_coeffFieldEmbedding (x : Z.N) (g : Y.T.K') (hx : (x : Z.E.Q) = Z.κ g) : lineSubstTaylor Z Ψ l hl x = C (x : Z.E.Q) := by
  rw [lineSubstTaylor_apply]; exact hl.2.2.1 g x hx

lemma lineSubstTaylor_of_eq_embedding_comp (x : Z.N) (h : K) (hx : (x : Z.E.Q) = Z.E.i (η h)) :
    lineSubstTaylor Z Ψ l hl x = map (Z.E.i : P →+* Z.E.Q) (Ψ h) := by
  rw [lineSubstTaylor_apply]; exact hl.2.1 h x hx

lemma lineSubstTaylor_variableImage : lineSubstTaylor Z Ψ l hl Z.b₀ = C (Z.b₀ : Z.E.Q) + (Z.E.i W.lam)⁻¹ •
    (map (Z.E.i : P →+* Z.E.Q) (Ψ (lastCoord t hj)) - C (Z.E.i (η (lastCoord t hj)))) := by
  have hb : Z.b₀ = Z.ε (.inr 0) := (Z.ε_eq.2 0).symm
  have ha := hasSubst_of_constantCoeff_zero fun a => (hl.1 a).2
  rw [lineSubstTaylor_apply, hb, Z.taylor_ambientCoords, subst_add ha, subst_C, subst_X ha, hl.2.2.2 0]

variable (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q) (hτ : ∀ a, Desingularization.LogResolution.AlgClosedValuedFields.CoeffNormLeOne (τ a) ∧ constantCoeff (τ a) = 0)
  (hτΨ : ∀ h, hullExpansionInExt Z h = subst τ (map (Z.E.i : P →+* Z.E.Q) (Ψ h)))

noncomputable def doubleSubstTaylor : Z.N →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q := compSubst (fun a => (hτ a).2) (lineSubstTaylor Z Ψ l hl)

lemma doubleSubstTaylor_apply (x : Z.N) : doubleSubstTaylor Z Ψ l hl τ hτ x = subst τ (lineSubstTaylor Z Ψ l hl x) := compSubst_apply _ _ _

lemma constantCoeff_doubleSubstTaylor (x : Z.N) : constantCoeff (doubleSubstTaylor Z Ψ l hl τ hτ x) = x := by
  rw [doubleSubstTaylor, constantCoeff_compSubst, constantCoeff_lineSubstTaylor]

lemma doubleSubstTaylor_of_eq_coeffFieldEmbedding (x : Z.N) (g : Y.T.K') (hx : (x : Z.E.Q) = Z.κ g) :
    doubleSubstTaylor Z Ψ l hl τ hτ x = C (x : Z.E.Q) := by
  rw [doubleSubstTaylor_apply, lineSubstTaylor_of_eq_coeffFieldEmbedding Z Ψ l hl x g hx, subst_C]

include hτΨ in
lemma doubleSubstTaylor_of_eq_embedding_comp (x : Z.N) (h : K) (hx : (x : Z.E.Q) = Z.E.i (η h)) :
    doubleSubstTaylor Z Ψ l hl τ hτ x = map (Z.E.i : P →+* Z.E.Q) (Y.T.H.ex ⟨h, trivial⟩) := by
  rw [doubleSubstTaylor_apply, lineSubstTaylor_of_eq_embedding_comp Z Ψ l hl x h hx, ← hτΨ, hullExpansionInExt_apply]

include hτΨ in
lemma doubleSubstTaylor_variableImage : doubleSubstTaylor Z Ψ l hl τ hτ Z.b₀ = C (Z.b₀ : Z.E.Q) := by
  have ha := hasSubst_of_constantCoeff_zero fun a => (hτ a).2
  have hs : lastCoord t hj ∈ baseSubfield k t (j + 1) := mem_baseSubfield_of_lt _ (by simp)
  rw [doubleSubstTaylor_apply, lineSubstTaylor_variableImage, subst_add ha, subst_C, subst_smul ha, subst_sub ha, ← hτΨ, subst_C,
    hullExpansionInExt_of_mem_baseSubfield_succ Z hs, sub_self, smul_zero, add_zero]

include hτΨ in
lemma doubleSubstTaylor_of_mem_coeffSubfield [Fact p.Prime] [CharP k p] (x : Z.N) (hx : (x : Z.E.Q) ∈ Z.Kb) :
    doubleSubstTaylor Z Ψ l hl τ hτ x = C (x : Z.E.Q) := by
  classical
  haveI : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  let φ : Z.Kb →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q := (doubleSubstTaylor Z Ψ l hl τ hτ).comp (Subfield.inclusion Z.Kb_le)
  have key := eq_C_of_eq_C_on_pBasis (p := p) φ Z.Kb.subtype (fun z => constantCoeff_doubleSubstTaylor Z Ψ l hl τ hτ _) Z.us Z.opb_s.1
    (fun a => by
      rcases a with a | a
      · exact doubleSubstTaylor_of_eq_coeffFieldEmbedding Z Ψ l hl τ hτ _ (Y.T.u a) (Z.us_eq.1 a)
      · have e : Subfield.inclusion Z.Kb_le (Z.us (.inr a)) = Z.b₀ :=
          Subtype.ext (Z.us_eq.2 a)
        show doubleSubstTaylor Z Ψ l hl τ hτ (Subfield.inclusion Z.Kb_le (Z.us (.inr a))) = _
        rw [e, doubleSubstTaylor_variableImage Z Ψ l hl τ hτ hτΨ]
        exact congrArg C (Z.us_eq.2 a).symm) ⟨x, hx⟩
  exact key

noncomputable def restrictTaylorSubst : Y.T.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) P := compSubst (fun a => (Y.T.lift_int a).2) Y.T.taylor

lemma restrictTaylorSubst_eq_restrictTaylor (x : Y.T.KK) : restrictTaylorSubst (Y := Y) x = Y.T.restrictTaylor x := compSubst_apply _ _ _

lemma basis_mem_ambientField (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (b : Fin F.M) : F.x b ∈ Y.T.KK := by
  rw [F.x_eq]
  exact Y.T.KK.sum_mem fun l _ => Y.T.KK.mul_mem (Y.T.le₂ (F.A_mem b l)) (Y.T.L_le _)

include hτΨ in
lemma doubleSubstTaylor_of_eq_basis [Fact p.Prime] [CharP k p] (hK' : ∀ x : Y.T.KK, x.1 ∈ Y.T.K' → Y.T.restrictTaylor x = C x.1)
    (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (b : Fin F.M) (w : Z.N) (hw : (w : Z.E.Q) = Z.E.i (F.x b)) :
    doubleSubstTaylor Z Ψ l hl τ hτ w = map (Z.E.i : P →+* Z.E.Q) (Y.T.restrictTaylor ⟨F.x b, basis_mem_ambientField F b⟩) := by
  have hw' : w = ∑ l', (⟨Z.E.i (F.A b l'), Z.Kb_le (embedding_mem_coeffSubfield Z ⟨_, F.A_mem b l'⟩)⟩ : Z.N) *
      ⟨Z.E.i (η (F.h l')), embedding_mem_ambientField Z (Y.T.L_le _)⟩ := Subtype.ext (by simp [hw, F.x_eq, map_sum])
  have hx' : (⟨F.x b, basis_mem_ambientField F b⟩ : Y.T.KK) = ∑ l', (⟨F.A b l', Y.T.le₂ (F.A_mem b l')⟩ : Y.T.KK) *
      ⟨η (F.h l'), Y.T.L_le _⟩ := Subtype.ext (by simp [F.x_eq])
  rw [hw', map_sum, ← restrictTaylorSubst_eq_restrictTaylor, hx', map_sum, map_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [map_mul, map_mul, map_mul, doubleSubstTaylor_of_mem_coeffSubfield Z Ψ l hl τ hτ hτΨ _ (embedding_mem_coeffSubfield Z ⟨_, F.A_mem b l'⟩),
    doubleSubstTaylor_of_eq_embedding_comp Z Ψ l hl τ hτ hτΨ _ (F.h l') rfl, restrictTaylorSubst_eq_restrictTaylor, restrictTaylorSubst_eq_restrictTaylor, hK' _ (F.A_mem b l'), map_C]
  congr 1
  rw [SettingWithHull.restrictTaylor]; exact congrArg _ (Y.T.lift_L (F.h l')).symm

end

end Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution
