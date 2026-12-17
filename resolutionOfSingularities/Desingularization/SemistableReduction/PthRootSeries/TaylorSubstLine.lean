import Desingularization.SemistableReduction.PthRootSeries.CompositumClosure
import Desingularization.SemistableReduction.PthRootSeries.RestrictionRingHom
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorLineSubstitution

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
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

noncomputable def hullInCarrier : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q :=
  (mapAlgHom Z.E.i).comp (Y.T.H.ex.comp (IntermediateField.topEquiv (F := k) (E := K)).symm.toAlgHom)

lemma hullInCarrier_apply (h : K) : hullInCarrier Z h = map (Z.E.i : P →+* Z.E.Q) (Y.T.H.ex ⟨h, trivial⟩) := rfl

lemma adjoinInitial_le_succ : adjoinInitial k t j ≤ adjoinInitial k t (j + 1) :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono fun m (hm : (m : ℕ) < j) => by
    show (m : ℕ) < j + 1; omega)

lemma hullInCarrier_of_mem_adjoinInitial {b : K} (hb : b ∈ adjoinInitial k t (j + 1)) :
    hullInCarrier Z b = C (Z.E.i (η b)) := by
  rw [hullInCarrier_apply, Y.T.H.base ⟨b, trivial⟩ (Y.B₀_eq ▸ hb), map_C]; rfl

lemma hullInCarrier_isContractiveFiberMap : IsContractivePolydiscMap (adjoinInitial k t j) (Z.E.i.comp η) (hullInCarrier Z) where
  const h := by rw [hullInCarrier_apply, constantCoeff_map, Y.T.H.const]; rfl
  contr h I := by
    rw [hullInCarrier_apply, coeff_map]
    show ‖Z.E.i (coeff I (Y.T.H.ex ⟨h, trivial⟩))‖ ≤ ‖Z.E.i (η h)‖
    rw [Z.E.iso, Z.E.iso]
    by_cases h0 : h = 0
    · subst h0
      have : (⟨0, trivial⟩ : (⊤ : IntermediateField k K)) = 0 := rfl
      rw [this, map_zero, map_zero, norm_zero]; exact norm_nonneg _
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, Y.T.H.const]
    · exact (Y.T.H.cls ⟨h, trivial⟩ (fun e => h0 (congrArg Subtype.val e)) I hI).le
  cst b hb := by rw [hullInCarrier_of_mem_adjoinInitial Z (adjoinInitial_le_succ hb)]; rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) {m : ℕ} (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
  (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q) (hl : Z.IsLiftToDisc (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l)

noncomputable def taylorSubstLine : Z.N →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Z.E.Q := compSubst (fun a => (hl.1 a).2) Z.taylor

lemma taylorSubstLine_apply (x : Z.N) : taylorSubstLine Z Ψ l hl x = subst l (Z.taylor x) := compSubst_apply _ _ _

lemma norm_coeff_taylorSubstLine_le (x : Z.N) (I : Fin m →₀ ℕ) : ‖coeff I (taylorSubstLine Z Ψ l hl x)‖ ≤ ‖x‖ :=
  norm_coeff_compSubst_le _ (fun a => (hl.1 a).1) Z.taylor x (norm_nonneg _) (Z.norm_coeff_taylor_le x) I

lemma constantCoeff_taylorSubstLine (x : Z.N) : constantCoeff (taylorSubstLine Z Ψ l hl x) = x := by
  rw [taylorSubstLine, constantCoeff_compSubst, Z.constantCoeff_taylor]

lemma taylorSubstLine_coeffEmbedding (x : Z.N) (g : Y.T.K') (hx : (x : Z.E.Q) = Z.κ g) : taylorSubstLine Z Ψ l hl x = C (x : Z.E.Q) := by
  rw [taylorSubstLine_apply]; exact hl.2.2.1 g x hx

lemma taylorSubstLine_eq_map_of_eq_embedding (x : Z.N) (h : K) (hx : (x : Z.E.Q) = Z.E.i (η h)) :
    taylorSubstLine Z Ψ l hl x = map (Z.E.i : P →+* Z.E.Q) (Ψ h) := by
  rw [taylorSubstLine_apply]; exact hl.2.1 h x hx

lemma taylorSubstLine_variableValue : taylorSubstLine Z Ψ l hl Z.b₀ = C (Z.b₀ : Z.E.Q) + (Z.E.i W.lam)⁻¹ •
    (map (Z.E.i : P →+* Z.E.Q) (Ψ (lastInitialCoord t hj)) - C (Z.E.i (η (lastInitialCoord t hj)))) := by
  have hb : Z.b₀ = Z.ε (.inr 0) := (Z.ε_eq.2 0).symm
  have ha := hasSubst_of_constantCoeff_zero fun a => (hl.1 a).2
  rw [taylorSubstLine_apply, hb, Z.taylor_ambientCoords, subst_add ha, subst_C, subst_X ha, hl.2.2.2 0]

variable (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q) (hτ : ∀ a, CoeffsNormLeOne (τ a) ∧ constantCoeff (τ a) = 0)
  (hτΨ : ∀ h, hullInCarrier Z h = subst τ (map (Z.E.i : P →+* Z.E.Q) (Ψ h)))

noncomputable def taylorSubstLineVertical : Z.N →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q := compSubst (fun a => (hτ a).2) (taylorSubstLine Z Ψ l hl)

lemma taylorSubstLineVertical_apply (x : Z.N) : taylorSubstLineVertical Z Ψ l hl τ hτ x = subst τ (taylorSubstLine Z Ψ l hl x) := compSubst_apply _ _ _

lemma constantCoeff_taylorSubstLineVertical (x : Z.N) : constantCoeff (taylorSubstLineVertical Z Ψ l hl τ hτ x) = x := by
  rw [taylorSubstLineVertical, constantCoeff_compSubst, constantCoeff_taylorSubstLine]

lemma taylorSubstLineVertical_coeffEmbedding (x : Z.N) (g : Y.T.K') (hx : (x : Z.E.Q) = Z.κ g) :
    taylorSubstLineVertical Z Ψ l hl τ hτ x = C (x : Z.E.Q) := by
  rw [taylorSubstLineVertical_apply, taylorSubstLine_coeffEmbedding Z Ψ l hl x g hx, subst_C]

include hτΨ in
lemma taylorSubstLineVertical_eq_map_expansion (x : Z.N) (h : K) (hx : (x : Z.E.Q) = Z.E.i (η h)) :
    taylorSubstLineVertical Z Ψ l hl τ hτ x = map (Z.E.i : P →+* Z.E.Q) (Y.T.H.ex ⟨h, trivial⟩) := by
  rw [taylorSubstLineVertical_apply, taylorSubstLine_eq_map_of_eq_embedding Z Ψ l hl x h hx, ← hτΨ, hullInCarrier_apply]

include hτΨ in
lemma taylorSubstLineVertical_variableValue : taylorSubstLineVertical Z Ψ l hl τ hτ Z.b₀ = C (Z.b₀ : Z.E.Q) := by
  have ha := hasSubst_of_constantCoeff_zero fun a => (hτ a).2
  have hs : lastInitialCoord t hj ∈ adjoinInitial k t (j + 1) := mem_adjoinInitial_of_lt _ (by simp)
  rw [taylorSubstLineVertical_apply, taylorSubstLine_variableValue, subst_add ha, subst_C, subst_smul ha, subst_sub ha, ← hτΨ, subst_C,
    hullInCarrier_of_mem_adjoinInitial Z hs, sub_self, smul_zero, add_zero]

include hτΨ in
lemma taylorSubstLineVertical_of_mem_baseField [Fact p.Prime] [CharP k p] (x : Z.N) (hx : (x : Z.E.Q) ∈ Z.Kb) :
    taylorSubstLineVertical Z Ψ l hl τ hτ x = C (x : Z.E.Q) := by
  classical
  haveI : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  let φ : Z.Kb →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) Z.E.Q := (taylorSubstLineVertical Z Ψ l hl τ hτ).comp (Subfield.inclusion Z.Kb_le)
  have key := eq_C_of_eq_C_on_pBasis (p := p) φ Z.Kb.subtype (fun z => constantCoeff_taylorSubstLineVertical Z Ψ l hl τ hτ _) Z.us Z.opb_s.1
    (fun a => by
      rcases a with a | a
      · exact taylorSubstLineVertical_coeffEmbedding Z Ψ l hl τ hτ _ (Y.T.u a) (Z.us_eq.1 a)
      · have e : Subfield.inclusion Z.Kb_le (Z.us (.inr a)) = Z.b₀ :=
          Subtype.ext (Z.us_eq.2 a)
        show taylorSubstLineVertical Z Ψ l hl τ hτ (Subfield.inclusion Z.Kb_le (Z.us (.inr a))) = _
        rw [e, taylorSubstLineVertical_variableValue Z Ψ l hl τ hτ hτΨ]
        exact congrArg C (Z.us_eq.2 a).symm) ⟨x, hx⟩
  exact key

noncomputable def restrictionSubst : Y.T.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - (j + 1)) P := compSubst (fun a => (Y.T.lift_int a).2) Y.T.taylor

lemma restrictionSubst_apply (x : Y.T.KK) : restrictionSubst (Y := Y) x = Y.T.restriction x := compSubst_apply _ _ _

lemma basis_mem_ambientField (F : OrthonormalFlagFrame Y.T.toTangentSetting) (b : Fin F.M) : F.x b ∈ Y.T.KK := by
  rw [F.x_eq]
  exact Y.T.KK.sum_mem fun l _ => Y.T.KK.mul_mem (Y.T.le₂ (F.A_mem b l)) (Y.T.L_le _)

include hτΨ in
lemma taylorSubstLineVertical_basis_eq_map_restriction [Fact p.Prime] [CharP k p] (hK' : ∀ x : Y.T.KK, x.1 ∈ Y.T.K' → Y.T.restriction x = C x.1)
    (F : OrthonormalFlagFrame Y.T.toTangentSetting) (b : Fin F.M) (w : Z.N) (hw : (w : Z.E.Q) = Z.E.i (F.x b)) :
    taylorSubstLineVertical Z Ψ l hl τ hτ w = map (Z.E.i : P →+* Z.E.Q) (Y.T.restriction ⟨F.x b, basis_mem_ambientField F b⟩) := by
  have hw' : w = ∑ l', (⟨Z.E.i (F.A b l'), Z.Kb_le (embedding_mem_baseField Z ⟨_, F.A_mem b l'⟩)⟩ : Z.N) *
      ⟨Z.E.i (η (F.h l')), embedding_mem_seriesField Z (Y.T.L_le _)⟩ := Subtype.ext (by simp [hw, F.x_eq, map_sum])
  have hx' : (⟨F.x b, basis_mem_ambientField F b⟩ : Y.T.KK) = ∑ l', (⟨F.A b l', Y.T.le₂ (F.A_mem b l')⟩ : Y.T.KK) *
      ⟨η (F.h l'), Y.T.L_le _⟩ := Subtype.ext (by simp [F.x_eq])
  rw [hw', map_sum, ← restrictionSubst_apply, hx', map_sum, map_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [map_mul, map_mul, map_mul, taylorSubstLineVertical_of_mem_baseField Z Ψ l hl τ hτ hτΨ _ (embedding_mem_baseField Z ⟨_, F.A_mem b l'⟩),
    taylorSubstLineVertical_eq_map_expansion Z Ψ l hl τ hτ hτΨ _ (F.h l') rfl, restrictionSubst_apply, restrictionSubst_apply, hK' _ (F.A_mem b l'), map_C]
  congr 1
  rw [HullSetting.restriction]; exact congrArg _ (Y.T.lift_L (F.h l')).symm

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorLineSubstitution
