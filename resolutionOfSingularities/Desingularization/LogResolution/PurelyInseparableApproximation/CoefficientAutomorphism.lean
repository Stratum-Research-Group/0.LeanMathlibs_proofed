import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralTateSubring
open MvPolynomial IntermediateField

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m : ℕ} (P : Subfield H)
  (w : Fin m → H)

lemma norm_coeff_le_norm_aeval (hG : DeckTransformations.IsGaussVariables P w) (G : MvPolynomial (Fin m) P) (I : Fin m →₀ ℕ) :
    ‖((G.coeff I : P) : H)‖ ≤ ‖aeval w G‖ := by
  have := hG.2 (G.map P.subtype) (fun J => by rw [coeff_map]; exact (G.coeff J).2) I
  rw [coeff_map, eval_map] at this
  have e : aeval w G = eval₂ P.subtype w G := rfl
  rw [e]; exact this

lemma norm_aeval_le_of_norm_coeff_le (hw : ∀ j, ‖w j‖ ≤ 1) (G : MvPolynomial (Fin m) P) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ I, ‖((G.coeff I : P) : H)‖ ≤ M) : ‖aeval w G‖ ≤ M := by
  rw [aeval_def, eval₂_eq]
  apply norm_sum_le_of_forall_le _ _ hM
  intro d _
  rw [norm_mul]
  have h1 : ‖∏ i ∈ d.support, w i ^ d i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw j)
  calc ‖algebraMap P H (G.coeff d)‖ * ‖∏ i ∈ d.support, w i ^ d i‖ ≤ M * 1 :=
        mul_le_mul (h d) h1 (norm_nonneg _) hM
    _ = M := mul_one M

lemma norm_aeval_eq_of_norm_coeff_eq (hG : DeckTransformations.IsGaussVariables P w) (G1 G2 : MvPolynomial (Fin m) P)
    (h : ∀ I, ‖((G1.coeff I : P) : H)‖ = ‖((G2.coeff I : P) : H)‖) : ‖aeval w G1‖ = ‖aeval w G2‖ :=
  le_antisymm
    (norm_aeval_le_of_norm_coeff_le P w hG.1 G1 (norm_nonneg _) fun I => (h I).le.trans (norm_coeff_le_norm_aeval P w hG G2 I))
    (norm_aeval_le_of_norm_coeff_le P w hG.1 G2 (norm_nonneg _) fun I => (h I).ge.trans (norm_coeff_le_norm_aeval P w hG G1 I))

lemma algebraicIndependent_of_isGaussVariables (hG : DeckTransformations.IsGaussVariables P w) : AlgebraicIndependent P w := by
  rw [algebraicIndependent_iff_injective_aeval]
  intro G1 G2 h
  have h0 : aeval w (G1 - G2) = 0 := by rw [map_sub, h, sub_self]
  have hz : G1 - G2 = 0 := by
    ext I
    have := norm_coeff_le_norm_aeval P w hG (G1 - G2) I
    rw [h0, norm_zero] at this
    have : (((G1 - G2).coeff I : P) : H) = 0 := norm_le_zero_iff.1 this
    simpa using this
  exact sub_eq_zero.1 hz

abbrev adjoinRange : IntermediateField P H := IntermediateField.adjoin P (Set.range w)

variable {P w}

noncomputable def coeffAutOnAdjoin (hG : DeckTransformations.IsGaussVariables P w) (g : P ≃+* P) : adjoinRange P w ≃+* adjoinRange P w :=
  ((algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField.toRingEquiv.symm.trans
    (IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.mapEquiv (Fin m) g))).trans
    (algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField.toRingEquiv

lemma coeffAutOnAdjoin_aevalEquivField (hG : DeckTransformations.IsGaussVariables P w) (g : P ≃+* P) (G : MvPolynomial (Fin m) P) :
    coeffAutOnAdjoin hG g ((algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField (algebraMap _ (FractionRing _) G)) =
      (algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField (algebraMap _ (FractionRing _) (G.map (g : P →+* P))) := by
  simp [coeffAutOnAdjoin]

lemma coe_aevalEquivField_algebraMap (hG : DeckTransformations.IsGaussVariables P w) (G : MvPolynomial (Fin m) P) :
    (((algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField (algebraMap _ (FractionRing _) G) : adjoinRange P w) : H) =
      aeval w G :=
  (algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField_algebraMap_apply_coe G

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m : ℕ} {P : Subfield H}
  {w : Fin m → H}

noncomputable abbrev coeffAutOnRatFunc (g : P ≃+* P) : FractionRing (MvPolynomial (Fin m) P) ≃+*
    FractionRing (MvPolynomial (Fin m) P) :=
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.mapEquiv (Fin m) g)

lemma coeffAutOnRatFunc_symm_coeffAutOnRatFunc (g : P ≃+* P) (q : FractionRing (MvPolynomial (Fin m) P)) :
    coeffAutOnRatFunc (m := m) g.symm (coeffAutOnRatFunc g q) = q := by
  have : (coeffAutOnRatFunc (m := m) g.symm).toRingHom.comp (coeffAutOnRatFunc g).toRingHom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin m) P))
    apply RingHom.ext
    intro G
    simp [coeffAutOnRatFunc, MvPolynomial.map_map, MvPolynomial.map_id]
  exact RingHom.congr_fun this q

lemma coeffAutOnAdjoin_apply (hG : DeckTransformations.IsGaussVariables P w) (g : P ≃+* P) (z : adjoinRange P w) :
    coeffAutOnAdjoin hG g z = (algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField (coeffAutOnRatFunc g ((algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField.symm z)) :=
  rfl

lemma coeffAutOnAdjoin_symm_coeffAutOnAdjoin (hG : DeckTransformations.IsGaussVariables P w) (g : P ≃+* P) (z : adjoinRange P w) : coeffAutOnAdjoin hG g.symm (coeffAutOnAdjoin hG g z) = z := by
  rw [coeffAutOnAdjoin_apply, coeffAutOnAdjoin_apply, AlgEquiv.symm_apply_apply, coeffAutOnRatFunc_symm_coeffAutOnRatFunc, AlgEquiv.apply_symm_apply]

lemma norm_coeffAutOnAdjoin (hG : DeckTransformations.IsGaussVariables P w) (g : P ≃+* P) (hg : ∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖)
    (z : adjoinRange P w) : ‖((coeffAutOnAdjoin hG g z : adjoinRange P w) : H)‖ = ‖(z : H)‖ := by
  obtain ⟨a, b, hb, hq⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin m) P)
    ((algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField.symm z)
  have hz : z = (algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField (algebraMap _ _ a) /
      (algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField (algebraMap _ _ b) := by
    rw [← map_div₀, hq]; simp
  rw [hz, map_div₀, coeffAutOnAdjoin_aevalEquivField, coeffAutOnAdjoin_aevalEquivField]
  simp only [IntermediateField.coe_div]
  rw [coe_aevalEquivField_algebraMap hG, coe_aevalEquivField_algebraMap hG, coe_aevalEquivField_algebraMap hG, coe_aevalEquivField_algebraMap hG]
  rw [norm_div, norm_div, norm_aeval_eq_of_norm_coeff_eq P w hG (a.map _) a, norm_aeval_eq_of_norm_coeff_eq P w hG (b.map _) b]
  all_goals intro I; rw [MvPolynomial.coeff_map]; exact hg _

lemma adjoinVariables_eq_adjoinRange : DeckTransformations.adjoinVariables P w = (adjoinRange P w).toSubfield := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union, DeckTransformations.adjoinVariables]
  congr 1
  have : Set.range (algebraMap P H) = (P : Set H) := by
    ext x; constructor
    · rintro ⟨c, rfl⟩; exact c.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  rw [this, Subfield.closure_eq]

lemma coeffAutOnAdjoin_eq_self_of_mem_adjoinVariables (hG : DeckTransformations.IsGaussVariables P w) (g : P ≃+* P) (K' : Subfield H) (hK'P : K' ≤ P)
    (hgK : ∀ c : P, (c : H) ∈ K' → ((g c : P) : H) = c) (z : adjoinRange P w)
    (hz : (z : H) ∈ DeckTransformations.adjoinVariables K' w) : coeffAutOnAdjoin hG g z = z := by
  set e := (algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField
  set T : Subfield H :=
    (RingHom.eqLocusField (coeffAutOnAdjoin hG g).toRingHom (RingHom.id _)).map (adjoinRange P w).val.toRingHom
  have hmem : ∀ G : MvPolynomial (Fin m) P, G.map (g : P →+* P) = G → aeval w G ∈ T := by
    intro G hGg
    refine ⟨e (algebraMap _ _ G), ?_, coe_aevalEquivField_algebraMap hG G⟩
    show coeffAutOnAdjoin hG g (e (algebraMap _ _ G)) = e (algebraMap _ _ G)
    rw [coeffAutOnAdjoin_aevalEquivField, hGg]
  have hle : DeckTransformations.adjoinVariables K' w ≤ T := by
    apply sup_le
    · intro c hc
      have hcP : c ∈ P := hK'P hc
      have := hmem (MvPolynomial.C ⟨c, hcP⟩) (by
        rw [MvPolynomial.map_C]; congr 1; exact Subtype.ext (hgK ⟨c, hcP⟩ hc))
      rw [MvPolynomial.aeval_C] at this
      exact this
    · rw [Subfield.closure_le]
      rintro _ ⟨i, rfl⟩
      have := hmem (MvPolynomial.X i) (by rw [MvPolynomial.map_X])
      simpa using this
  obtain ⟨z', hz', hzz⟩ := hle hz
  have : z' = z := Subtype.ext hzz
  rw [← this]
  exact hz'

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation
