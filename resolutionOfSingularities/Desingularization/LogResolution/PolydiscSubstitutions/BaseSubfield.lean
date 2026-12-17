import Desingularization.LogResolution.PolydiscSubstitutions.BaseSeriesAtStart
import Desingularization.LogResolution.PolydiscSubstitutions.ApproxBySumPPow
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section

lemma hasSubst_of_constantCoeff_eq_zero {σ τ : Type} [Finite σ] {R : Type*} [CommRing R] (a : σ → MvPowerSeries τ R)
    (ha : ∀ s, constantCoeff (a s) = 0) : HasSubst a :=
  ⟨fun s => by rw [ha s]; exact IsNilpotent.zero, fun _ => Set.toFinite _⟩

variable {k F P Q : Type u} [Field k] [Field F] [Algebra k F] [NormedField P] [Algebra k P]
  [NormedField Q] [Algebra k Q]

lemma isVirtualCoordinates_comp_of_isometry {p : ℕ} {σ : Type} {η : F →ₐ[k] P} {Φ : F →ₐ[k] MvPowerSeries σ P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
    (i : P →ₐ[k] Q) (hi : ∀ x, ‖i x‖ = ‖x‖) :
    Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (i.comp η) ((MvPowerSeries.mapAlgHom (σ := σ) i).comp Φ) := by
  classical
  refine ⟨fun h => ?_, fun h I => ?_, fun N m c hc => ?_⟩
  · simp only [AlgHom.comp_apply, MvPowerSeries.mapAlgHom_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hΦ.const]
    rfl
  · simp only [AlgHom.comp_apply, MvPowerSeries.mapAlgHom_apply]
    rw [coeff_map]
    erw [hi, hi]; exact hΦ.contr h I
  · obtain ⟨r, h, a, ha, hg⟩ := hΦ.gen N m c hc
    refine ⟨r, h, fun s => i (a s), fun s => ?_, fun I hI => ?_⟩
    · simp only [AlgHom.comp_apply]; rw [hi, hi]; exact ha s
    · have e : coeff I (∑ s, i (a s) • ((MvPowerSeries.mapAlgHom (σ := σ) i).comp Φ) (h s)) =
          i (coeff I (∑ s, a s • Φ (h s))) := by
        simp [map_sum, smul_eq_mul, MvPowerSeries.mapAlgHom_apply, coeff_map]
      rw [e, hg I hI, coeff_X, coeff_X]
      split_ifs <;> simp

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y}

lemma baseSubfield_le_succ : baseSubfield k t j ≤ baseSubfield k t (j + 1) :=
  IntermediateField.adjoin.mono k _ _ (Set.image_mono fun m (hm : (m : ℕ) < j) =>
    show (m : ℕ) < j + 1 by omega)

lemma map_perfectSubfield_le_fieldRange_coeffFieldEmbedding (Z : FlowStartData W) : Y.T.P₀.map (Z.E.i : P →+* Z.E.Q) ≤ Z.κ.fieldRange := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
  refine RingHom.mem_fieldRange.2 ⟨⟨y, Y.T.le₁ hy⟩, ?_⟩
  exact coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z _ (W.apply_eq_C_of_mem_perfectSubfield _ hy)

lemma embedding_mem_fieldRange_of_mem_baseSubfield (Z : FlowStartData W) (h : K) (hh : h ∈ baseSubfield k t j) : Z.E.i (η h) ∈ Z.κ.fieldRange := by
  have h1 : h ∈ Y.T.B₀ := by rw [Y.B₀_eq]; exact baseSubfield_le_succ hh
  refine RingHom.mem_fieldRange.2 ⟨⟨η h, Y.T.B₀_le h h1⟩, ?_⟩
  exact coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z _ (W.apply_eq_C_of_base _ h hh rfl)

lemma fieldRange_coeffFieldEmbedding_le_ambientField (Z : FlowStartData W) : Z.κ.fieldRange ≤ Z.N := by
  intro x hx
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
  exact coeffFieldEmbedding_mem_ambientField Z y

lemma embedding_mem_ambientField (Z : FlowStartData W) (h : K) : Z.E.i (η h) ∈ Z.N :=
  imageAmbientField_le_ambientField Z (embedding_mem_imageAmbientField Z ⟨η h, Y.T.L_le h⟩)

lemma sphericallyComplete_fieldRange_coeffFieldEmbedding (Z : FlowStartData W) : Desingularization.AbsorbingWords.SphericallyComplete Z.κ.fieldRange :=
  sphericallyComplete_of_surjective_isometry Z.κ.rangeRestrictField (RingHom.rangeRestrictField_bijective _).2
    (fun x y => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact Z.κ_iso (x - y)) Y.T.sph

lemma isOrthonormalPBasis_rangeRestrict_baseCoords (Z : FlowStartData W) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => Z.κ.rangeRestrictField (Y.T.u i)) :=
  isOrthonormalPBasis_map_of_surjective_isometry Z.κ.rangeRestrictField (RingHom.rangeRestrictField_bijective _).2 (fun x => Z.κ_iso x) Y.T.opb

lemma taylor_embedding_eq_subst_seriesEmbedding (Z : FlowStartData W) (h : K) : Z.taylor ⟨Z.E.i (η h), embedding_mem_ambientField Z h⟩ =
    subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      ((MvPowerSeries.mapAlgHom (σ := Fin n) Z.E.i) (Y.T.Φ h)) := by
  rw [Z.tay₀ ⟨η h, Y.T.L_le h⟩ ⟨_, embedding_mem_ambientField Z h⟩ rfl, Y.T.taylor_map_eq_subst h, MvPowerSeries.mapAlgHom_apply,
    map_subst (hasSubst_of_constantCoeff_eq_zero _ fun _ => constantCoeff_X _),
    subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero _ fun _ => by simp) (hasSubst_of_constantCoeff_eq_zero _ fun s => by
      rcases s with s | s
      · simp
      · exact s.elim0)]
  congr 1
  funext m
  rw [map_X, subst_X (hasSubst_of_constantCoeff_eq_zero _ fun s => by
      rcases s with s | s
      · simp
      · exact s.elim0)]
  rfl

lemma exists_sum_baseSubfield_mul_pow_norm_sub_lt [Fact p.Prime] [CharP k p] (Z : FlowStartData W) (v : Valuation K ℝ≥0) (s : ℕ)
    (hv : ∀ g, ‖η g‖ = v g) {G : GroundField p K v} {e' : ℕ} (hfr : ValuedPBasisFrame k p v G t s e') (hs : s ≤ j) (h : K) (N : ℕ) (hh : h ≠ 0) :
    ∃ (r : ℕ) (b a : Fin r → K), (∀ x, b x ∈ baseSubfield k t j) ∧
      (∀ x, ‖(Z.E.i.comp η) (b x * a x ^ p ^ N)‖ ≤ ‖(Z.E.i.comp η) h‖) ∧
      ‖(Z.E.i.comp η) (h - ∑ x, b x * a x ^ p ^ N)‖ < ‖(Z.E.i.comp η) h‖ := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨r, b, a, hb, h1, h2⟩ := exists_fin_of_isApproxBySumPPow (isApproxBySumPPow_of_isGradedPBasis (B := (baseSubfield k t j : Set K)) Fact.out hfr.gr
    (fun m => IntermediateField.subset_adjoin k _ ⟨m.1, lt_of_lt_of_le m.2 hs, rfl⟩)
    (fun x hx y hy => mul_mem hx hy) (fun x hx => pow_mem hx p) (one_mem _) N h hh)
  have e : ∀ x, ‖(Z.E.i.comp η) x‖ = v x := fun x => by rw [AlgHom.comp_apply, Z.E.iso, hv]
  refine ⟨r, b, a, hb, fun x => ?_, ?_⟩
  · rw [e, e]; exact_mod_cast h1 x
  · rw [e, e]; exact_mod_cast h2

end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
