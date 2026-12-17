import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma taylorImmediate_mem_boundedSubalgebra (x : Y.T.K') : Y.tay' x ∈ G.O := (G.O_eq _).2 ⟨‖(x : P)‖, Y.tay'_le x⟩

noncomputable def compTaylorHom : Y.T.K' →+* G.E := G.ψ.comp (Y.tay'.codRestrict G.O (taylorImmediate_mem_boundedSubalgebra Y G))

lemma compTaylorHom_apply (x : Y.T.K') : compTaylorHom Y G x = G.ψ ⟨Y.tay' x, taylorImmediate_mem_boundedSubalgebra Y G x⟩ := rfl

lemma supNorm_taylorImmediate (x : Y.T.K') : Desingularization.NonarchimedeanAnalysis.supNorm (Y.tay' x) = ‖(x : P)‖ := by
  apply le_antisymm
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (Y.tay'_le x)
  · have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ⟨‖(x : P)‖, Y.tay'_le x⟩ 0
    rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, Y.tay'_c] at h

lemma norm_compTaylorHom (x : Y.T.K') : ‖compTaylorHom Y G x‖ = ‖(x : P)‖ := by
  rw [compTaylorHom_apply, G.iso]
  exact supNorm_taylorImmediate Y x

lemma coe_algebraMap_boundedSubalgebra (c : P) : ((algebraMap P G.O c : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C c := by
  rw [Subalgebra.coe_algebraMap]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C (Fin j) P c

lemma compTaylorHom_of_mem_perfectSubfield (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = C (x : P)) (x : Y.T.K')
    (hx : (x : P) ∈ Y.T.P₀) : compTaylorHom Y G x = G.ψ (algebraMap P G.O x) := by
  rw [compTaylorHom_apply]
  congr 1
  apply Subtype.ext
  rw [coe_algebraMap_boundedSubalgebra]
  exact h4 x hx

lemma compTaylorHom_baseCoords (i : Fin j) :
    compTaylorHom Y G (Y.T.u i) = G.ψ (algebraMap P G.O (Y.T.u i : P)) + G.ψ (G.u i) := by
  rw [compTaylorHom_apply, ← map_add]
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_add, coe_algebraMap_boundedSubalgebra, G.u_eq]
  exact Y.tay'_u i

lemma compTaylorHom_eq_embedding_of_eq_map_generator (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m) (m : Fin j) (x : Y.T.K')
    (hx : (x : P) = η (t (Fin.castLE hj m))) : compTaylorHom Y G x = G.ψ (β m) := by
  rw [compTaylorHom_apply]
  congr 1
  apply Subtype.ext
  rw [hβ]
  exact h6 m x hx

lemma charP_gaussField [CharP k p] [Fact p.Prime] : CharP G.E p := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  rw [← map_natCast G.ψ, ← map_natCast (algebraMap P G.O), CharP.cast_eq_zero, map_zero, map_zero]

noncomputable def eqLocusSubfield {H : Type u} [Field H] (T₁ T₂ : G.E →+* H) : Subfield P :=
  (((T₁.comp (compTaylorHom Y G)).eqLocusField (T₂.comp (compTaylorHom Y G)))).map Y.T.K'.subtype

lemma mem_eqLocusSubfield_iff {H : Type u} [Field H] (T₁ T₂ : G.E →+* H) (x : P) :
    x ∈ eqLocusSubfield Y G T₁ T₂ ↔ ∃ hx : x ∈ Y.T.K', T₁ (compTaylorHom Y G ⟨x, hx⟩) = T₂ (compTaylorHom Y G ⟨x, hx⟩) := by
  unfold eqLocusSubfield
  rw [Subfield.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

lemma map_mem_eqLocusSubfield_of_mem_baseField (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = C (x : P))
    (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m)
    {H : Type u} [Field H] (T₁ T₂ : G.E →+* H)
    (hc : ∀ c : P, T₁ (G.ψ (algebraMap P G.O c)) = T₂ (G.ψ (algebraMap P G.O c)))
    (hb : ∀ m, T₁ (G.ψ (β m)) = T₂ (G.ψ (β m))) :
    ∀ h ∈ Y.T.B₀, η h ∈ eqLocusSubfield Y G T₁ T₂ := by
  have hk : ∀ c : k, algebraMap k P c ∈ eqLocusSubfield Y G T₁ T₂ := fun c => by
    have hc0 := Y.T.P₀_k c
    rw [mem_eqLocusSubfield_iff]
    refine ⟨Y.T.le₁ hc0, ?_⟩
    rw [compTaylorHom_of_mem_perfectSubfield Y G h4 _ hc0]
    exact hc _
  let E₀ : IntermediateField k P := (eqLocusSubfield Y G T₁ T₂).toIntermediateField hk
  have hle : baseSubfield k t j ≤ E₀.comap η := by
    rw [baseSubfield, IntermediateField.adjoin_le_iff]
    rintro _ ⟨m, hm, rfl⟩
    have hm' : Fin.castLE hj ⟨m, hm⟩ = m := Fin.ext rfl
    show η (t m) ∈ eqLocusSubfield Y G T₁ T₂
    have hx : η (t m) ∈ Y.T.K' := Y.T.B₀_le _
      (by rw [Y.B₀_eq]; exact IntermediateField.subset_adjoin _ _ ⟨m, hm, rfl⟩)
    rw [mem_eqLocusSubfield_iff]
    refine ⟨hx, ?_⟩
    rw [compTaylorHom_eq_embedding_of_eq_map_generator Y G h6 β hβ ⟨m, hm⟩ ⟨_, hx⟩ (by rw [hm'])]
    exact hb _
  intro h hh
  rw [Y.B₀_eq] at hh
  exact hle hh

end
end Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix
