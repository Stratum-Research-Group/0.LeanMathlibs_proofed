import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockConjugacy
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ThetaBases

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : ExtensionKind}
  (Y : ChartDatum p η t j hj κ) (G : GlobalFrame p j P)

lemma hasBoundedCoeffs_taylor (x : Y.T.K') : Y.tay' x ∈ G.O := (G.O_eq _).2 ⟨‖(x : P)‖, Y.tay'_le x⟩

noncomputable def theta : Y.T.K' →+* G.E := G.ψ.comp (Y.tay'.codRestrict G.O (hasBoundedCoeffs_taylor Y G))

lemma theta_apply (x : Y.T.K') : theta Y G x = G.ψ ⟨Y.tay' x, hasBoundedCoeffs_taylor Y G x⟩ := rfl

lemma supNorm_taylor (x : Y.T.K') : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (Y.tay' x) = ‖(x : P)‖ := by
  apply le_antisymm
  · exact SeriesComposition.supNorm_le (norm_nonneg _) (Y.tay'_le x)
  · have := SeriesComposition.norm_coeff_le_supNorm ⟨‖(x : P)‖, Y.tay'_le x⟩ 0
    rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, Y.tay'_c] at this

lemma norm_theta (x : Y.T.K') : ‖theta Y G x‖ = ‖(x : P)‖ := by
  rw [theta_apply, G.iso]
  exact supNorm_taylor Y x

lemma coe_algebraMap (c : P) : ((algebraMap P G.O c : G.O) : series j P) = C c := by
  rw [Subalgebra.coe_algebraMap]
  exact SeriesComposition.algebraMap_powerSeries (Fin j) P c

lemma theta_basePolynomial (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = C (x : P)) (x : Y.T.K')
    (hx : (x : P) ∈ Y.T.P₀) : theta Y G x = G.ψ (algebraMap P G.O x) := by
  rw [theta_apply]
  congr 1
  apply Subtype.ext
  rw [coe_algebraMap]
  exact h4 x hx

lemma theta_u (i : Fin j) :
    theta Y G (Y.T.u i) = G.ψ (algebraMap P G.O (Y.T.u i : P)) + G.ψ (G.u i) := by
  rw [theta_apply, ← map_add]
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_add, coe_algebraMap, G.u_eq]
  exact Y.tay'_u i

lemma theta_t (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : series j P) = Y.β' m) (m : Fin j) (x : Y.T.K')
    (hx : (x : P) = η (t (Fin.castLE hj m))) : theta Y G x = G.ψ (β m) := by
  rw [theta_apply]
  congr 1
  apply Subtype.ext
  rw [hβ]
  exact h6 m x hx

lemma charP_extension [CharP k p] [Fact p.Prime] : CharP G.E p := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  rw [← map_natCast G.ψ, ← map_natCast (algebraMap P G.O), CharP.cast_eq_zero, map_zero, map_zero]

noncomputable def fieldEquiv {H : Type u} [Field H] (T₁ T₂ : G.E →+* H) : Subfield P :=
  (((T₁.comp (theta Y G)).eqLocusField (T₂.comp (theta Y G)))).map Y.T.K'.subtype

lemma mem_equalizer {H : Type u} [Field H] (T₁ T₂ : G.E →+* H) (x : P) :
    x ∈ fieldEquiv Y G T₁ T₂ ↔ ∃ hx : x ∈ Y.T.K', T₁ (theta Y G ⟨x, hx⟩) = T₂ (theta Y G ⟨x, hx⟩) := by
  unfold fieldEquiv
  rw [Subfield.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

lemma base_eq_equalizer (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = C (x : P))
    (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : series j P) = Y.β' m)
    {H : Type u} [Field H] (T₁ T₂ : G.E →+* H)
    (hc : ∀ c : P, T₁ (G.ψ (algebraMap P G.O c)) = T₂ (G.ψ (algebraMap P G.O c)))
    (hb : ∀ m, T₁ (G.ψ (β m)) = T₂ (G.ψ (β m))) :
    ∀ h ∈ Y.T.B₀, η h ∈ fieldEquiv Y G T₁ T₂ := by
  have hk : ∀ c : k, algebraMap k P c ∈ fieldEquiv Y G T₁ T₂ := fun c => by
    have hc0 := Y.T.P₀_k c
    rw [mem_equalizer]
    refine ⟨Y.T.le₁ hc0, ?_⟩
    rw [theta_basePolynomial Y G h4 _ hc0]
    exact hc _
  let E₀ : IntermediateField k P := (fieldEquiv Y G T₁ T₂).toIntermediateField hk
  have hle : chartBasis k t j ≤ E₀.comap η := by
    rw [chartBasis, IntermediateField.adjoin_le_iff]
    rintro _ ⟨m, hm, rfl⟩
    have hm' : Fin.castLE hj ⟨m, hm⟩ = m := Fin.ext rfl
    show η (t m) ∈ fieldEquiv Y G T₁ T₂
    have hx : η (t m) ∈ Y.T.K' := Y.T.B₀_le _
      (by rw [Y.B₀_eq]; exact IntermediateField.subset_adjoin _ _ ⟨m, hm, rfl⟩)
    rw [mem_equalizer]
    refine ⟨hx, ?_⟩
    rw [theta_t Y G h6 β hβ ⟨m, hm⟩ ⟨_, hx⟩ (by rw [hm'])]
    exact hb _
  intro h hh
  rw [Y.B₀_eq] at hh
  exact hle hh

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ThetaBases
