import Desingularization.LogResolution.OrthonormalFrames.TaylorMapBaseField
import Desingularization.LogResolution.OrthonormalFrames.OrthonormalTaylorExpansion
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation Desingularization.LogResolution.DeckTransformations.RenameVariables

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P}

lemma hasBoundedCoeffs_baseToAll (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj g) :=
  hasBoundedCoeffs_rename (Fin.castLE_injective hj) hg

lemma baseToAll_eq_rename (hj : j ≤ n) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj g = MvPowerSeries.rename (baseEmbedding hj) g := Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.baseToAll_eq_rename hj g

theorem exists_isArtinSchreierTower_subst_baseToAll [Fact p.Prime] [CharP k p] (hTT : TaylorExpansionIsTower.{u} p) (L : FieldTower S₀ hj w₀ E)
    (tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q)
    (c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E.Q) (hc0 : ∀ m, constantCoeff (c m) = 0)
    (tayj : L.KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q) (hjc : ∀ x, constantCoeff (tayj x) = x)
    (hct : ∀ (x : L.KKj) (hx : (x : E.Q) ∈ L.KK), tay ⟨x, hx⟩ = subst c (tayj x))
    (hgen : ∀ (f g : L.O) I, (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = hasseDeriv I f → coeff I (tayj ⟨L.ξ f, L.O_le f⟩) = L.ξ g)
    (hw₀i : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w₀ i)) :
    ∃ w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q,
      (∀ i, tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q) = subst c (baseToAll hj (w i))) ∧
      (∀ r, FiberSystems.IsArtinSchreierTower p r w₀ → FiberSystems.IsArtinSchreierTower p r w) ∧ (∀ i, constantCoeff (w i) = 0) ∧
      ∀ i, CoeffNormLeOne (w i) := by
  classical
  have hw₀ : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w₀ i) := fun i => ⟨1, hw₀i i⟩
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  let fu : Fin j → L.O := fun i => ⟨baseToAll hj (w₀ i), (L.O_eq _).2 (hasBoundedCoeffs_baseToAll hj (hw₀ i))⟩
  let T : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q := fun i => tayj ⟨L.ξ (fu i), L.O_le _⟩ - C (L.ξ (fu i))
  have hTcoef : ∀ i (I : Fin n →₀ ℕ), I ≠ 0 → (g : L.O) → (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = hasseDeriv I (baseToAll hj (w₀ i)) →
      coeff I (T i) = L.ξ g := by
    intro i I hI g hg
    simp only [T, map_sub, coeff_C, if_neg hI, sub_zero]
    exact hgen (fu i) g I hg
  have honly : ∀ i, Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (T i) := by
    intro i I hI m hm
    by_contra hc
    apply hI
    have hI0 : I ≠ 0 := by rintro rfl; simp at hm
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I (baseToAll hj (w₀ i))) := PowerDecomposition.hasBoundedCoeffs_hasseDeriv I (hasBoundedCoeffs_baseToAll hj (hw₀ i))
    rw [hTcoef i I hI0 ⟨_, (L.O_eq _).2 hb⟩ rfl]
    have h0 : hasseDeriv I (baseToAll hj (w₀ i)) = 0 := by
      apply hasseDeriv_eq_zero_of_varsSubset _ I m hm hc
      rw [baseToAll_eq_rename]; exact varsSubset_rename hj _
    have e : (⟨hasseDeriv I (baseToAll hj (w₀ i)), (L.O_eq _).2 hb⟩ : L.O) = 0 := Subtype.ext h0
    rw [e, map_zero]
  let w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun i => killCompl (baseEmbedding hj) (T i)
  have hupw : ∀ i, baseToAll hj (w i) = T i := fun i => by
    rw [baseToAll_eq_rename]; exact rename_killCompl_of_varsSubset hj (honly i)
  have hw0 : ∀ m, constantCoeff (w m) = 0 := by
    intro m
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply]
    simp only [T, map_sub, hjc, constantCoeff_C, sub_self]
  have hwint : ∀ m, CoeffNormLeOne (w m) := by
    intro m I
    by_cases hI : I = 0
    · subst hI
      rw [coeff_zero_eq_constantCoeff_apply, hw0, norm_zero]; exact zero_le_one
    have hI' : Finsupp.embDomain (baseEmbedding hj) I ≠ 0 := by rwa [Ne, Finsupp.embDomain_eq_zero]
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv (Finsupp.embDomain (baseEmbedding hj) I) (baseToAll hj (w₀ m))) :=
      PowerDecomposition.hasBoundedCoeffs_hasseDeriv _ (hasBoundedCoeffs_baseToAll hj (hw₀ m))
    show ‖coeff I (killCompl (baseEmbedding hj) (T m))‖ ≤ 1
    rw [coeff_killCompl, hTcoef m _ hI' ⟨_, (L.O_eq _).2 hb⟩ rfl, L.ξ_iso]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun J => HasseDerivativeBounds.norm_coeff_hasseDeriv_le_one _ _ fun K => ?_
    exact norm_coeff_rename_le (Fin.castLE_injective hj) K zero_le_one (hw₀i m)
  refine ⟨w, fun i => ?_, fun r hr => ?_, hw0, hwint⟩
  · have hu : (L.u i : E.Q) = L.ξ (fu i) := L.u_eq i (fu i) rfl
    have e1 : (⟨(L.u i : E.Q), L.le₂ (L.u i).2⟩ : L.KK) = ⟨L.ξ (fu i), by rw [← hu]; exact L.le₂ (L.u i).2⟩ :=
      Subtype.ext hu
    rw [e1, hct ⟨L.ξ (fu i), L.O_le _⟩, hupw, hu]
    simp only [T, subst_sub hs, subst_C]
  · let upH : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* L.O :=
      ((MvPowerSeries.rename (baseEmbedding hj)).toRingHom.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val.toRingHom).codRestrict L.O
        (fun f => (L.O_eq _).2 (by
          show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPowerSeries.rename (baseEmbedding hj) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
          rw [← baseToAll_eq_rename]; exact hasBoundedCoeffs_baseToAll hj f.2))
    let ξj : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* E.Q := L.ξ.comp upH
    have hupH : ∀ f, (upH f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun f => by
      rw [baseToAll_eq_rename]; rfl
    have hiso : ∀ f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, ‖ξj f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      intro f
      show ‖L.ξ (upH f)‖ = _
      rw [L.ξ_iso, hupH]
      exact supNorm_rename (Fin.castLE_injective hj) f.2
    refine hTT j P E.Q (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) ξj (fun f => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_boundedSeries) hiso r w₀ w hr
      hw0 (fun m I f hI hf => ?_)
    · rw [coeff_killCompl]
      have hI' : Finsupp.embDomain (baseEmbedding hj) I ≠ 0 := by
        rwa [Ne, Finsupp.embDomain_eq_zero]
      apply hTcoef m _ hI' (upH f)
      rw [hupH, hf, baseToAll_eq_rename, baseToAll_eq_rename, hasseDeriv_rename]
end

end Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
