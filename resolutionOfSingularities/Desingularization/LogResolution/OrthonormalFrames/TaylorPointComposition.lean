import Desingularization.LogResolution.OrthonormalFrames.ShiftedPoint
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem taylorPoint_baseToAllBounded_comp [Fact p.Prime] [CharP P p] (hroot : ∀ x : P, ∃ y, y ^ p = x) (Y : TaylorData L) (E' : BigIsometricExtension k E.Q)
    [CompleteSpace E'.Q] [CharP E'.Q p] {a : Fin j → E'.Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ}
    (hAdm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ d) (hδb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m)) (haδ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (shiftedPoint Y E' a δ hδb))
    (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Y.taylorPoint E' a (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hg)) = Y.taylorPoint E' (shiftedPoint Y E' a δ hδb) (baseToAllBounded L g hg) := by
  obtain ⟨ρa, ha0, ha1, hra⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  obtain ⟨ρ2, h20, h21, hr2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le haδ
  set aδ := shiftedPoint Y E' a δ hδb with haδdef
  let UpH : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* L.O := RingHom.codRestrict
    (((Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.extendVariablesAlgHom hj : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P).comp
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) L.O
    (fun g => (L.O_eq _).2 (by
      show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.extendVariablesAlgHom hj (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
      rw [Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.extendVariablesAlgHom_apply]; exact Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.hasBoundedCoeffs_baseToAll hj g.2))
  have hUpH : ∀ g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, UpH g = baseToAllBounded L g g.2 := fun g =>
    Subtype.ext (Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.extendVariablesAlgHom_apply hj _)
  let CmpH : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := RingHom.codRestrict
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hAdm hρ0 hρ1 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)
    (fun g => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le g.2)
  let φ1 := (taylorPointHom Y E' a ha).comp (UpH.comp CmpH)
  let φ2 := (taylorPointHom Y E' aδ haδ).comp UpH
  have hφ1 : ∀ g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P,
      φ1 g = Y.taylorPoint E' a (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le g.2)) := fun g => by
    simp only [φ1, RingHom.comp_apply, taylorPointHom_apply, hUpH]; rfl
  have hφ2 : ∀ g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, φ2 g = Y.taylorPoint E' aδ (baseToAllBounded L g g.2) := fun g => by
    simp only [φ2, RingHom.comp_apply, taylorPointHom_apply, hUpH]
  set c := max (max ρa d) ρ2
  have hc0 : 0 ≤ c := le_max_of_le_right h20
  have hc1 : c < 1 := max_lt (max_lt ha1 hd1) h21
  have heq : φ1 = φ2 := by
    refine Desingularization.LogResolution.DeckTransformations.TaylorPoints.ringHom_eq_of_norm_sub_le_mul_supNorm hroot (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) (fun f => Iff.rfl) φ1 φ2 ?_ ?_ hc0 hc1 ?_
    · intro g
      rw [hφ1]
      refine (norm_taylorPoint_le Y E' ha _).trans ?_
      rw [supNorm_baseToAllBounded]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hAdm hρ0 hρ1.le g.2
    · intro m hm
      rw [hφ1, hφ2]
      have hXO : (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ∈ L.O := (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)
      have hUX : (baseToAllBounded L (X m) hm : L.O) = ⟨X (Fin.castLE hj m), hXO⟩ :=
        Subtype.ext (Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.baseToAll_X hj m)
      have hUd : (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (X m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hm) : L.O) = baseToAllBounded L (δ m) (hδb m) :=
        Subtype.ext (by simp only [baseToAllBounded]; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X])
      rw [hUd, hUX, taylorPoint_X Y E' haδ _ hXO, extendByZero_castLE]
      simp only [haδdef, shiftedPoint]
      rw [show (baseToAllBounded L (X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) : L.O) = ⟨X (Fin.castLE hj m), hXO⟩ from hUX]
      ring
    · intro g
      rw [hφ1, hφ2]
      have hg2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := g.2
      have hcg := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hg2
      have e : Y.taylorPoint E' a (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) hcg) - Y.taylorPoint E' aδ (baseToAllBounded L g hg2) =
          (Y.taylorPoint E' a (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) hcg) - E'.i (L.ξ (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) hcg))) +
            E'.i (L.ξ (baseToAllBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g - g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hcg hg2))) -
            (Y.taylorPoint E' aδ (baseToAllBounded L g hg2) - E'.i (L.ξ (baseToAllBounded L g hg2))) := by
        rw [baseToAllBounded_sub _ _ hcg hg2, map_sub, map_sub]; ring
      rw [e]
      have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
      refine norm_add_sub_le_of_le ?_ ?_ ?_
      · refine (norm_taylorPoint_sub_le Y E' ha0 ha1 hra _).trans ?_
        rw [supNorm_baseToAllBounded]
        exact mul_le_mul (le_max_of_le_left (le_max_left _ _)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hAdm hρ0 hρ1.le hg2)
          (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hc0
      · rw [E'.iso, L.ξ_iso, supNorm_baseToAllBounded]
        refine (Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.supNorm_comp_sub_le hρ0 hρ1 hd0 hAdm hd hg2).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) hs
      · refine (norm_taylorPoint_sub_le Y E' h20 h21 hr2 _).trans ?_
        rw [supNorm_baseToAllBounded]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hs
  have := RingHom.congr_fun heq ⟨g, hg⟩
  rw [hφ1, hφ2] at this
  exact this

end
end Desingularization.LogResolution.DeckTransformations.TaylorPoints
