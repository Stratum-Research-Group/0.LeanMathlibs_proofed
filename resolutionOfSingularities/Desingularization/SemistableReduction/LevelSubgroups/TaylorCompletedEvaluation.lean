import Desingularization.SemistableReduction.LevelSubgroups.SubstitutionBounds
import Desingularization.SemistableReduction.LevelSubgroups.BoundedCoefficientEstimates
import Desingularization.SemistableReduction.LevelSubgroups.LevelTaylorProperties
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TotalDegreeTruncation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}

lemma isBdd_taylorCompleted (Y : LevelData p η t j hj κ) (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.tayj x) := ⟨‖(x : P)‖, Y.tayj_le x⟩

lemma completeSpace_of_levelData (Y : LevelData p η t j hj κ) : CompleteSpace P :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph

noncomputable def evalTaylorRingHom (Y : LevelData p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) : Y.KKj →+* P :=
  haveI := completeSpace_of_levelData Y
  { toFun := fun x => Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.tayj x)
    map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one b
    map_mul' := fun x y => by
      simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb (isBdd_taylorCompleted Y x) (isBdd_taylorCompleted Y y)
    map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero b
    map_add' := fun x y => by
      simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (isBdd_taylorCompleted Y x) (isBdd_taylorCompleted Y y) }

lemma evalTaylorRingHom_apply (Y : LevelData p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) (x : Y.KKj) :
    evalTaylorRingHom Y hb x = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.tayj x) := rfl

theorem exists_ringEquiv_eq_evalAt_taylorCompleted (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) (Y : LevelData p η t j hj κ) {b : Fin n → P}
    (hb : ∀ m, ‖b m‖ < 1) :
    ∃ g : P ≃+* P, (∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖) ∧ ∀ x : Y.KKj, g x = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.tayj x) := by
  have := completeSpace_of_levelData Y
  have := Y.T.big.ac
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  have hσ : ∀ x : Y.KKj, x ≠ 0 → ‖evalTaylorRingHom Y hb x - x‖ < ‖(x : P)‖ := by
    intro x hx
    have h1 := Desingularization.SemistableReduction.AnalyticFrames.TaylorSubstitutionLift.norm_evalAt_sub_constantCoeff_le hρ0 hρ1 hρ (norm_nonneg (x : P))
      (Y.tayj_le x)
    rw [Y.tayj_c] at h1
    have hx0 : 0 < ‖(x : P)‖ := norm_pos_iff.2 (by simpa using hx)
    rw [evalTaylorRingHom_apply]
    calc _ ≤ ρ * ‖(x : P)‖ := h1
      _ < 1 * ‖(x : P)‖ := by gcongr
      _ = _ := one_mul _
  obtain ⟨g, hg1, hg2⟩ := hL P Y.T.big.sph Y.KKj (evalTaylorRingHom Y hb) hσ
  exact ⟨g, hg1, fun x => hg2 x⟩

end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma evalAt_zero_eq_constantCoeff {σ : Type} (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → P) f = constantCoeff f := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [tsum_eq_single 0]
  · simp
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
    have : (I.prod fun m e => (0 : σ → P) m ^ e) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by simpa using hm))
        (by simp [zero_pow (by simpa using hm)])
    rw [this, mul_zero]

lemma constantCoeff_comp (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  show (∑' I : Fin j →₀ ℕ, coeff I f * coeff 0 (I.prod fun m e => τ m ^ e)) = _
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  congr 1; funext I
  rw [coeff_zero_eq_constantCoeff_apply, map_finsuppProd]
  simp [map_pow]

lemma fiberCoeff_zero_eq_coeff_mapDomain_castLE (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    frameCoeff hj F 0 = fun J => coeff (Finsupp.mapDomain (Fin.castLE hj) J) F := by
  funext J
  simp [frameCoeff]

lemma constantCoeff_fiberCoeff_zero_eq_constantCoeff (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : constantCoeff (frameCoeff hj F 0) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val 0) F = _
  simp

lemma onlyIn_range_castLE (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset (Set.range (Fin.castLE hj)) F := fun I hI m hm =>
  ⟨⟨m, hF I hI m hm⟩, rfl⟩

lemma evalAt_of_onlyIn_base (hj : j ≤ n) (b : Fin n → P) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b F = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => b (Fin.castLE hj m)) (frameCoeff hj F 0) := by
  rw [evalAt_comp_of_onlyIn_range (Fin.castLE_injective hj) b F (onlyIn_range_castLE hj hF), fiberCoeff_zero_eq_coeff_mapDomain_castLE]
  rfl

lemma evalAt_extend_castLE (hj : j ≤ n) (a : Fin j → P) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (Function.extend (Fin.castLE hj) a 0) F = Desingularization.NonarchimedeanAnalysis.evalTsum a (frameCoeff hj F 0) := by
  rw [evalAt_extend_zero (Fin.castLE_injective hj), fiberCoeff_zero_eq_coeff_mapDomain_castLE]

lemma extend_castLE_apply_castLE (hj : j ≤ n) (a : Fin j → P) (m : Fin j) :
    Function.extend (Fin.castLE hj) a 0 (Fin.castLE hj m) = a m :=
  (Fin.castLE_injective hj).extend_apply _ _ _

lemma norm_extend_castLE_lt_one (hj : j ≤ n) {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) (m : Fin n) :
    ‖Function.extend (Fin.castLE hj) a 0 m‖ < 1 := by
  by_cases hm : ∃ m', Fin.castLE hj m' = m
  · obtain ⟨m', rfl⟩ := hm
    rw [extend_castLE_apply_castLE]
    exact ha m'
  · rw [Function.extend_apply' _ _ _ hm]
    simp
end

end Desingularization.SemistableReduction.AnalyticFrames.TotalDegreeTruncation
