import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IntegralSeries
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IsometricCoefficientMaps
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MaximalExtension
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}

lemma taylorCoeff_isBounded (Y : ChartDatum p η t j hj κ) (x : Y.KKj) : IsBounded (Y.tayj x) := ⟨‖(x : P)‖, Y.tayj_le x⟩

lemma completeSpace_of_inverseLimit (Y : ChartDatum p η t j hj κ) : CompleteSpace P :=
  completeSpace_of_sphericallyComplete Y.T.big.sph

noncomputable def evalTaylor (Y : ChartDatum p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) : Y.KKj →+* P :=
  haveI := completeSpace_of_inverseLimit Y
  { toFun := fun x => evalAt b (Y.tayj x)
    map_one' := by simp only [map_one]; exact eval_one b
    map_mul' := fun x y => by
      simp only [map_mul]; exact eval_mul hb (taylorCoeff_isBounded Y x) (taylorCoeff_isBounded Y y)
    map_zero' := by simp only [map_zero]; exact eval_zero b
    map_add' := fun x y => by
      simp only [map_add]; exact eval_add hb (taylorCoeff_isBounded Y x) (taylorCoeff_isBounded Y y) }

lemma evalMap_apply (Y : ChartDatum p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) (x : Y.KKj) :
    evalTaylor Y hb x = evalAt b (Y.tayj x) := rfl

theorem exists_factor (hL : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u}) (Y : ChartDatum p η t j hj κ) {b : Fin n → P}
    (hb : ∀ m, ‖b m‖ < 1) :
    ∃ g : P ≃+* P, (∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖) ∧ ∀ x : Y.KKj, g x = evalAt b (Y.tayj x) := by
  have := completeSpace_of_inverseLimit Y
  have := Y.T.big.ac
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hb
  have hσ : ∀ x : Y.KKj, x ≠ 0 → ‖evalTaylor Y hb x - x‖ < ‖(x : P)‖ := by
    intro x hx
    have h1 := Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LambdaSeries.norm_eval_sub_const_le hρ0 hρ1 hρ (norm_nonneg (x : P))
      (Y.tayj_le x)
    rw [Y.tayj_c] at h1
    have hx0 : 0 < ‖(x : P)‖ := norm_pos_iff.2 (by simpa using hx)
    rw [evalMap_apply]
    calc _ ≤ ρ * ‖(x : P)‖ := h1
      _ < 1 * ‖(x : P)‖ := by gcongr
      _ = _ := one_mul _
  obtain ⟨g, hg1, hg2⟩ := hL P Y.T.big.sph Y.KKj (evalTaylor Y hb) hσ
  exact ⟨g, hg1, fun x => hg2 x⟩

end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma eval_at_zero {σ : Type} (f : MvPowerSeries σ P) : evalAt (0 : σ → P) f = constantCoeff f := by
  classical
  unfold evalAt
  rw [tsum_eq_single 0]
  · simp
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
    have : (I.prod fun m e => (0 : σ → P) m ^ e) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by simpa using hm))
        (by simp [zero_pow (by simpa using hm)])
    rw [this, mul_zero]

lemma constantCoeff_comp (τ : Fin j → series j P) (f : series j P) :
    constantCoeff (comparison τ f) = evalAt (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  show (∑' I : Fin j →₀ ℕ, coeff I f * coeff 0 (I.prod fun m e => τ m ^ e)) = _
  unfold evalAt
  congr 1; funext I
  rw [coeff_zero_eq_constantCoeff_apply, map_finsuppProd]
  simp [map_pow]

lemma varChange_zero (hj : j ≤ n) (F : series n P) :
    coordinateValuation hj F 0 = fun J => coeff (Finsupp.mapDomain (Fin.castLE hj) J) F := by
  funext J
  simp [coordinateValuation]

lemma constantCoeff_varChange (hj : j ≤ n) (F : series n P) : constantCoeff (coordinateValuation hj F 0) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val 0) F = _
  simp

lemma varsIn_castLE (hj : j ≤ n) {F : series n P} (hF : SupportedIn {m : Fin n | (m : ℕ) < j} F) :
    SupportedIn (Set.range (Fin.castLE hj)) F := fun I hI m hm =>
  ⟨⟨m, hF I hI m hm⟩, rfl⟩

lemma eval_base (hj : j ≤ n) (b : Fin n → P) {F : series n P} (hF : SupportedIn {m : Fin n | (m : ℕ) < j} F) :
    evalAt b F = evalAt (fun m => b (Fin.castLE hj m)) (coordinateValuation hj F 0) := by
  rw [eval_of_varsIn (Fin.castLE_injective hj) b F (varsIn_castLE hj hF), varChange_zero]
  rfl

lemma eval_extendByZero (hj : j ≤ n) (a : Fin j → P) (F : series n P) :
    evalAt (Function.extend (Fin.castLE hj) a 0) F = evalAt a (coordinateValuation hj F 0) := by
  rw [eval_extend (Fin.castLE_injective hj), varChange_zero]

lemma extendByZero_castLE (hj : j ≤ n) (a : Fin j → P) (m : Fin j) :
    Function.extend (Fin.castLE hj) a 0 (Fin.castLE hj m) = a m :=
  (Fin.castLE_injective hj).extend_apply _ _ _

lemma extendByZero_of_lt (hj : j ≤ n) {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) (m : Fin n) :
    ‖Function.extend (Fin.castLE hj) a 0 m‖ < 1 := by
  by_cases hm : ∃ m', Fin.castLE hj m' = m
  · obtain ⟨m', rfl⟩ := hm
    rw [extendByZero_castLE]
    exact ha m'
  · rw [Function.extend_apply' _ _ _ hm]
    simp
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
