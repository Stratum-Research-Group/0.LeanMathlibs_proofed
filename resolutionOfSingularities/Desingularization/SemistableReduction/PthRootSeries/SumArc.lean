import Desingularization.SemistableReduction.PthRootSeries.EmbeddingToClosure
import Desingularization.ReductionOrder.CurryPowerSeries
import Desingularization.SemistableReduction.PthRootSeries.LineThroughOrigin
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs Desingularization.NilpotentDerivations Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.IsTangentSettingAt T)
  (ψ : closureSubring T →+* PowerSeries Z.E.Q) (τ : Fin n → PowerSeries Z.E.Q)

include hT in
lemma mem_seriesField_of_mem_closureSubring {y : Z.E.Q} (hy : y ∈ closureSubring T) : y ∈ Z.N := by
  rw [← hT.KK]
  exact mem_ambientField_of_mem_closureSubring T hy

def baseElemClosure : closureSubring T := ⟨Z.b₀, variableValue_mem_closureSubring hT⟩

noncomputable def displacement : PowerSeries Z.E.Q := ψ (baseElemClosure hT) - PowerSeries.C (Z.b₀ : Z.E.Q)

noncomputable def sumArc : Fin n ⊕ Fin 1 → PowerSeries Z.E.Q := Sum.elim τ fun _ => displacement hT ψ

variable {ψ τ}

lemma constantCoeffsZero_sumArc (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
    (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0) : ConstantCoeffsZero (sumArc hT ψ τ) := by
  rintro (m | a)
  · exact hτ m
  · show PowerSeries.constantCoeff (displacement hT ψ) = 0
    rw [displacement, map_sub, hψ0, PowerSeries.constantCoeff_C]
    simp [baseElemClosure]

include hT in
lemma embedding_slope_mem_closureSubring : Z.E.i (W.lam : P) ∈ closureSubring T := by
  obtain ⟨y, hy, e⟩ := exists_pow_char_pow_eq_embedding_slope hT 0
  rw [← e]
  simpa using hy

variable (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
  (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0)
include hψ0 hτ

lemma constantCoeff_subst_sumArc_taylor (y : Z.N) :
    PowerSeries.constantCoeff (subst (sumArc hT ψ τ) (Z.taylor y) : PowerSeries Z.E.Q) = y := by
  show constantCoeff (subst (sumArc hT ψ τ) (Z.taylor y)) = _
  rw [Desingularization.SemistableReduction.ArtinSchreierDiscs.LineThroughOriginBounds.constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeffsZero_sumArc hT hψ0 hτ), Z.constantCoeff_taylor]

lemma subst_sumArc_taylor_eta (h : K) (hy : (Z.E.i.comp η) h ∈ Z.N) :
    (subst (sumArc hT ψ τ) (Z.taylor ⟨_, hy⟩) : PowerSeries Z.E.Q) = subst τ (T.Φ h) := by
  have hZ := constantCoeffsZero_sumArc hT hψ0 hτ
  rw [← hT.taylor_eq ⟨_, T.L_le h⟩ ⟨_, hy⟩ rfl, T.taylor_map_eq_subst h,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _) hZ.hasSubst]
  congr 1
  funext m
  rw [subst_X hZ.hasSubst]
  rfl

lemma subst_sumArc_taylor_variableValue : (subst (sumArc hT ψ τ) (Z.taylor Z.b₀) : PowerSeries Z.E.Q) = ψ (baseElemClosure hT) := by
  have hZ := constantCoeffsZero_sumArc hT hψ0 hτ
  have e : Z.b₀ = Z.ε (.inr 0) := (Z.ε_eq.2 0).symm
  rw [e, Z.taylor_ambientCoords, ← coe_substAlgHom hZ.hasSubst, map_add, coe_substAlgHom, subst_C,
    subst_X hZ.hasSubst, ← e]
  show PowerSeries.C (Z.b₀ : Z.E.Q) + displacement hT ψ = _
  rw [displacement]
  ring

noncomputable def taylorSubstHom : Z.N →+* PowerSeries Z.E.Q :=
  (MvPowerSeries.substAlgHom (constantCoeffsZero_sumArc hT hψ0 hτ).hasSubst).toRingHom.comp Z.taylor

lemma taylorSubstHom_apply (y : Z.N) : taylorSubstHom hT hψ0 hτ y = subst (sumArc hT ψ τ) (Z.taylor y) := by
  simp [taylorSubstHom, coe_substAlgHom]

include hT in
lemma apply_slope_eq_C [CharP Z.E.Q p] [Fact p.Prime] :
    ψ ⟨_, embedding_slope_mem_closureSubring hT⟩ = PowerSeries.C (Z.E.i (W.lam : P)) :=
  eq_C_of_forall_exists_pow_char_pow_eq p ψ (closureSubring T).subtype hψ0 (⟨_, embedding_slope_mem_closureSubring hT⟩ : closureSubring T) fun M => by
    obtain ⟨y, hy, e⟩ := exists_pow_char_pow_eq_embedding_slope hT M
    exact ⟨⟨y, hy⟩, Subtype.ext (by simpa using e)⟩

lemma taylorSubstHom_slope [CharP Z.E.Q p] [Fact p.Prime] :
    taylorSubstHom hT hψ0 hτ ⟨_, mem_seriesField_of_mem_closureSubring hT (embedding_slope_mem_closureSubring hT)⟩ = PowerSeries.C (Z.E.i (W.lam : P)) :=
  eq_C_of_forall_exists_pow_char_pow_eq p (taylorSubstHom hT hψ0 hτ) Z.N.subtype
    (fun y => by rw [taylorSubstHom_apply]; exact constantCoeff_subst_sumArc_taylor hT hψ0 hτ y)
    (⟨_, mem_seriesField_of_mem_closureSubring hT (embedding_slope_mem_closureSubring hT)⟩ : Z.N) fun M => by
    obtain ⟨y, hy, e⟩ := exists_pow_char_pow_eq_embedding_slope hT M
    exact ⟨⟨y, mem_seriesField_of_mem_closureSubring hT hy⟩, Subtype.ext (by simpa using e)⟩

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
