import Desingularization.LogResolution.ContractionFlows.EmbeddingToClosedSubring
import Desingularization.ReductionOrder.CurryPowerSeries
import Desingularization.LogResolution.ContractionFlows.ScaledLineSubstitution
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NilpotentDerivations Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.IsCompatibleSetting T)
  (ψ : closedSubring T →+* PowerSeries Z.E.Q) (τ : Fin n → PowerSeries Z.E.Q)

include hT in
lemma mem_ambientField_of_mem_closedSubring_extension {y : Z.E.Q} (hy : y ∈ closedSubring T) : y ∈ Z.N := by
  rw [← hT.KK]
  exact mem_ambientField_of_mem_closedSubring T hy

def distinguishedElement : closedSubring T := ⟨Z.b₀, variableImage_mem_closedSubring hT⟩

noncomputable def displacement : PowerSeries Z.E.Q := ψ (distinguishedElement hT) - PowerSeries.C (Z.b₀ : Z.E.Q)

noncomputable def arcCoords : Fin n ⊕ Fin 1 → PowerSeries Z.E.Q := Sum.elim τ fun _ => displacement hT ψ

variable {ψ τ}

lemma constantCoeffsZero_arcCoords (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
    (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0) : ConstantCoeffsZero (arcCoords hT ψ τ) := by
  rintro (m | a)
  · exact hτ m
  · show PowerSeries.constantCoeff (displacement hT ψ) = 0
    rw [displacement, map_sub, hψ0, PowerSeries.constantCoeff_C]
    simp [distinguishedElement]

include hT in
lemma embedding_slope_mem_closedSubring : Z.E.i (W.lam : P) ∈ closedSubring T := by
  obtain ⟨y, hy, e⟩ := exists_pow_char_pow_eq_embedding_slope hT 0
  rw [← e]
  simpa using hy

variable (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
  (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0)
include hψ0 hτ

lemma constantCoeff_subst_arcCoords_taylor (y : Z.N) :
    PowerSeries.constantCoeff (subst (arcCoords hT ψ τ) (Z.taylor y) : PowerSeries Z.E.Q) = y := by
  show constantCoeff (subst (arcCoords hT ψ τ) (Z.taylor y)) = _
  rw [Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeffsZero_arcCoords hT hψ0 hτ), Z.constantCoeff_taylor]

lemma subst_arcCoords_taylor_eq_subst_seriesEmbedding (h : K) (hy : (Z.E.i.comp η) h ∈ Z.N) :
    (subst (arcCoords hT ψ τ) (Z.taylor ⟨_, hy⟩) : PowerSeries Z.E.Q) = subst τ (T.Φ h) := by
  have hZ := constantCoeffsZero_arcCoords hT hψ0 hτ
  rw [← hT.taylor_eq ⟨_, T.L_le h⟩ ⟨_, hy⟩ rfl, T.taylor_map_eq_subst h,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _) hZ.hasSubst]
  congr 1
  funext m
  rw [subst_X hZ.hasSubst]
  rfl

lemma subst_arcCoords_taylor_variableImage : (subst (arcCoords hT ψ τ) (Z.taylor Z.b₀) : PowerSeries Z.E.Q) = ψ (distinguishedElement hT) := by
  have hZ := constantCoeffsZero_arcCoords hT hψ0 hτ
  have e : Z.b₀ = Z.ε (.inr 0) := (Z.ε_eq.2 0).symm
  rw [e, Z.taylor_ambientCoords, ← coe_substAlgHom hZ.hasSubst, map_add, coe_substAlgHom, subst_C,
    subst_X hZ.hasSubst, ← e]
  show PowerSeries.C (Z.b₀ : Z.E.Q) + displacement hT ψ = _
  rw [displacement]
  ring

noncomputable def substTaylorHom : Z.N →+* PowerSeries Z.E.Q :=
  (MvPowerSeries.substAlgHom (constantCoeffsZero_arcCoords hT hψ0 hτ).hasSubst).toRingHom.comp Z.taylor

lemma substTaylorHom_apply (y : Z.N) : substTaylorHom hT hψ0 hτ y = subst (arcCoords hT ψ τ) (Z.taylor y) := by
  simp [substTaylorHom, coe_substAlgHom]

include hT in
lemma apply_slope_eq_C [CharP Z.E.Q p] [Fact p.Prime] :
    ψ ⟨_, embedding_slope_mem_closedSubring hT⟩ = PowerSeries.C (Z.E.i (W.lam : P)) :=
  eq_C_of_forall_exists_pow_char_pow_eq p ψ (closedSubring T).subtype hψ0 (⟨_, embedding_slope_mem_closedSubring hT⟩ : closedSubring T) fun M => by
    obtain ⟨y, hy, e⟩ := exists_pow_char_pow_eq_embedding_slope hT M
    exact ⟨⟨y, hy⟩, Subtype.ext (by simpa using e)⟩

lemma substTaylorHom_slope [CharP Z.E.Q p] [Fact p.Prime] :
    substTaylorHom hT hψ0 hτ ⟨_, mem_ambientField_of_mem_closedSubring_extension hT (embedding_slope_mem_closedSubring hT)⟩ = PowerSeries.C (Z.E.i (W.lam : P)) :=
  eq_C_of_forall_exists_pow_char_pow_eq p (substTaylorHom hT hψ0 hτ) Z.N.subtype
    (fun y => by rw [substTaylorHom_apply]; exact constantCoeff_subst_arcCoords_taylor hT hψ0 hτ y)
    (⟨_, mem_ambientField_of_mem_closedSubring_extension hT (embedding_slope_mem_closedSubring hT)⟩ : Z.N) fun M => by
    obtain ⟨y, hy, e⟩ := exists_pow_char_pow_eq_embedding_slope hT M
    exact ⟨⟨y, mem_ambientField_of_mem_closedSubring_extension hT hy⟩, Subtype.ext (by simpa using e)⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
