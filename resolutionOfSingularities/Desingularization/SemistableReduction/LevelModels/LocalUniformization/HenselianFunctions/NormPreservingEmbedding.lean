import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometryPermutingGaussTuple
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsFieldRange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BaseFieldImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalHenselizationStability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleStability
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace PointsUnderAutomorphisms
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace IsTorusElement

theorem map_mem_of_mem_adjoinParams {F L : IntermediateField k Ω} {m : ℕ} {t : Fin m → Ω} (h : Ω ≃ₐ[k] Ω)
    (hF : ∀ x ∈ F, h x ∈ L) (ht : ∀ i, h (t i) ∈ L) : ∀ x ∈ adjoinParams F t, h x ∈ L := by
  have key : adjoinParams F t ≤ L.map (h.symm : Ω →ₐ[k] Ω) := by
    refine sup_le (fun x hx => ?_) ((IntermediateField.adjoin_le_iff).2 ?_)
    · exact ⟨h x, hF x hx, by simp⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨h (t i), ht i, by simp⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := key hx
  simpa using hy

theorem norm_symm_apply {σ : Ω ≃ₐ[k] Ω} (hσ : ∀ z, ‖σ z‖ = ‖z‖) (z : Ω) : ‖σ.symm z‖ = ‖z‖ := by
  rw [← hσ (σ.symm z), AlgEquiv.apply_symm_apply]

end IsTorusElement

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

namespace IsTorusElement

theorem exists_normPreserving_fixing_embedding (hB : IsLargeExtension k Ω) (g : Ω ≃ₐ[k] Ω) (hgu : g Y.u = Y.u ∨ ∃ l, g Y.u = Y.u * (1 + a l)) :
    ∃ h : Ω ≃ₐ[k] Ω, (∀ z, ‖h z‖ = ‖z‖) ∧ (∀ i, h (a i) = a i) ∧
      (∀ f : K, h (Y.Q (inclusion le_sup_left f)) = Y.Q (inclusion le_sup_left f)) ∧ h Y.u = g Y.u := by
  rcases hgu with h0 | ⟨l₀, hl₀⟩
  · exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, h0.symm⟩
  · obtain ⟨l, hl⟩ := Y.τ_eq.2
    obtain ⟨C, -⟩ := Y.full
    obtain ⟨σ, hσi, hσF, hσa⟩ := LiftedCoordinateAction.exists_isometry_permuting_isGaussTuple hB Y.Q.fieldRange C.essFiniteType Y.gauss₁
      (Equiv.swap l (Fin.castAdd X.e l₀))
    have hu : Y.u ∈ Y.Q.fieldRange :=
      AlgHom.mem_fieldRange.2 ⟨⟨Y.u, LiftedCoordinateAction.mem_adjoinParams K ![Y.u] 0⟩, Y.Q_u _ rfl⟩
    have hs : ∀ x ∈ Y.Q.fieldRange, σ.symm x = x := fun x hx => by
      rw [AlgEquiv.symm_apply_eq]; exact (hσF x hx).symm
    have hsa : ∀ i, σ.symm (Fin.append a Y.c i) =
        Fin.append a Y.c ((Equiv.swap l (Fin.castAdd X.e l₀)).symm i) := fun i => by
      rw [AlgEquiv.symm_apply_eq, hσa, Equiv.apply_symm_apply]
    have hfix : ∀ i, ((σ.symm.trans Y.τ.g).trans σ) (Fin.append a Y.c i) = Fin.append a Y.c i := fun i => by
      simp only [AlgEquiv.trans_apply]; rw [hsa, Y.τ.map_param, hσa, Equiv.apply_symm_apply]
    refine ⟨(σ.symm.trans Y.τ.g).trans σ, fun z => ?_, fun i => ?_, fun f => ?_, ?_⟩
    · simp only [AlgEquiv.trans_apply]; rw [hσi, Y.τ.iso, norm_symm_apply hσi]
    · have := hfix (Fin.castAdd X.e i); rwa [Fin.append_left] at this
    · have hm : Y.Q (inclusion le_sup_left f) ∈ Y.Q.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
      simp only [AlgEquiv.trans_apply]
      rw [hs _ hm, Y.τ_eq.1 _ f.2, hσF _ hm]
    · simp only [AlgEquiv.trans_apply]
      rw [hs _ hu, hl, map_mul, map_add, map_one, hσF _ hu, hσa, Equiv.swap_apply_left, Fin.append_left, hl₀]

end IsTorusElement

theorem exists_isNormPreservingTorusAction_embedding (hB : IsLargeExtension k Ω) (Z : LaterGaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1)
    (g : Ω ≃ₐ[k] Ω) (hg : IsNormPreservingTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g) :
    ∃ g₁ : Ω ≃ₐ[k] Ω, IsNormPreservingTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g₁ ∧
      ∀ i, g₁ (BallDynamics.allVars Z i) = g (BallDynamics.allVars Z i) := by
  classical
  obtain ⟨-, -, -, hgz⟩ := hg
  obtain ⟨h, hhi, hha, hhK, hhu⟩ := IsTorusElement.exists_normPreserving_fixing_embedding hB g (hgz Y.u (Set.mem_insert _ _))
  set L : IntermediateField k Ω := adjoinParams Y.Q.fieldRange a with hLdef
  have hQL : Y.Q.fieldRange ≤ L := le_sup_left
  have hu : Y.u ∈ Y.Q.fieldRange :=
    AlgHom.mem_fieldRange.2 ⟨⟨Y.u, LiftedCoordinateAction.mem_adjoinParams K ![Y.u] 0⟩, Y.Q_u _ rfl⟩
  have hF0 : ∀ x ∈ adjoinParams (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinParams K ![Y.u]))).fieldRange ![Y.u], h x ∈ L := by
    refine IsTorusElement.map_mem_of_mem_adjoinParams h (fun x hx => ?_) (fun i => ?_)
    · obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hx
      change h (Y.Q (inclusion le_sup_left f)) ∈ L
      rw [hhK f]; exact hQL (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)
    · rw [Fin.fin_one_eq_zero i]; change h Y.u ∈ L; rw [hhu]
      rcases hgz Y.u (Set.mem_insert _ _) with h0 | ⟨l, hl⟩
      · rw [h0]; exact hQL hu
      · rw [hl]; exact mul_mem (hQL hu) (add_mem (one_mem _) (LiftedCoordinateAction.mem_adjoinParams _ a l))
  have hQr := MonomialElements.fieldRange_le_adjoinParams Y.Q (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinParams K ![Y.u])))
    (fun f f' hff' => by
      rw [AlgHom.comp_apply]; exact congrArg Y.Q (Subtype.ext hff'.symm : f' = inclusion le_sup_left f))
    (fun i f' hf' => by rw [Fin.fin_one_eq_zero i] at hf' ⊢; exact Y.Q_u f' hf')
  have hhL : ∀ x ∈ L, h x ∈ L := IsTorusElement.map_mem_of_mem_adjoinParams h (fun x hx => hF0 x (hQr hx))
    (fun i => by rw [hha]; exact LiftedCoordinateAction.mem_adjoinParams _ a i)
  have hunit : ∀ l, ‖1 + a l‖ = 1 := fun l => by
    have h1 : ‖1 + a l‖₊ = 1 := normValuation_one_add_eq_one_of_isGaussTuple hGa l
    simpa using congrArg NNReal.toReal h1
  have hw : ∀ j, ∃ w : Ω, w ∈ L ∧ ‖w‖ = 1 ∧ g (Z.b j) = Z.b j * w := by
    intro j
    rcases hgz (Z.b j) (Set.mem_insert_of_mem _ ⟨j, rfl⟩) with h0 | ⟨l, hl⟩
    · exact ⟨1, one_mem _, norm_one, by rw [h0, mul_one]⟩
    · exact ⟨1 + a l, add_mem (one_mem _) (LiftedCoordinateAction.mem_adjoinParams _ a l), hunit l, hl⟩
  choose w hwL hw1 hwb using hw
  have hle : L ≤ adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange :=
    sup_le le_sup_right (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have hGb : IsGaussTuple (normValuation Ω) L.val Z.b Z.r := MonomialElements.isGaussTuple_of_le hle Z.gauss
  have hGbw := CompatibleFamilies.ThetaPushOnChart.isGaussTuple_mul hGb (fun j => (⟨w j, hwL j⟩ : L))
  have hr : (fun i => Z.r i * ‖((⟨w i, hwL i⟩ : L) : Ω)‖₊) = Z.r := by
    funext i; have : ‖w i‖₊ = 1 := NNReal.eq (by simpa using hw1 i)
    simp [this]
  rw [hr] at hGbw
  let φ : L →ₐ[k] Ω := (h : Ω →ₐ[k] Ω).comp L.val
  have hGφ : IsGaussTuple (normValuation Ω) φ (fun j => Z.b j * w j) Z.r :=
    AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_forall_mem (fun x => hhL x x.2) hGbw
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := AbsorbingWords.StartingAction.exists_isometric_extension_of_isGaussTuple (L := L) (M := adjoinParams L Z.b) le_sup_left
    (LiftedCoordinateAction.mem_adjoinParams L Z.b) le_rfl (fun i => (Z.r_mem i).1) hGb (φ := φ) (fun x => hhi x) hGφ
  have htr : Algebra.trdeg k (adjoinParams L Z.b) < Cardinal.aleph0 :=
    CastChart.trdeg_adjoinParams_lt_of_trdeg_lt (CastChart.trdeg_adjoinParams_lt_of_trdeg_lt (CastChart.trdeg_finite_of_isFull Y.full) a) Z.b
  obtain ⟨j, hji, hjψ⟩ := hB.ext (adjoinParams L Z.b) htr ψ hψ3
  have hjL : ∀ x ∈ L, j x = h x := fun x hx => by
    have := hjψ (inclusion le_sup_left ⟨x, hx⟩); rw [hψ1] at this; exact this
  have hjb : ∀ i, j (Z.b i) = g (Z.b i) := fun i => by
    have := hjψ ⟨Z.b i, LiftedCoordinateAction.mem_adjoinParams L Z.b i⟩; rw [hψ2] at this; rw [hwb]; exact this
  have hju : j Y.u = g Y.u := by rw [hjL _ (hQL hu), hhu]
  have hag : ∀ y ∈ insert Y.u (Set.range Z.b), j y = g y := by
    rintro y (rfl | ⟨i, rfl⟩)
    · exact hju
    · exact hjb i
  refine ⟨j, ⟨hji, fun i => ?_, ?_, fun y hy => ?_⟩, fun i => ?_⟩
  · rw [hjL _ (LiftedCoordinateAction.mem_adjoinParams _ a i), hha]
  · rintro _ ⟨f, rfl⟩
    rw [hjL _ (hQL (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)), hhK f]
  · rw [hag y hy]; exact hgz y hy
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa [BallDynamics.allVars] using hju
    · simpa [BallDynamics.allVars] using hjb i

end
end PointsUnderAutomorphisms
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
