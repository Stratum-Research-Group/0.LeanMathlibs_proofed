import Foliation.AllRanks.Global.Stages.RootPieceIdeal
import Foliation.AllRanks.Global.Stages.ZigzagAtNextStage
import Foliation.AllRanks.Global.Stages.KummerStepHolds
import Foliation.AllRanks.Global.Stages.StageDatumRestriction

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem hyp_of_replace_of_mem_Jr {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (Δ : DerivationDatum M) (hr : Δ.rank = r) (v : List ℚ)
    (h : ci.ChartHypotheses Δ hr v) (F : M) (hF : F ∈ ci.reesIdeal ci.exponent) : ({ci with radicand := F} : BlowupChartData M r).ChartHypotheses Δ hr v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, h12, h13, h14, h15, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hF, h12, h13, h14, h15, h16⟩

set_option maxHeartbeats 4000000 in
theorem rootPiece_exists {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (F0 : Submodule K (Derivation k K K))
    (X : Model k K) (π : IdealSheaf k K) (hPres : P.IsPresentation K F0 X π) (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ)
    (j : Subalgebra k E → Set E) (a : sys.ι)
    (hSt : letI := algebraOfLe (P.base_le (sys.pair a));
      (sys.datum a).IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom)
    (h : (sys.datum a).M) (hh : (sys.datum a).π h ≠ 0) (Dh : Fin (sys.datum a).Δ.rank → IntDerivation (Localization.Away h))
    (hcomp : (sys.datum a).Δ.CompatibleDerivations (algebraMap (sys.datum a).M (Localization.Away h)) Dh)
    (ci : BlowupChartData (Localization.Away h) (sys.datum a).Δ.rank) (hci : ci.ChartHypotheses (localizedDatum (sys.datum a) h Dh) rfl v)
    (hw : ci.denominator = w) (hN : ci.exponent = N)
    (hjB : j (awayE (sys.chart K a) ((sys.datum a).π h)) =
      spanIn (awayE (sys.chart K a) ((sys.datum a).π h)) (localizedHom (sys.datum a) h hh '' (ci.reesIdeal ci.exponent : Set (Localization.Away h))))
    (F : Localization.Away h) (hF : F ∈ ci.reesIdeal ci.exponent) (hF0 : localizedHom (sys.datum a) h hh F ≠ 0)
    (t : E) (ht : t ^ (w * N) = localizedHom (sys.datum a) h hh F) :
    ∃ Dn : StageDatum E (CS.admissibleCover (sys.pair a)) n,
      (letI := algebraOfLe (P.base_le (sys.pair a));
        Dn.IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom) ∧
      IsRootChartPiece (sys.chart K a) j (sys.datum a) h hh Dh v w N Dn (localizedHom (sys.datum a) h hh F) t := by
  letI := algebraOfLe (P.base_le (sys.pair a))
  obtain ⟨hPair, hPA, -⟩ := hPres (sys.pair a)
  have hinj : Function.Injective (CS.chart (sys.pair a)).val.toRingHom := Subtype.val_injective
  have hLoc := stageLocalizationIsStage (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom
    (P.polyAction (sys.pair a)) (sys.datum a) hSt h hh Dh hcomp
  set ci' : BlowupChartData (Localization.Away h) (sys.datum a).Δ.rank := {ci with radicand := F} with hci'def
  have hci' : ci'.ChartHypotheses (localizedDatum (sys.datum a) h Dh) rfl v := hyp_of_replace_of_mem_Jr ci _ rfl v hci F hF
  have hw' : ci'.denominator = w := hw
  have hN' : ci'.exponent = N := hN
  have ht' : t ^ (ci'.denominator * ci'.exponent) = localizedHom (sys.datum a) h hh ci'.radicand := by rw [hw', hN']; exact ht
  obtain ⟨π1, hπ1, hπ1s, -, hstage, hrange, hint⟩ := stepOnContactChart (P.δ (sys.pair a)) (P.structConst (sys.pair a))
    (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom hPair hinj (P.polyAction (sys.pair a)) hPA _ hLoc
    rfl ci' v hci' hF0 t ht'
  obtain ⟨Dt, hDt⟩ := (AnyUniverse.fieldsExtendUniquelyToChart (localizedDatum (sys.datum a) h Dh) rfl ci' v hci').1
  obtain ⟨⟨D1, hD1, -⟩, -⟩ := AnyUniverse.blowupChartIsDatum (localizedDatum (sys.datum a) h Dh) rfl ci' v hci' Dt hDt
  obtain ⟨hSt1, -⟩ := hstage Dt hDt D1 hD1
  refine ⟨_, hSt1, ci', rfl, hci', hw', hN', hF0, Dt, D1, π1, hDt, hD1, hπ1, hπ1s, ?_, ?_, ?_, ?_⟩
  · first
      | exact ht'
      | exact ht
  · refine ⟨RingEquiv.refl _, rfl, fun i f => rfl, ?_, fun f => rfl⟩
    apply le_antisymm
    · intro x hx
      exact Ideal.mem_map_of_mem _ hx
    · exact Ideal.map_le_iff_le_comap.2 (fun x hx => hx)
  · rw [hjB]
    exact Submodule.subset_span ⟨F, hF, rfl⟩
  ·
    have hwN : 0 < ci'.denominator * ci'.exponent := by
      obtain ⟨-, h2, h3, -⟩ := hci'
      exact Nat.mul_pos h2 h3
    have hlift : ∀ m, localizedHom (sys.datum a) h hh (algebraMap (sys.datum a).M (Localization.Away h) m) = (sys.datum a).π m :=
      fun m => IsLocalization.Away.lift_eq h (isUnit_iff_ne_zero.mpr hh) m
    have hπO : ∀ m, (sys.datum a).π m ∈ sys.chart K a := fun m =>
      self_le_normE _ (Algebra.subset_adjoin (Set.mem_range_self m))
    have hDB : Algebra.adjoin k (Set.range (localizedHom (sys.datum a) h hh)) ≤ awayE (sys.chart K a) ((sys.datum a).π h) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨x, rfl⟩
      obtain ⟨l, m, hml⟩ := IsLocalization.Away.surj h x
      have h1 := congrArg (localizedHom (sys.datum a) h hh) hml
      rw [map_mul, map_pow, hlift, hlift] at h1
      have e1 : localizedHom (sys.datum a) h hh x = (sys.datum a).π m * ((sys.datum a).π h)⁻¹ ^ l := by
        rw [← h1, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hh), mul_one]
      rw [e1]
      exact Subalgebra.mul_mem _ (subalgebra_le_awayE _ _ (hπO m)) (Subalgebra.pow_mem _ (inv_mem_awayE_self _ _) l)
    have hBn : awayE (sys.chart K a) ((sys.datum a).π h) ≤ normE (Algebra.adjoin k (Set.range (localizedHom (sys.datum a) h hh))) := by
      refine awayE_le_of_inv_mem ?_ ?_
      · refine normE_mono (Algebra.adjoin_mono ?_)
        rintro _ ⟨m, rfl⟩
        exact ⟨algebraMap _ _ m, hlift m⟩
      · obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h
        have e1 : ((sys.datum a).π h)⁻¹ = localizedHom (sys.datum a) h hh (↑u⁻¹ : Localization.Away h) := by
          have h2 : localizedHom (sys.datum a) h hh (↑u⁻¹ : Localization.Away h) * (sys.datum a).π h = 1 := by
            rw [← hlift, ← hu, ← map_mul, Units.inv_mul, map_one]
          exact (eq_inv_of_mul_eq_one_left h2).symm
        rw [e1]
        exact self_le_normE _ (Algebra.subset_adjoin ⟨_, rfl⟩)
    show normE (Algebra.adjoin k (Set.range π1)) = _
    rw [hjB]
    exact rootPiece_chart_eq_rootChart ci' (localizedHom (sys.datum a) h hh) π1 hπ1 hπ1s hF0 ht' hwN hrange hint hDB hBn

end Foliation.AllRanks.Global.Stages

end
