import Foliation.AllRanks.Global.Stages.RootPieceExists
import Foliation.AllRanks.Global.Stages.RootsOfUnityStep

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages Polynomial

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem chart_localize_eq_awayE {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n) (h : D.M) (hh : D.π h ≠ 0)
    (hO : IsIntClosedInFracE (normE (Algebra.adjoin k (Set.range D.π)))) :
    normE (Algebra.adjoin k (Set.range (localizedHom D h hh))) = awayE (normE (Algebra.adjoin k (Set.range D.π))) (D.π h) := by
  have hlift : ∀ m, localizedHom D h hh (algebraMap D.M (Localization.Away h) m) = D.π m :=
    fun m => IsLocalization.Away.lift_eq h (isUnit_iff_ne_zero.mpr hh) m
  have hπO : ∀ m, D.π m ∈ normE (Algebra.adjoin k (Set.range D.π)) := fun m =>
    self_le_normE _ (Algebra.subset_adjoin (Set.mem_range_self m))
  have hDB : Algebra.adjoin k (Set.range (localizedHom D h hh)) ≤ awayE (normE (Algebra.adjoin k (Set.range D.π))) (D.π h) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨l, m, hml⟩ := IsLocalization.Away.surj h x
    have h1 := congrArg (localizedHom D h hh) hml
    rw [_root_.map_mul, _root_.map_pow, hlift, hlift] at h1
    have e1 : localizedHom D h hh x = D.π m * (D.π h)⁻¹ ^ l := by
      rw [← h1, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hh), mul_one]
    rw [e1]
    exact Subalgebra.mul_mem _ (subalgebra_le_awayE _ _ (hπO m)) (Subalgebra.pow_mem _ (inv_mem_awayE_self _ _) l)
  apply le_antisymm
  · exact normE_le_of_closed hDB (isIntClosedInFracE_awayE hO (hπO h) hh)
  · refine awayE_le_of_inv_mem ?_ ?_
    · refine normE_mono (Algebra.adjoin_mono ?_)
      rintro _ ⟨m, rfl⟩
      exact ⟨algebraMap _ _ m, hlift m⟩
    · obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h
      have e1 : (D.π h)⁻¹ = localizedHom D h hh (↑u⁻¹ : Localization.Away h) := by
        have h2 : localizedHom D h hh (↑u⁻¹ : Localization.Away h) * D.π h = 1 := by
          rw [← hlift, ← hu, ← _root_.map_mul, Units.inv_mul, _root_.map_one]
        exact (eq_inv_of_mul_eq_one_left h2).symm
      rw [e1]
      exact self_le_normE _ (Algebra.subset_adjoin ⟨_, rfl⟩)

theorem lowInvPiece_range_eq {M : Type u} [CommRing M] (e : ℕ) (ψ : M →+* E) (π1 : RootAdjoinedRing e (1 : M) →+* E)
    (hcomp : ∀ f, π1 (algebraMap M (RootAdjoinedRing e (1 : M)) f) = ψ f) (hs : π1 (adjoinedRoot e (1 : M)) = 1) :
    Set.range π1 = Set.range ψ := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      refine ⟨p.eval 1, ?_⟩
      rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.hom_eval₂]
      have e1 : π1.comp (algebraMap M (RootAdjoinedRing e (1 : M))) = ψ := RingHom.ext hcomp
      rw [e1]
      have e2 : π1 (AdjoinRoot.root (X ^ e - C (1 : M))) = 1 := hs
      rw [e2, Polynomial.eval₂_at_one]
  · rintro _ ⟨m, rfl⟩
    exact ⟨algebraMap _ _ m, hcomp m⟩

set_option maxHeartbeats 4000000 in
theorem lowInvPiece_exists {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (F0 : Submodule K (Derivation k K K))
    (X : Model k K) (π : IdealSheaf k K) (hPres : P.IsPresentation K F0 X π) (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ)
    (j : Subalgebra k E → Set E) (a : sys.ι)
    (hSt : letI := algebraOfLe (P.base_le (sys.pair a));
      (sys.datum a).IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom)
    (h : (sys.datum a).M) (hh : (sys.datum a).π h ≠ 0) (Dh : Fin (sys.datum a).Δ.rank → IntDerivation (Localization.Away h))
    (hcomp : (sys.datum a).Δ.CompatibleDerivations (algebraMap (sys.datum a).M (Localization.Away h)) Dh)
    (hk2 : ∀ P : Ideal (sys.datum a).M, P.IsPrime → (sys.datum a).Δ.ideal ≤ P → h ∉ P → InvariantLexLt ((sys.datum a).Δ.invariantAt P) v)
    (hwN : 1 ≤ w * N) (h1j : (1 : E) ∈ j (awayE (sys.chart K a) ((sys.datum a).π h)))
    (hjsub : j (awayE (sys.chart K a) ((sys.datum a).π h)) ⊆ awayE (sys.chart K a) ((sys.datum a).π h)) :
    ∃ Dn : StageDatum E (CS.admissibleCover (sys.pair a)) n,
      (letI := algebraOfLe (P.base_le (sys.pair a));
        Dn.IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom) ∧
      IsTrivialPiece (sys.chart K a) j (sys.datum a) h hh Dh v w N Dn 1 1 := by
  letI := algebraOfLe (P.base_le (sys.pair a))
  obtain ⟨hPair, hPA, -⟩ := hPres (sys.pair a)
  have hinj : Function.Injective (CS.chart (sys.pair a)).val.toRingHom := Subtype.val_injective
  have hLoc := stageLocalizationIsStage (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom
    (P.polyAction (sys.pair a)) (sys.datum a) hSt h hh Dh hcomp
  have hdat : (sys.datum a).Δ.IsLieDatum := hSt.1
  have hdatLoc : (localizedDatum (sys.datum a) h Dh).IsLieDatum := hLoc.1
  have hinvh : ∀ P : Ideal (Localization.Away h), P.IsPrime → (localizedDatum (sys.datum a) h Dh).ideal ≤ P →
      InvariantLexLt ((localizedDatum (sys.datum a) h Dh).invariantAt P) v := by
    intro P hP hRP
    have hRq : (sys.datum a).Δ.ideal ≤ P.comap (algebraMap (sys.datum a).M (Localization.Away h)) := Ideal.map_le_iff_le_comap.1 hRP
    have hqP := Ideal.comap_isPrime (algebraMap (sys.datum a).M (Localization.Away h)) P
    obtain ⟨-, hinv, -⟩ := AnyUniverse.invariantBaseChange (sys.datum a).Δ (algebraMap (sys.datum a).M (Localization.Away h)) Dh _ P
      hdat hdatLoc hcomp hqP hRq hP rfl
    rw [hinv]
    refine hk2 _ hqP hRq ?_
    intro hmem
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
  obtain ⟨D1, hD1c, -, -⟩ := AnyUniverse.adjoinUnitRootIsDatum (localizedDatum (sys.datum a) h Dh) (w * N) hdatLoc hwN 1 isUnit_one
  obtain ⟨π1, hcomp1, hs1, hStage, -⟩ := stepOnTrivialChart (P.δ (sys.pair a)) (P.structConst (sys.pair a)) (P.logIdeal (sys.pair a))
    (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom hPair hinj (P.polyAction (sys.pair a)) hPA _ hLoc v (w * N) hwN hinvh
    D1 hD1c
  refine ⟨_, hStage, rfl, rfl, hinvh, D1, π1, hD1c, hcomp1, hs1, ⟨RingEquiv.refl _, rfl, fun i f => rfl, ?_,
    fun f => rfl⟩, h1j, ?_⟩
  · apply le_antisymm
    · intro x hx
      exact Ideal.mem_map_of_mem _ hx
    · exact Ideal.map_le_iff_le_comap.2 (fun x hx => hx)
  · have hO : IsIntClosedInFracE (sys.chart K a) := isIntClosedInFracE_normE _
    have hπO : (sys.datum a).π h ∈ sys.chart K a := self_le_normE _ (Algebra.subset_adjoin (Set.mem_range_self h))
    rw [rootChart_one_one (isIntClosedInFracE_awayE hO hπO hh) hjsub]
    show normE (Algebra.adjoin k (Set.range π1)) = awayE (normE (Algebra.adjoin k (Set.range (sys.datum a).π))) ((sys.datum a).π h)
    rw [← chart_localize_eq_awayE (sys.datum a) h hh hO]
    rw [lowInvPiece_range_eq (w * N) (localizedHom (sys.datum a) h hh) π1 hcomp1 hs1]

end Foliation.AllRanks.Global.Stages

end
