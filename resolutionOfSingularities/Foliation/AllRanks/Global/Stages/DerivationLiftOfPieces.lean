import Foliation.AllRanks.Global.Stages.DerivationLiftPieceKinds

noncomputable section

namespace Foliation.AllRanks.Global.Stages.DerivationLift

open Desingularization.LogRegularModels Compat.Torification Resolution Polynomial

universe u

set_option maxHeartbeats 1000000

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem natCast_ne_zero_of_datum {M : Type u} [CommRing M] {Δ : DerivationDatum M} (hΔ : Δ.IsLieDatum) (π : M →+* E)
    {m : ℕ} (hm : m ≠ 0) : ((m : ℕ) : E) ≠ 0 := by
  have hu' := (hΔ.2.1 m hm).map π
  rw [_root_.map_natCast] at hu'
  exact hu'.ne_zero

theorem hasTangentLift_piece (K : IntermediateField k E) {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n)
    (v : List ℚ) (w N : ℕ) (j : Subalgebra k E → Set E) (a : sys.ι) {A' : Type u} [CommRing A']
    (Dn : StageDatum E A' n) (hpc : IsPiece K sys v w N j a Dn) (hwN : 1 ≤ w * N)
    (hDat : (sys.datum a).Δ.IsLieDatum) {R : Type*} [CommRing R] [Algebra R E] (θ : Derivation R E E)
    (hold : HasTangentLift (sys.datum a).Δ (sys.datum a).π θ) : HasTangentLift Dn.Δ Dn.π θ := by
  obtain ⟨ph, t, h, hh, Dh, hC, hk⟩ := hpc
  have hlift : ∀ f, localizedHom (sys.datum a) h hh (algebraMap (sys.datum a).M (Localization.Away h) f) = (sys.datum a).π f :=
    fun f => IsLocalization.lift_eq _ _
  have hloc : HasTangentLift (localizedDatum (sys.datum a) h Dh) (localizedHom (sys.datum a) h hh) θ :=
    hasTangentLift_baseChange (sys.datum a).Δ (algebraMap (sys.datum a).M (Localization.Away h)) Dh hC (sys.datum a).π
      (localizedHom (sys.datum a) h hh) hlift (derivationAlongUnique_away h _ (by rw [hlift]; exact hh)) θ hold
  rcases hk with hk1 | hk2
  · obtain ⟨ci, -, hHyp, -, -, hph0, Dt, D1, π1, hExt, hCD, hπ1, hπ1s, ht, ⟨ε, hr, hD, hR, hπε⟩, -⟩ := hk1
    have hs : π1 ci.radicalInChart ≠ 0 := by
      rw [hπ1s]; rintro rfl
      rw [zero_pow (by omega)] at ht
      exact hph0 ht.symm
    exact hasTangentLift_ringEquiv ε D1 Dn.Δ hr hD hR π1 Dn.π hπε θ
      (hasTangentLift_kummerChart ci (localizedDatum (sys.datum a) h Dh) rfl v hHyp Dt hExt D1 hCD (localizedHom (sys.datum a) h hh) π1 hπ1 hs θ hloc)
  · obtain ⟨-, -, -, D1, π1, hC1, hπ1, hπs, ⟨ε, hr, hD, hR, hπε⟩, -⟩ := hk2
    have hE : ((w * N : ℕ) : E) ≠ 0 := natCast_ne_zero_of_datum hDat (sys.datum a).π (by omega)
    have hb := hasTangentLift_baseChange (localizedDatum (sys.datum a) h Dh)
      (algebraMap (Localization.Away h) (RootAdjoinedRing (w * N) (1 : Localization.Away h))) D1 hC1
      (localizedHom (sys.datum a) h hh) π1 hπ1
      (derivationAlongUnique_adjoinRoot (w * N) hwN (1 : Localization.Away h) π1 hE (by
        show π1 (adjoinedRoot (w * N) (1 : Localization.Away h)) ≠ 0
        rw [hπs]; exact one_ne_zero)) θ hloc
    exact hasTangentLift_ringEquiv (Δ1 := (localizedDatum (sys.datum a) h Dh).baseChange
      (algebraMap (Localization.Away h) (RootAdjoinedRing (w * N) (1 : Localization.Away h))) D1) ε Dn.Δ hr hD hR π1 Dn.π hπε θ hb

theorem tangentLiftClause_of_pieces (K : IntermediateField k E) {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (Yi : Model k K) (sys sys' : StageSystem K CS n)
    (v : List ℚ) (w N : ℕ) (j : Subalgebra k E → Set E) (hsys : sys.IsStageSystem K P F X π Yi) (hwN : 1 ≤ w * N)
    (hpc : ∀ a', ∃ a, sys.pair a = sys'.pair a' ∧ IsPiece K sys v w N j a (sys'.datum a')) :
    LogDerivationsLiftToDatum K F X π sys' := by
  intro a' θ hθ
  obtain ⟨a, hpa, hp⟩ := hpc a'
  have hold : HasTangentLift (sys.datum a).Δ (sys.datum a).π θ :=
    hsys.2.2.2.2.2.2.2.2.1 a θ (by rw [hpa]; exact hθ)
  exact hasTangentLift_piece K sys v w N j a (sys'.datum a') hp hwN (hsys.1 a).1 θ hold

end Foliation.AllRanks.Global.Stages.DerivationLift

end
