import Foliation.AllRanks.Global.Stages.UnitRootExtensionDatumHolds

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Polynomial

theorem isUnit_natCast_of_ringHom {A B : Type*} [CommRing A] [CommRing B] (κ : A →+* B) (n : ℕ)
    (h : IsUnit (n : A)) : IsUnit (n : B) := by
  have := h.map κ
  rwa [_root_.map_natCast] at this

theorem unitRootExtensionBaseChange : UnitRootExtensionBaseChange := by
  intro M M' _ _ Δ σ D' n hD hD' hc hn F hF
  have hroot : (X ^ n - Polynomial.C F : M[X]).eval₂ ((algebraMap M' (RootAdjoinedRing n (σ F))).comp σ)
      (adjoinedRoot n (σ F)) = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, Foliation.AllRanks.Global.Stages.adjoinedRoot_pow, sub_self]
  have hof : ∀ f, AdjoinRoot.lift _ _ hroot (algebraMap M (RootAdjoinedRing n F) f) =
      algebraMap M' (RootAdjoinedRing n (σ F)) (σ f) := by
    intro f
    exact AdjoinRoot.lift_of hroot
  refine ⟨AdjoinRoot.lift _ _ hroot, AdjoinRoot.lift_root hroot, hof, ?_⟩
  intro D1 D1' hc1 hc1' i
  have hn' : IsUnit ((n : ℕ) : RootAdjoinedRing n (σ F)) :=
    isUnit_natCast_of_ringHom (algebraMap M' (RootAdjoinedRing n (σ F))) n (hD'.2.1 n (by omega))
  have hsu : IsUnit (adjoinedRoot n (σ F)) := Foliation.AllRanks.Global.Stages.isUnit_adjoinedRoot n (σ F) (hF.map σ) hn
  have key := Foliation.AllRanks.Global.Stages.rootAdjoinedRing_leibniz_eq_zero n F hn (AdjoinRoot.lift _ _ hroot)
    (fun m => D1' i (AdjoinRoot.lift _ _ hroot m) - AdjoinRoot.lift _ _ hroot (D1 i m))
    (fun a b => by simp only [_root_.map_add]; ring)
    (fun a b => by
      simp only [_root_.map_mul, Derivation.leibniz, smul_eq_mul, _root_.map_add]
      ring)
    (fun f => by
      show D1' i (AdjoinRoot.lift _ _ hroot (algebraMap M (RootAdjoinedRing n F) f)) -
        AdjoinRoot.lift _ _ hroot (D1 i (algebraMap M (RootAdjoinedRing n F) f)) = 0
      rw [hof, hc1' i (σ f), hc1 i f, hof]
      show algebraMap M' (RootAdjoinedRing n (σ F)) (D' i (σ f)) - _ = 0
      rw [hc i f, sub_self])
    (by rw [AdjoinRoot.lift_root hroot]; exact hn'.mul (hsu.pow _))
  intro m
  exact (sub_eq_zero.mp (key m))

theorem unitRootExtensionCommonEtale : UnitRootExtensionCommonEtale := by
  intro M _ Δ n hD hn F F' hF hF' u pB
  have hu : IsUnit u := (hF'.mul (hF.unit⁻¹).isUnit).map _
  have ht : (AdjoinRoot.root pB) ^ n = AdjoinRoot.of pB u := by
    have h := AdjoinRoot.mk_self (f := pB)
    simp only [pB] at h
    rw [_root_.map_sub, _root_.map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
    exact h
  have huF : u * algebraMap M (RootAdjoinedRing n F) F = algebraMap M (RootAdjoinedRing n F) F' := by
    simp only [u]
    rw [← _root_.map_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hroot : (X ^ n - Polynomial.C F' : M[X]).eval₂ ((AdjoinRoot.of pB).comp (algebraMap M (RootAdjoinedRing n F)))
      (AdjoinRoot.root pB * AdjoinRoot.of pB (adjoinedRoot n F)) = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, ht, ← _root_.map_pow, Foliation.AllRanks.Global.Stages.adjoinedRoot_pow, ← _root_.map_mul, huF,
      RingHom.comp_apply, sub_self]
  have hof : ∀ f, AdjoinRoot.lift _ _ hroot (algebraMap M (RootAdjoinedRing n F') f) =
      AdjoinRoot.of pB (algebraMap M (RootAdjoinedRing n F) f) := by
    intro f
    exact AdjoinRoot.lift_of hroot
  refine ⟨AdjoinRoot.lift _ _ hroot, AdjoinRoot.lift_root hroot, hof, ?_⟩
  intro D1 D1' hc1 hc1'
  obtain ⟨D0, -, huniq, hdat⟩ := AnyUniverse.adjoinUnitRootIsDatum Δ n hD hn F hF
  have hD1 : D1 = D0 := huniq D1 hc1
  subst hD1
  obtain ⟨DB0, hcB, -, -⟩ := AnyUniverse.adjoinUnitRootIsDatum (Δ.baseChange (algebraMap M (RootAdjoinedRing n F)) D1) n hdat hn u hu
  let DB : Fin Δ.rank → IntDerivation (AdjoinRoot pB) := fun i => DB0 i
  have hcB' : ∀ i m, DB i (AdjoinRoot.of pB m) = AdjoinRoot.of pB (D1 i m) := fun i m => hcB i m
  refine ⟨DB, fun i => ⟨hcB' i, ?_⟩⟩
  have hn' : IsUnit ((n : ℕ) : AdjoinRoot pB) :=
    isUnit_natCast_of_ringHom ((AdjoinRoot.of pB).comp (algebraMap M (RootAdjoinedRing n F))) n (hD.2.1 n (by omega))
  have htu : IsUnit (AdjoinRoot.root pB) := by
    have h : IsUnit (AdjoinRoot.root pB ^ n) := by rw [ht]; exact hu.map _
    exact (isUnit_pow_iff (by omega)).mp h
  have hsu : IsUnit (AdjoinRoot.of pB (adjoinedRoot n F)) := (Foliation.AllRanks.Global.Stages.isUnit_adjoinedRoot n F hF hn).map _
  have key := Foliation.AllRanks.Global.Stages.rootAdjoinedRing_leibniz_eq_zero n F' hn (AdjoinRoot.lift _ _ hroot)
    (fun m => DB i (AdjoinRoot.lift _ _ hroot m) - AdjoinRoot.lift _ _ hroot (D1' i m))
    (fun a b => by simp only [_root_.map_add]; ring)
    (fun a b => by
      simp only [_root_.map_mul, Derivation.leibniz, smul_eq_mul, _root_.map_add]
      ring)
    (fun f => by
      show DB i (AdjoinRoot.lift _ _ hroot (algebraMap M (RootAdjoinedRing n F') f)) -
        AdjoinRoot.lift _ _ hroot (D1' i (algebraMap M (RootAdjoinedRing n F') f)) = 0
      rw [hof, hcB', hc1 i f, hc1' i f, hof, sub_self])
    (by rw [AdjoinRoot.lift_root hroot]; exact hn'.mul ((htu.mul hsu).pow _))
  intro m'
  exact sub_eq_zero.mp (key m')

end Foliation.AllRanks.Global.Stages

end
