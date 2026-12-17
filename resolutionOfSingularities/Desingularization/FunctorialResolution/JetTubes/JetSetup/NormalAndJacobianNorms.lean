import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes TensorProduct

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

section

variable (T6 : S.TubeCover) (h : MvPolynomial (Fin S.L) k) {R Aa : Type u} [CommRing R] [CommRing Aa]
  [Algebra R Aa] [Algebra R (S.AwayShiftedCoord h)] [Algebra k Aa]

variable {κ : Type u} [Field κ] [Algebra k κ]

private theorem sSup_hahnNorm_map_ringHom {X Y : Type u} [CommRing X] [CommRing Y] (f : X →+* Y)
    (g : Y →+* HahnRing κ) (I : Ideal X) :
    sSup ((fun y => hahnNorm (g y)) '' (↑(I.map f) : Set Y)) =
      sSup ((fun x => hahnNorm (g (f x))) '' (↑I : Set X)) := by
  show ArcNorms.setSupNorm (⇑g) ↑(I.map f) = ArcNorms.setSupNorm (⇑(g.comp f)) ↑I
  have hB := ArcNorms.setSupNorm_nonneg (⇑(g.comp f)) (↑I : Set X)
  apply le_antisymm
  · refine ArcNorms.setSupNorm_le (fun a ha => ?_) hB
    have ha' : a ∈ Ideal.span (⇑f '' (↑I : Set X)) := ha
    clear ha
    induction ha' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact ArcNorms.hahnNorm_le_setSupNorm (f := ⇑(g.comp f)) hx
    | zero => simpa [HahnNorm.hahnNorm_zero] using hB
    | add a b _ _ ha hb =>
      rw [map_add]
      exact (HahnNorm.hahnNorm_add_le_max _ _).trans (max_le ha hb)
    | smul a b _ hb =>
      rw [smul_eq_mul, map_mul, HahnNorm.hahnNorm_mul]
      exact (mul_le_of_le_one_left (HahnNorm.hahnNorm_nonneg _) (HahnNorm.hahnNorm_le_one _)).trans hb
  · refine ArcNorms.setSupNorm_le (fun x hx => ?_) (ArcNorms.setSupNorm_nonneg _ _)
    exact ArcNorms.hahnNorm_le_setSupNorm (f := ⇑g) (Ideal.mem_map_of_mem f hx)

private theorem sSup_hahnNorm_sup {X : Type u} [CommRing X] [Algebra k X]
    (y : X →ₐ[k] HahnRing κ) (I J : Ideal X) :
    sSup ((fun a => hahnNorm (y a)) '' (↑(I ⊔ J) : Set X)) =
      max (sSup ((fun a => hahnNorm (y a)) '' (↑I : Set X))) (sSup ((fun a => hahnNorm (y a)) '' (↑J : Set X))) :=
  ArcNorms.setSupNorm_sup y I J

private theorem sSup_hahnNorm_span_singleton_mul {X : Type u} [CommRing X] [Algebra k X]
    (y : X →ₐ[k] HahnRing κ) (x : X) (J : Ideal X) :
    sSup ((fun a => hahnNorm (y a)) '' (↑(Ideal.span {x} * J) : Set X)) =
      hahnNorm (y x) * sSup ((fun a => hahnNorm (y a)) '' (↑J : Set X)) := by
  show ArcNorms.setSupNorm (⇑y) ↑(Ideal.span {x} * J) = hahnNorm (y x) * ArcNorms.setSupNorm (⇑y) ↑J
  have h0 := HahnNorm.hahnNorm_nonneg (y x)
  have hJ := ArcNorms.setSupNorm_nonneg (⇑y) (↑J : Set X)
  apply le_antisymm
  · refine ArcNorms.setSupNorm_le (fun a ha => ?_) (mul_nonneg h0 hJ)
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 ha
    rw [map_mul, HahnNorm.hahnNorm_mul]
    exact mul_le_mul_of_nonneg_left (ArcNorms.hahnNorm_le_setSupNorm (f := ⇑y) hz) h0
  · rcases h0.eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact ArcNorms.setSupNorm_nonneg _ _
    · rw [mul_comm, ← le_div_iff₀ h]
      refine ArcNorms.setSupNorm_le (fun z hz => ?_) (div_nonneg (ArcNorms.setSupNorm_nonneg _ _) h0)
      rw [le_div_iff₀ h, mul_comm, ← HahnNorm.hahnNorm_mul, ← map_mul]
      exact ArcNorms.hahnNorm_le_setSupNorm (f := ⇑y)
        (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hz)

private theorem hahnNorm_pow' (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => simp [HahnNorm.hahnNorm_one]
  | succ n ih => rw [pow_succ, HahnNorm.hahnNorm_mul, ih, pow_succ]

private theorem comp_frameCoordToTubeChart_apply (α : S.TubeIndex)
    (g : Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α) →+* HahnRing κ)
    (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hξ : ∀ x, ξ x = g (algebraMap _ _ (S.toTensorChart h (R := R) (Aa := Aa) x)))
    (hxu : IsUnit (S.uValues ξ α.1.1 * S.uValues ξ α.1.2.1))
    (e : S.TubeRing α.1.1 α.1.2.1) :
    g (S.frameCoordToTubeChart h (R := R) (Aa := Aa) α e) = (S.chartEvaluation α.1.1 α.1.2.1 (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu) e := by
  have key : g.comp (S.frameCoordToTubeChart h (R := R) (Aa := Aa) α) = (S.chartEvaluation α.1.1 α.1.2.1 (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu).toRingHom := by
    apply IsLocalization.ringHom_ext
      (Submonoid.powers (MvPolynomial.X (some α.1.1) * MvPolynomial.X (some α.1.2.1) :
        Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank))
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply]
    rw [S.frameCoordToTubeChart_algebraMap, ← hξ]
    show _ = (S.chartEvaluation α.1.1 α.1.2.1 (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu) (algebraMap _ _ p)
    rw [S.chartEvaluation_algebraMap]
    exact RingHom.congr_fun (S.frameCoordHom_comp_point ξ) p
  exact RingHom.congr_fun key e

theorem norm_restrict_tubeChart (α : S.TubeIndex) (g : Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α) →+* HahnRing κ)
    (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hξ : ∀ x, ξ x = g (algebraMap _ _ (S.toTensorChart h (R := R) (Aa := Aa) x)))
    (ht0 : S.tValue ξ ≠ 0) (ht1 : hahnNorm (S.tValue ξ) < 1) (hxu : IsUnit (S.uValues ξ α.1.1 * S.uValues ξ α.1.2.1)) (e : S.TubeRing α.1.1 α.1.2.1) :
    g (S.frameCoordToTubeChart h (R := R) (Aa := Aa) α e) =
      (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu).toAlgHom e := by
  exact comp_frameCoordToTubeChart_apply S h α g ξ hξ hxu e

theorem norm_tubeJacobianIdeal (α : S.TubeIndex) (g : Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α) →+* HahnRing κ)
    (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hξ : ∀ x, ξ x = g (algebraMap _ _ (S.toTensorChart h (R := R) (Aa := Aa) x)))
    (ht0 : S.tValue ξ ≠ 0) (ht1 : hahnNorm (S.tValue ξ) < 1) (hxu : IsUnit (S.uValues ξ α.1.1 * S.uValues ξ α.1.2.1)) :
    sSup ((fun x => hahnNorm (g x)) '' (S.tubeJacobianIdeal h (R := R) (Aa := Aa) T6 α : Set _)) =
      supNorm (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu)
        ((S.tubeChartAt T6 α).embeddingData.jacobianIdeal S.tubeLevel) := by
  have hc : ∀ e, g (S.frameCoordToTubeChart h (R := R) (Aa := Aa) α e) = (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu).toAlgHom e :=
    comp_frameCoordToTubeChart_apply S h α g ξ hξ hxu
  unfold JetSetup.tubeJacobianIdeal FormalTubes.supNorm
  rw [sSup_hahnNorm_map_ringHom]
  simp only [hc]

theorem norm_tubeNormalIdeal (α : S.TubeIndex) (g : Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α) →+* HahnRing κ)
    (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hξ : ∀ x, ξ x = g (algebraMap _ _ (S.toTensorChart h (R := R) (Aa := Aa) x)))
    (ht0 : S.tValue ξ ≠ 0) (ht1 : hahnNorm (S.tValue ξ) < 1) (hxu : IsUnit (S.uValues ξ α.1.1 * S.uValues ξ α.1.2.1)) :
    sSup ((fun x => hahnNorm (g x)) '' (S.tubeNormalIdeal h (R := R) (Aa := Aa) T6 α : Set _)) =
      max (supNorm (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu)
          ((S.tubeChartAt T6 α).embeddingData.newtonIdeal S.tubeLevel))
        (hahnNorm (S.tValue ξ) ^ S.M *
          supNorm (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu)
            ((S.tubeChartAt T6 α).embeddingData.jacobianIdeal S.tubeLevel)) := by
  have hc : ∀ e, g (S.frameCoordToTubeChart h (R := R) (Aa := Aa) α e) = (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu).toAlgHom e :=
    comp_frameCoordToTubeChart_apply S h α g ξ hξ hxu
  have hp : (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu).toAlgHom (S.tubeChartAt T6 α).embeddingData.parameter = S.tValue ξ :=
    S.chartEvaluation_parameter T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1)
      (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu
  unfold JetSetup.tubeNormalIdeal FormalTubes.supNorm
  rw [sSup_hahnNorm_map_ringHom]
  simp only [hc]
  rw [sSup_hahnNorm_sup, sSup_hahnNorm_span_singleton_mul, map_pow, hahnNorm_pow', hp]

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
