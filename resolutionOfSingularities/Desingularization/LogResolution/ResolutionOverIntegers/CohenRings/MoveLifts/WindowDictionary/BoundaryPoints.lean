import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryComponentDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BoundaryComponentGluing

universe u

namespace BoundaryComponentGluing

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem isCenter_unique (hC : UntiltFieldIsValued Vp) (hP : ValuativePointProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {P : UntiltPoint Vp k K tt}
    {R R' : Subalgebra k K} (hR : R ∈ W) (hR' : R' ∈ W) (h : IsCenter P R) (h' : IsCenter P R') : R = R' :=
  hP.cen_uniq (w := UntiltPointSubalgebra.toLocalSeminorm hC P) hW hR hR' h h'

theorem untiltIdealNorm_eq_of_subset (hC : UntiltFieldIsValued Vp) (hP : ValuativePointProperties k) {W V V' : PointSpace k K} (hW : IsNormalVariety W) (h1 : V' ⊆ V)
    (h2 : V ⊆ W) {P : UntiltPoint Vp k K tt} (hc : ∃ R ∈ V', IsCenter P R) (J : IdealSheaf k K) : untiltIdealNorm V' J P = untiltIdealNorm V J P := by
  have e1 : idealNorm V' J (UntiltPointSubalgebra.toLocalSeminorm hC P) = idealNorm W J (UntiltPointSubalgebra.toLocalSeminorm hC P) :=
    hP.norm_res hW (h1.trans h2) hc
  have e2 : idealNorm V J (UntiltPointSubalgebra.toLocalSeminorm hC P) = idealNorm W J (UntiltPointSubalgebra.toLocalSeminorm hC P) := by
    obtain ⟨R, hR, h⟩ := hc
    exact hP.norm_res hW h2 ⟨R, h1 hR, h⟩
  exact e1.trans e2.symm

theorem toFun_pow (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

theorem boundaryPoints_mono {j : ℕ} {F : EquivariantBoundaryVariety k K j} {A B : PointSpace k K} (h : A ⊆ B) {P : UntiltPoint Vp k K tt}
    (hP : P ∈ boundaryPoints (Vp := Vp) (t := tt) F A) : P ∈ boundaryPoints (Vp := Vp) (t := tt) F B := by
  obtain ⟨⟨h1, h2, ⟨R, hR, hc⟩, h4⟩, h5⟩ := hP
  exact ⟨⟨h1, h2, ⟨R, h hR, hc⟩, h4⟩, h5⟩

theorem mem_boundaryPoints_of_isCenter {j : ℕ} {F : EquivariantBoundaryVariety k K j} {A B : PointSpace k K} {P : UntiltPoint Vp k K tt}
    (hP : P ∈ boundaryPoints (Vp := Vp) (t := tt) F B) {R : Subalgebra k K} (hR : R ∈ A) (hc : IsCenter P R) :
    P ∈ boundaryPoints (Vp := Vp) (t := tt) F A := by
  obtain ⟨⟨h1, h2, -, h4⟩, h5⟩ := hP
  exact ⟨⟨h1, h2, ⟨R, hR, hc⟩, h4⟩, h5⟩

theorem one_notMem_pullback_of_untiltIdealNorm_lt_one (hC : UntiltFieldIsValued Vp) (hP : ValuativePointProperties k) (hM : ModelProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K}
    (hW : F.IsBlowupModel W) {P : UntiltPoint Vp k K tt} (hlt : untiltIdealNorm F.X F.π P < 1) {R : Subalgebra k K} (hR : R ∈ W)
    (hc : IsCenter P R) : (1 : K) ∉ pullback F.X F.π R := by
  intro h1
  obtain ⟨hRX, h1X⟩ := ((hM.var hW).2.2.2.2.2 R).mp ⟨hR, h1⟩
  have h := (hP.norm_ops (W := F.X) (I := F.π) (J := F.π) (w := UntiltPointSubalgebra.toLocalSeminorm hC P) F.var F.idl F.idl
    ⟨R, hRX, hc⟩).2.2.2.2.2.2 R hRX hc
  have e : idealNorm F.X F.π (UntiltPointSubalgebra.toLocalSeminorm hC P) = 1 := h.mpr h1X
  have : untiltIdealNorm F.X F.π P = 1 := e
  linarith

theorem mem_withoutOtherPieces_of_mem {n : ℕ} {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V : PointSpace k K} {C : Fin n → PointSpace k K} (hD : IsBoundaryComponentDecomposition F V C)
    {R : Subalgebra k K} (hR : R ∈ V) {i : Fin n} (hi : R ∈ C i) : R ∈ withoutOtherPieces V C i :=
  ⟨hR, fun i' hne hR' => Set.disjoint_left.mp (hD.2.2.1 i' i hne) hR' hi⟩

theorem exists_mem_boundaryPoints_withoutOtherPieces (hC : UntiltFieldIsValued Vp) (hP : ValuativePointProperties k) (hM : ModelProperties k) {n j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K}
    {C : Fin n → PointSpace k K} (hD : IsBoundaryComponentDecomposition F V C) (hW : F.IsBlowupModel W) (hVW : V ⊆ W) {P : UntiltPoint Vp k K tt}
    (hPt : P ∈ boundaryPoints (Vp := Vp) (t := tt) F V) : ∃ i, P ∈ boundaryPoints (Vp := Vp) (t := tt) F (withoutOtherPieces V C i) := by
  obtain ⟨⟨-, -, ⟨R, hR, hc⟩, -⟩, hlt⟩ := id hPt
  obtain ⟨i, hi⟩ := hD.2.1 R ⟨hR, one_notMem_pullback_of_untiltIdealNorm_lt_one hC hP hM hW hlt (hVW hR) hc⟩
  exact ⟨i, mem_boundaryPoints_of_isCenter hPt (mem_withoutOtherPieces_of_mem hD hR hi) hc⟩

theorem untiltIdealNorm_lt_one_of_pow_eq_boundaryIdeal (hC : UntiltFieldIsValued Vp) (hP : ValuativePointProperties k) (hM : ModelProperties k) (hV : VarietyProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j}
    {W V : PointSpace k K} (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W) {T : IdealSheaf k K} {r₀ : ℕ} (hT : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F V T)
    (hTπ : ∀ R ∈ V, ∀ t, T R = spanIn R {t} → pullback F.X F.π R = spanIn R {t ^ r₀})
    {P : UntiltPoint Vp k K tt} (hlt : untiltIdealNorm F.X F.π P < 1) {R : Subalgebra k K} (hR : R ∈ V) (hc : IsCenter P R) :
    untiltIdealNorm V T P < 1 := by
  obtain ⟨m, hm, hTR⟩ := hT.2.2 R hR
  have hmR : m ∈ R := hm.1
  have hVv : IsNormalVariety V := hV.openVar K V W (hM.var hW).1 hVW ⟨R, hR⟩
  set w := UntiltPointSubalgebra.toLocalSeminorm hC P
  have e1 : idealNorm V T w = w.v m := by
    obtain ⟨⟨g, hg, e⟩, -⟩ := hP.norm (W := V) (J := T) (w := w) (T := {m}) hVv hR hc (Set.finite_singleton m)
      (Set.singleton_nonempty m) (Set.singleton_subset_iff.mpr hmR) hTR
    rw [Set.mem_singleton_iff.mp hg] at e
    exact e
  have e2 : idealNorm V (pullback F.X F.π) w = w.v (m ^ r₀) := by
    obtain ⟨⟨g, hg, e⟩, -⟩ := hP.norm (W := V) (J := pullback F.X F.π) (w := w) (T := {m ^ r₀}) hVv hR hc
      (Set.finite_singleton _) (Set.singleton_nonempty _) (Set.singleton_subset_iff.mpr (pow_mem hmR r₀))
      (hTπ R hR m hTR)
    rw [Set.mem_singleton_iff.mp hg] at e
    exact e
  have hOv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V F.X := fun R' hR' => (hM.var hW).2.2.1.1 R' (hVW.1 hR')
  have e3 : idealNorm V (pullback F.X F.π) w = idealNorm F.X F.π w := hP.norm_pull F.var hVv hOv F.idl ⟨R, hR, hc⟩
  have hmw : m ∈ w.R := hc.1 hmR
  have e4 : w.v m ^ r₀ < 1 := by
    rw [← toFun_pow w hmw, ← e2, e3]
    exact hlt
  have : w.v m < 1 := lt_of_not_ge fun h => absurd (one_le_pow₀ h) (not_le.2 e4)
  have e5 : untiltIdealNorm V T P = idealNorm V T w := rfl
  rw [e5, e1]
  exact this

end
end BoundaryComponentGluing
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
