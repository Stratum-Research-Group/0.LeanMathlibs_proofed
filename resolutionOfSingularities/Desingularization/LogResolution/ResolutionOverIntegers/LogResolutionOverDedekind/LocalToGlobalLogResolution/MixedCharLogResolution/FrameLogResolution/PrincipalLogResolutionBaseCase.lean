import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormSphereGermGluing
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrobeniusFiniteResolutionHypotheses.PowerSeriesBaseBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
universe u
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalLogResolutionSaturation

theorem log_sub_log_le_iff_le_exp_mul {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ c ↔ x ≤ Real.exp c * y := by
  rw [sub_le_iff_le_add, show c + Real.log y = Real.log (Real.exp c * y) by
    rw [Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp],
    Real.log_le_log_iff hx (by positivity)]

open Desingularization.LogResolution.Patching Desingularization.Patching Desingularization.Patching.UniformizationData in
theorem exists_model_sublevel_subset_equivLocus (G : Desingularization.Patching.UniformizationData.{u}) (hGl : G.CanGlue) (hJ : G.CanJoin 0 0) (hE : ExistsGluedGermStructure.{u}) (ψ : G.QFunction 0)
    (s₀ t : G.Str 0) (a' a : ℝ) (ha : a' < a)
    (hs : ∀ w ∈ Desingularization.Patching.UniformizationData.sublevel Set.univ ψ a, w ∈ G.See s₀ (G.one 0) ∧ w ∈ G.See s₀ ψ.num ∧ w ∈ G.See s₀ ψ.den)
    (ht : ∀ w, w ∈ G.See t (G.one 0) ∧ w ∈ G.See t ψ.num ∧ w ∈ G.See t ψ.den) :
    ∃ r : G.Str 0, Set.univ ⊆ G.See r (G.one 0) ∧ Desingularization.Patching.UniformizationData.sublevel Set.univ ψ a' ⊆ Desingularization.Patching.UniformizationData.equivLocus r s₀ := by
  have hSat : Desingularization.Patching.UniformizationData.IsSaturated (G := G) (i := 0) Set.univ := ⟨isCompact_univ, fun _ _ => Set.subset_univ _⟩
  have hWl : Desingularization.Patching.UniformizationData.HasWalls (G := G) Set.univ 0 := by
    refine ⟨Fin.elim0, Fin.elim0, fun l => l.elim0, ?_⟩
    haveI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, add_zero, Rat.smul_def, mul_one,
      Rat.cast_eq_zero] at hg
    exact hg
  obtain ⟨r, h1, h2⟩ := hE G hGl hJ Set.univ hSat hWl (G.one 0) ψ a' a s₀ t ha
    (fun w hw => by rw [G.see_mul, G.see_mul]; exact ⟨(hs w hw).1, (hs w hw).2.1, (hs w hw).2.2⟩)
    (fun w _ => by rw [G.see_mul, G.see_mul]; exact ⟨(ht w).1, (ht w).2.1, (ht w).2.2⟩)
  exact ⟨r, h1, h2⟩

set_option maxHeartbeats 1600000 in
theorem existsPrincipalLogResolutionExtendingOfPrincipal_zero (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (h1 : MonomiallyBoundedNearOfSncStructure.{u} p) (h2 : ExistsModelMonomiallyBoundedEverywhere.{u} p)
    (h3 : GermOfNormSphereGlueAndJoin.{u} p) (h4 : ExistsGluedGermStructure.{u}) (h5 : ExistsLogResolutionExtendingOfMonomiallyBounded.{u} p) : ExistsPrincipalLogResolutionExtendingOfPrincipal.{u} p 0 := by
  intro K _ _ _ F hF D hD hDS a b ha hb q q' hq0 hqq' Ws Vs hS hab l I hI hIV hprin
  obtain rfl : D = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
  letI : TopologicalSpace (NormSphere F) := NormSphere.topology F
  have hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R := fun R hR => (hprin R hR).2.2.1
  have hp : F.p = p := hF.1
  have hQP : IsQuasiProjective F.X := hF.2.1
  have hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F p.parameters := hF.2.2.1 rfl
  have hP : ValuativePointProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.valuativePointProperties p
  have hM : ModelProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p
  obtain ⟨s₀, hWs, O, hO, hCO, hOp⟩ := h1 K F hF a b ha hb _ Ws Vs hS hab
  obtain ⟨t, ht⟩ := h2 K F hF hπ a b ha hb
  have hX : NormSphereGermAxioms F := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FrobeniusFiniteReduction.normSphereGermAxioms_of_boundaryContainsParameters p F hp hsc hQP hπ
  obtain ⟨hGl, hJ⟩ := h3 K F hp hsc hQP hπ hX hP hM
  have hpos : ∀ (c : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), F.IsAdmissibleIdeal F.X c → ∀ w : NormSphere F, 0 < idealNorm F.X c w.1 := fun c hc w =>
    hM.pos (hM.self F).1 (NormSphereGermAxioms.isOpenSubspace_self F.var) hc.1 hc.2.2 w.2.1
  let A : RationalIdeal F := ⟨a, 1, ha, le_rfl⟩
  let B : RationalIdeal F := ⟨b, 1, hb, le_rfl⟩
  let ψ : (germOfNormSphere F hX hP hM).QFunction 0 := ⟨A, B⟩
  have hlev : ∀ (w : NormSphere F) (x : ℚ), Desingularization.Patching.UniformizationData.QFunction.logAbs ψ w ≤ -(x:ℝ) ↔
      w.1 ∈ sublevelSet F a b (Real.exp (-(x:ℝ))) := by
    intro w x
    show Real.log (idealNorm F.X a w.1) / ((1:ℕ):ℝ) - Real.log (idealNorm F.X b w.1) / ((1:ℕ):ℝ) ≤ _ ↔ _
    simp only [Nat.cast_one, div_one]
    rw [log_sub_log_le_iff_le_exp_mul (hpos a ha w) (hpos b hb w)]
    exact ⟨fun h => ⟨w.2, h⟩, fun h => h.2⟩
  have hsee : ∀ (s : StableModel F) (J : RationalIdeal F) (U : Set (NormSphere F)), IsOpen U → (∀ w ∈ U, IsMonomiallyBoundedAt s J.J w) →
      U ⊆ (germOfNormSphere F hX hP hM).See (i := 0) s J := fun s J U hU hs w hw => by
    rw [normSphereGerm_see_zero]; exact interior_maximal (fun w' hw' => hs w' hw') hU hw
  have hsG : ∀ w ∈ Desingularization.Patching.UniformizationData.sublevel (G := (germOfNormSphere F hX hP hM)) Set.univ ψ (-(q:ℝ)),
      w ∈ (germOfNormSphere F hX hP hM).See (i := 0) (s₀ : (germOfNormSphere F hX hP hM).Str 0) ((germOfNormSphere F hX hP hM).one 0) ∧ w ∈ (germOfNormSphere F hX hP hM).See (i := 0) (s₀ : (germOfNormSphere F hX hP hM).Str 0) ψ.num ∧
      w ∈ (germOfNormSphere F hX hP hM).See (i := 0) (s₀ : (germOfNormSphere F hX hP hM).Str 0) ψ.den := fun w hw => by
    have hwO : w ∈ O := hCO w ((hlev w q).1 hw.2)
    exact ⟨hsee s₀ ((germOfNormSphere F hX hP hM).one 0) O hO (fun w h => (hOp w h).2.1) hwO,
      hsee s₀ A O hO (fun w h => (hOp w h).2.2.1) hwO, hsee s₀ B O hO (fun w h => (hOp w h).2.2.2) hwO⟩
  have htG : ∀ w, w ∈ (germOfNormSphere F hX hP hM).See (i := 0) (t : (germOfNormSphere F hX hP hM).Str 0) ((germOfNormSphere F hX hP hM).one 0) ∧ w ∈ (germOfNormSphere F hX hP hM).See (i := 0) (t : (germOfNormSphere F hX hP hM).Str 0) ψ.num ∧
      w ∈ (germOfNormSphere F hX hP hM).See (i := 0) (t : (germOfNormSphere F hX hP hM).Str 0) ψ.den := fun w =>
    ⟨hsee t ((germOfNormSphere F hX hP hM).one 0) _ isOpen_univ (fun w _ => (ht w).1) (Set.mem_univ w),
      hsee t A _ isOpen_univ (fun w _ => (ht w).2.1) (Set.mem_univ w),
      hsee t B _ isOpen_univ (fun w _ => (ht w).2.2) (Set.mem_univ w)⟩
  obtain ⟨r, hr1, hr2⟩ := exists_model_sublevel_subset_equivLocus (germOfNormSphere F hX hP hM) hGl hJ h4 ψ (s₀ : (germOfNormSphere F hX hP hM).Str 0) (t : (germOfNormSphere F hX hP hM).Str 0) (-(q':ℝ)) (-(q:ℝ))
    (neg_lt_neg (by exact_mod_cast hqq')) hsG htG
  refine h5 K F hF hπ l I hI (fun i R hR => (hprin R hR).2.2.2 i) s₀ r Vs _ (hWs ▸ hS.2.1) hS.2.2.1 hS.2.2.2.1
    (fun w => by have h := interior_subset (show w ∈ interior {w | IsMonomiallyBoundedAt r unitIdeal w} from hr1 (Set.mem_univ w)); exact h)
    (fun w hw => hw.1) ?_
  refine ⟨O ∩ (interior {w | IsMonomiallyBoundedAt r s₀.1 w} ∩ interior {w | IsMonomiallyBoundedAt s₀ r.1 w}),
    hO.inter (isOpen_interior.inter isOpen_interior), fun w hw => ⟨hCO w ⟨hw.1, ?_⟩, ?_⟩, ?_⟩
  · have hb0 := (hpos b hb w).le
    have : Real.exp (-(q':ℝ)) ≤ Real.exp (-(q:ℝ)) :=
      Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast hqq'.le))
    exact hw.2.trans (mul_le_mul_of_nonneg_right this hb0)
  · exact (show w ∈ interior {w | IsMonomiallyBoundedAt r s₀.1 w} ∩ interior {w | IsMonomiallyBoundedAt s₀ r.1 w} from
      hr2 ⟨Set.mem_univ w, (hlev w q').2 hw⟩)
  · intro w hw
    have h1 := interior_subset hw.2.1
    have h2 := interior_subset hw.2.2
    exact ⟨(hOp w hw.1).1, h1, h2⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalLogResolutionSaturation
