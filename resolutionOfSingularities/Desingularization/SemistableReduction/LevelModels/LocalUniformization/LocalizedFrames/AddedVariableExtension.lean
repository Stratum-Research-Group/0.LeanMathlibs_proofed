import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.ModelSystemCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex)
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
theorem inr_sup_add_one_notMem (S : Finset VariableIndex) (N : ℕ) :
    (Sum.inr (S.sup (fun x : VariableIndex => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) + 1, N - 1) : VariableIndex) ∉ S := by
  intro hv
  have : S.sup (fun x : VariableIndex => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) + 1 ≤
      S.sup (fun x : VariableIndex => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) :=
    Finset.le_sup (f := fun x : VariableIndex => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) hv
  omega

variable (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (Y : CubeSystem vk)
include L Fm C

theorem toPointwiseModelSystem_existsExtensionToAddedVariable (h4 : ExistsCubeModelOfBallRadiusOfCodim vk) (m : ℕ) (hc : (Y.A ∅).CodimLE m) (hl : ∀ S, (Y.A S).ExtendsEquivalenceBelowCodim m) :
    (toPointwiseModelSystem L Fm C Y).ExistsExtensionToAddedVariable := by
  intro S t W K₀ hK hR
  obtain ⟨N, α, α₁, hN, h1, h2, h3, H⟩ := h4 (Y.A S) m (frame_codim_of_codim_empty Fm Y S hc) (hl S) t.1 W.1
    ((fun u : NormalizedTubeSpace (Y.A S) => u.1) '' K₀) t.2 W.2 (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by rintro _ ⟨u, hu, rfl⟩; exact ⟨hK hu, hR u hu⟩)
  set v : VariableIndex := Sum.inr (S.sup (fun x : VariableIndex => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) + 1, N - 1) with hv
  have hvS : v ∉ S := inr_sup_add_one_notMem S N
  letI := uniqueSdiffOfOneVariable (Finset.mem_insert_self v S) hvS (fun x hx => (Finset.mem_insert.1 hx).elim Or.inr Or.inl)
  have hbd : variableBoundExponent v = N := by rw [hv]; show N - 1 + 1 = N; omega
  have hcube : IsCube (Y.A S) (Y.A (insert v S)) (Y.i (Finset.subset_insert v S))
      (fun a : ↥(insert v S \ S) => Y.μ a.1 (Finset.mem_sdiff.1 a.2).1) (fun _ => N) := by
    have e : (fun a : ↥(insert v S \ S) => variableBoundExponent a.1) = fun _ => N := funext fun a => by
      rw [Subsingleton.elim a default]; exact hbd
    rw [← e]; exact Y.cube _
  obtain ⟨X, hX, HX⟩ := H (Y.A (insert v S)) (Y.i (Finset.subset_insert v S)) ↥(insert v S \ S) _ hcube
  refine ⟨v, α, α₁, ⟨X, hX⟩, hvS, ?_, h2, h3, fun u => ?_⟩
  · rw [← natCast_bound_eq v, hbd]; exact h1
  have R := HX u.1 u.2 _ (isRestriction_restrictPoint Fm Y (Finset.subset_insert v S) u)
  have el : (toPointwiseModelSystem L Fm C Y).lg ((toPointwiseModelSystem L Fm C Y).mu v (Finset.mem_insert_self v S)) u =
      Real.log (u.1.v (Y.μ v (Finset.mem_insert_self v S))) := logNorm_variableRationalIdeal L Fm C Y v _ u
  refine ⟨fun hz hα => R.1 ⟨_, hz, rfl⟩ (el ▸ hα), fun hz hα => R.2.1 hz (el ▸ hα),
    fun hz hα hα₁ => R.2.2 ⟨_, hz, rfl⟩ (el ▸ hα) (el ▸ hα₁)⟩

theorem liesOverClass_of_toBase_mem_valueFiber {S : Finset VariableIndex} (w : NormalizedTubeSpace (Y.A ∅)) (z : NormalizedTubeSpace (Y.A S))
    (hz : ValuationSpaceFamilies.PointwiseModelSystem.toBase (G := toPointwiseModelSystem L Fm C Y) z ∈ ValuationSpaceFamilies.PointwiseModelSystem.valueFiber (G := toPointwiseModelSystem L Fm C Y) w) : Y.LiesOverClass w.1 z.1 := by
  refine ⟨z.2, (restrictPoint Fm Y (Finset.empty_subset S) z).1, ⟨(restrictPoint Fm Y (Finset.empty_subset S) z).2, fun J hJ => ?_⟩,
    isRestriction_restrictPoint Fm Y _ z⟩
  have e : logNorm (⟨(J, 1), hJ, one_pos⟩ : StableRationalIdeal (Y.A ∅)) (restrictPoint Fm Y (Finset.empty_subset S) z) =
      logNorm (⟨(J, 1), hJ, one_pos⟩ : StableRationalIdeal (Y.A ∅)) w := hz ⟨(J, 1), hJ, one_pos⟩
  unfold logNorm at e
  simp only [Nat.cast_one, div_one] at e
  exact idealNorm_eq_of_log_eq L hJ.1 hJ.1 (restrictPoint Fm Y (Finset.empty_subset S) z).2.1 w.2.1 e

theorem toBase_mem_valueFiber_of_liesOverClass {S : Finset VariableIndex} (w : NormalizedTubeSpace (Y.A ∅)) (z : (Y.A S).Point) (hz : Y.LiesOverClass w.1 z) :
    ValuationSpaceFamilies.PointwiseModelSystem.toBase (G := toPointwiseModelSystem L Fm C Y) (NormalizedTubeSpace.mk z hz.1) ∈ ValuationSpaceFamilies.PointwiseModelSystem.valueFiber (G := toPointwiseModelSystem L Fm C Y) w := by
  obtain ⟨hzL, w', ⟨hw'L, hw'⟩, hr⟩ := hz
  have e : restrictPoint Fm Y (Finset.empty_subset S) (NormalizedTubeSpace.mk z hzL) = NormalizedTubeSpace.mk w' hw'L := restrictPoint_eq_of_isRestriction Fm Y _ _ hr
  intro J
  show logNorm J (restrictPoint Fm Y (Finset.empty_subset S) (NormalizedTubeSpace.mk z hzL)) = logNorm J w
  rw [e]
  show Real.log ((Y.A ∅).idealNorm J.1.1 w') / _ = Real.log ((Y.A ∅).idealNorm J.1.1 w.1) / _
  rw [hw' J.1.1 J.2.1]

theorem toPointwiseModelSystem_locallyCoversCube (n : ℕ) (h7 : LocalCubeRefinementOfDimLe vk n) (hn : (Y.A ∅).degreeZeroTrdeg ≤ n) : (toPointwiseModelSystem L Fm C Y).LocallyCoversCube := by
  intro i w Ξ J₀ Q B hQ hQn hQr hΞ
  have el : ∀ {S : Finset VariableIndex} (v : VariableIndex) (hv : v ∈ S) (z : NormalizedTubeSpace (Y.A S)),
      Y.logCoordinate v hv z.1 = (toPointwiseModelSystem L Fm C Y).lg ((toPointwiseModelSystem L Fm C Y).mu v hv) z := fun v hv z =>
    (logNorm_variableRationalIdeal L Fm C Y v hv z).symm
  obtain ⟨U, c, W, hW, hc, HW⟩ := h7 Y hn i w.1 Ξ.1 J₀.1.1 Q B w.2 Ξ.2 J₀.2.1 hQ hQn hQr (fun z hz hzQ => by
    have := hΞ (NormalizedTubeSpace.mk z hz.1) (toBase_mem_valueFiber_of_liesOverClass L Fm C Y w z hz) (by
      convert hzQ using 1; funext v; exact (el v.1 v.2 (NormalizedTubeSpace.mk z hz.1)).symm)
    exact hasNormalizedTubeNeighborhood_of_mem_interior _ _ (fun y hy => hy) _ this)
  refine ⟨U, c, ⟨W, hW⟩, hc, fun z hz hcu hbox => ?_⟩
  have R := HW z.1 (liesOverClass_of_toBase_mem_valueFiber L Fm C Y w z hz) (fun u hu => (el _ _ z).trans (hcu u hu))
    (fun l hl => ⟨(hbox l hl).1.trans_eq (el _ _ z).symm, (el _ _ z).trans_le (hbox l hl).2⟩)
  refine ⟨R.1, fun hq => R.2 ?_⟩
  convert hq using 1
  funext v
  exact el v.1 _ z

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
