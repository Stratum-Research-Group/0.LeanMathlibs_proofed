import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.GluedPointsCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
theorem inr_sup_add_one_notMem (S : Finset Variable) (N : ℕ) :
    (Sum.inr (S.sup (fun x : Variable => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) + 1, N - 1) : Variable) ∉ S := by
  intro hv
  have : S.sup (fun x : Variable => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) + 1 ≤
      S.sup (fun x : Variable => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) :=
    Finset.le_sup (f := fun x : Variable => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) hv
  omega

variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (Y : CubeSystem k)
include L Fm C

theorem toPointwiseCalculus_interpolationAlongAdjoinedVariable (h4 : SliceConditionOfLowerCodim k) (m : ℕ) (hc : (Y.A ∅).HasCodimLE m) (hl : ∀ S, (Y.A S).ResolvedInLowerCodim m) :
    (toPointwiseCalculus L Fm C Y).InterpolationAlongAdjoinedVariable := by
  intro S t W K₀ hK hR
  obtain ⟨N, α, α₁, hN, h1, h2, h3, H⟩ := h4 (Y.A S) m (codim_frame_of_codim_frame_empty Fm Y S hc) (hl S) t.1 W.1
    ((fun u : NormalizedTube (Y.A S) => u.1) '' K₀) t.2 W.2 (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by rintro _ ⟨u, hu, rfl⟩; exact ⟨hK hu, hR u hu⟩)
  set v : Variable := Sum.inr (S.sup (fun x : Variable => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) + 1, N - 1) with hv
  have hvS : v ∉ S := inr_sup_add_one_notMem S N
  letI := uniqueSdiffOfSingleVar (Finset.mem_insert_self v S) hvS (fun x hx => (Finset.mem_insert.1 hx).elim Or.inr Or.inl)
  have hbd : variableExponent v = N := by rw [hv]; show N - 1 + 1 = N; omega
  have hcube : IsCube (Y.A S) (Y.A (insert v S)) (Y.i (Finset.subset_insert v S))
      (fun a : ↥(insert v S \ S) => Y.μ a.1 (Finset.mem_sdiff.1 a.2).1) (fun _ => N) := by
    have e : (fun a : ↥(insert v S \ S) => variableExponent a.1) = fun _ => N := funext fun a => by
      rw [Subsingleton.elim a default]; exact hbd
    rw [← e]; exact Y.cube _
  obtain ⟨X, hX, HX⟩ := H (Y.A (insert v S)) (Y.i (Finset.subset_insert v S)) ↥(insert v S \ S) _ hcube
  refine ⟨v, α, α₁, ⟨X, hX⟩, hvS, ?_, h2, h3, fun u => ?_⟩
  · rw [← natCast_bound_eq v, hbd]; exact h1
  have R := HX u.1 u.2 _ (isRestriction_restrictPoint Fm Y (Finset.subset_insert v S) u)
  have el : (toPointwiseCalculus L Fm C Y).lg ((toPointwiseCalculus L Fm C Y).mu v (Finset.mem_insert_self v S)) u =
      Real.log (u.1.v (Y.μ v (Finset.mem_insert_self v S))) := logNorm_variableRationalIdeal L Fm C Y v _ u
  refine ⟨fun hz hα => R.1 ⟨_, hz, rfl⟩ (el ▸ hα), fun hz hα => R.2.1 hz (el ▸ hα),
    fun hz hα hα₁ => R.2.2 ⟨_, hz, rfl⟩ (el ▸ hα) (el ▸ hα₁)⟩

theorem isOverClosure_of_base_mem_closure {S : Finset Variable} (w : NormalizedTube (Y.A ∅)) (z : NormalizedTube (Y.A S))
    (hz : CubeVariables.PointwiseTower.base (G := toPointwiseCalculus L Fm C Y) z ∈ CubeVariables.PointwiseTower.sameValueSet (G := toPointwiseCalculus L Fm C Y) w) : Y.LiesOverClass w.1 z.1 := by
  refine ⟨z.2, (restrictPoint Fm Y (Finset.empty_subset S) z).1, ⟨(restrictPoint Fm Y (Finset.empty_subset S) z).2, fun J hJ => ?_⟩,
    isRestriction_restrictPoint Fm Y _ z⟩
  have e : logNorm (⟨(J, 1), hJ, one_pos⟩ : StableRationalIdeal (Y.A ∅)) (restrictPoint Fm Y (Finset.empty_subset S) z) =
      logNorm (⟨(J, 1), hJ, one_pos⟩ : StableRationalIdeal (Y.A ∅)) w := hz ⟨(J, 1), hJ, one_pos⟩
  unfold logNorm at e
  simp only [Nat.cast_one, div_one] at e
  exact idealNorm_eq_of_log_eq L hJ.1 hJ.1 (restrictPoint Fm Y (Finset.empty_subset S) z).2.1 w.2.1 e

theorem base_mem_closure_of_isOverClosure {S : Finset Variable} (w : NormalizedTube (Y.A ∅)) (z : (Y.A S).Point) (hz : Y.LiesOverClass w.1 z) :
    CubeVariables.PointwiseTower.base (G := toPointwiseCalculus L Fm C Y) (NormalizedTube.mk z hz.1) ∈ CubeVariables.PointwiseTower.sameValueSet (G := toPointwiseCalculus L Fm C Y) w := by
  obtain ⟨hzL, w', ⟨hw'L, hw'⟩, hr⟩ := hz
  have e : restrictPoint Fm Y (Finset.empty_subset S) (NormalizedTube.mk z hzL) = NormalizedTube.mk w' hw'L := restrictPoint_eq_of_isRestriction Fm Y _ _ hr
  intro J
  show logNorm J (restrictPoint Fm Y (Finset.empty_subset S) (NormalizedTube.mk z hzL)) = logNorm J w
  rw [e]
  show Real.log ((Y.A ∅).idealNorm J.1.1 w') / _ = Real.log ((Y.A ∅).idealNorm J.1.1 w.1) / _
  rw [hw' J.1.1 J.2.1]

theorem toPointwiseCalculus_localCubeCharts (n : ℕ) (h7 : HasLocalCubeCoveringOfDimLE k n) (hn : (Y.A ∅).effectiveDim ≤ n) (hA : (Y.A ∅).IsAdmissible) : (toPointwiseCalculus L Fm C Y).LocalCubeCharts := by
  intro i w Ξ J₀ Q B hQ hQn hQr hΞ
  have el : ∀ {S : Finset Variable} (v : Variable) (hv : v ∈ S) (z : NormalizedTube (Y.A S)),
      Y.logCoord v hv z.1 = (toPointwiseCalculus L Fm C Y).lg ((toPointwiseCalculus L Fm C Y).mu v hv) z := fun v hv z =>
    (logNorm_variableRationalIdeal L Fm C Y v hv z).symm
  obtain ⟨U, c, W, hW, hc, HW⟩ := h7 Y hn hA i w.1 Ξ.1 J₀.1.1 Q B w.2 Ξ.2 J₀.2.1 hQ hQn hQr (fun z hz hzQ => by
    have := hΞ (NormalizedTube.mk z hz.1) (base_mem_closure_of_isOverClosure L Fm C Y w z hz) (by
      convert hzQ using 1; funext v; exact (el v.1 v.2 (NormalizedTube.mk z hz.1)).symm)
    exact near_of_mem_interior _ _ (fun y hy => hy) _ this)
  refine ⟨U, c, ⟨W, hW⟩, hc, fun z hz hcu hbox => ?_⟩
  have R := HW z.1 (isOverClosure_of_base_mem_closure L Fm C Y w z hz) (fun u hu => (el _ _ z).trans (hcu u hu))
    (fun l hl => ⟨(hbox l hl).1.trans_eq (el _ _ z).symm, (el _ _ z).trans_le (hbox l hl).2⟩)
  refine ⟨R.1, fun hq => R.2 ?_⟩
  convert hq using 1
  funext v
  exact el v.1 _ z

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
