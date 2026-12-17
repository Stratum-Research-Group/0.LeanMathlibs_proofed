import Desingularization.SemistableReduction.LocalDominatingModels.ExtensionByVariable
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.PatchingFamily
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open Desingularization.Patching (Variable)
namespace Desingularization.SemistableReduction.Cubes.LogNorm
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

variable (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k)
include L Fm C

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus_extensionByVariable (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim k) (m : ℕ) (hc : (Y.A ∅).CodimLE m) (hl : ∀ S, (Y.A S).ExistsIdealSeeingOfLowerCodim m) :
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).ExtensionByVariable := by
  intro S t W K₀ hK hR
  obtain ⟨N, α, α₁, hN, h1, h2, h3, H⟩ := h4 (Y.A S) m (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.codim_frame_of_codim_frame_empty Fm Y S hc) (hl S) t.1 W.1
    ((fun u : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A S) => u.1) '' K₀) t.2 W.2 (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by rintro _ ⟨u, hu, rfl⟩; exact ⟨hK hu, hR u hu⟩)
  set v : Desingularization.Patching.Variable := Sum.inr (S.sup (fun x : Desingularization.Patching.Variable => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) + 1, N - 1) with hv
  have hvS : v ∉ S := inr_sup_add_one_not_mem S N
  letI := uniqueSdiff (Finset.mem_insert_self v S) hvS (fun x hx => (Finset.mem_insert.1 hx).elim Or.inr Or.inl)
  have hbd : varExponent v = N := by rw [hv]; show N - 1 + 1 = N; omega
  have hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube (Y.A S) (Y.A (insert v S)) (Y.i (Finset.subset_insert v S))
      (fun a : ↥(insert v S \ S) => Y.μ a.1 (Finset.mem_sdiff.1 a.2).1) (fun _ => N) := by
    have e : (fun a : ↥(insert v S \ S) => varExponent a.1) = fun _ => N := funext fun a => by
      rw [Subsingleton.elim a default]; exact hbd
    rw [← e]; exact Y.cube _
  obtain ⟨X, hX, HX⟩ := H (Y.A (insert v S)) (Y.i (Finset.subset_insert v S)) ↥(insert v S \ S) _ hcube
  refine ⟨v, α, α₁, ⟨X, hX⟩, hvS, ?_, h2, h3, fun u => ?_⟩
  · rw [← cast_natBound_eq_bound v, hbd]; exact h1
  have R := HX u.1 u.2 _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isRestriction_restrictPoint Fm Y (Finset.subset_insert v S) u)
  have el : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).lg ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).mu v (Finset.mem_insert_self v S)) u =
      Real.log (u.1.v (Y.μ v (Finset.mem_insert_self v S))) := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_muQIdeal L Fm C Y v _ u
  refine ⟨fun hz hα => R.1 ⟨_, hz, rfl⟩ (el ▸ hα), fun hz hα => R.2.1 hz (el ▸ hα),
    fun hz hα hα₁ => R.2.2 ⟨_, hz, rfl⟩ (el ▸ hα) (el ▸ hα₁)⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.liesOverClass_of_base_mem_valueClass {S : Finset Desingularization.Patching.Variable} (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A ∅)) (z : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A S))
    (hz : Desingularization.Patching.PointwiseModelSystem.base (G := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y) z ∈ Desingularization.Patching.PointwiseModelSystem.valueClass (G := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y) w) : Y.LiesOverClass w.1 z.1 := by
  refine ⟨z.2, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y (Finset.empty_subset S) z).1, ⟨(_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y (Finset.empty_subset S) z).2, fun J hJ => ?_⟩,
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isRestriction_restrictPoint Fm Y _ z⟩
  have e : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (⟨(J, 1), hJ, one_pos⟩ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.A ∅)) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y (Finset.empty_subset S) z) =
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm (⟨(J, 1), hJ, one_pos⟩ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.StableQIdeal (Y.A ∅)) w := hz ⟨(J, 1), hJ, one_pos⟩
  unfold _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm at e
  simp only [Nat.cast_one, div_one] at e
  exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_eq_of_log_eq L hJ.1 hJ.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y (Finset.empty_subset S) z).2.1 w.2.1 e

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.base_mem_valueClass_of_liesOverClass {S : Finset Desingularization.Patching.Variable} (w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A ∅)) (z : (Y.A S).Point) (hz : Y.LiesOverClass w.1 z) :
    Desingularization.Patching.PointwiseModelSystem.base (G := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk z hz.1) ∈ Desingularization.Patching.PointwiseModelSystem.valueClass (G := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y) w := by
  obtain ⟨hzL, w', ⟨hw'L, hw'⟩, hr⟩ := hz
  have e : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y (Finset.empty_subset S) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk z hzL) = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk w' hw'L := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint_eq_of_isRestriction Fm Y _ _ hr
  intro J
  show _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm J (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y (Finset.empty_subset S) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk z hzL)) = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm J w
  rw [e]
  show Real.log ((Y.A ∅).idealNorm J.1.1 w') / _ = Real.log ((Y.A ∅).idealNorm J.1.1 w.1) / _
  rw [hw' J.1.1 J.2.1]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus_localCubeCondition (n : ℕ) (h7 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalRadiusModelUpToDim k n) (hn : (Y.A ∅).effectiveDim ≤ n) : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).LocalCubeCondition := by
  intro i w Ξ J₀ Q B hQ hQn hQr hΞ
  have el : ∀ {S : Finset Desingularization.Patching.Variable} (v : Desingularization.Patching.Variable) (hv : v ∈ S) (z : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A S)),
      Y.logNormCoord v hv z.1 = (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).lg ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus L Fm C Y).mu v hv) z := fun v hv z =>
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.logNorm_muQIdeal L Fm C Y v hv z).symm
  obtain ⟨U, c, W, hW, hc, HW⟩ := h7 Y hn i w.1 Ξ.1 J₀.1.1 Q B w.2 Ξ.2 J₀.2.1 hQ hQn hQr (fun z hz hzQ => by
    have := hΞ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk z hz.1) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.base_mem_valueClass_of_liesOverClass L Fm C Y w z hz) (by
      convert hzQ using 1; funext v; exact (el v.1 v.2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint.mk z hz.1)).symm)
    exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.hasNeighborhoodOnLink_of_mem_interior _ _ (fun y hy => hy) _ this)
  refine ⟨U, c, ⟨W, hW⟩, hc, fun z hz hcu hbox => ?_⟩
  have R := HW z.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.liesOverClass_of_base_mem_valueClass L Fm C Y w z hz) (fun u hu => (el _ _ z).trans (hcu u hu))
    (fun l hl => ⟨(hbox l hl).1.trans_eq (el _ _ z).symm, (el _ _ z).trans_le (hbox l hl).2⟩)
  refine ⟨R.1, fun hq => R.2 ?_⟩
  convert hq using 1
  funext v
  exact el v.1 _ z

end Desingularization.SemistableReduction.Cubes.LogNorm
