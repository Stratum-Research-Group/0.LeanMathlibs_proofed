import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.FiniteFamilies
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.FrobeniusPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.IntegralClosureSuprema
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.TiltBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.TiltDimension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.TiltMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.ValuationComparison
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistenceOfTiltIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.TransferToCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsFromCharts
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.admissibleConstantsExist_of_tilts (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) (hTI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TiltIdealOnEveryStrictChart.{u} p)
    (hBall : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerNormsConstantOnBalls.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.AdmissibleConstantsExist.{u} p := by
  classical
  have hIcl := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.integralClosurePowNormExists (p := p)
  have hTE := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.tilt_ideal_exists p
  have hR0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.rootIndexGeTwoOnBoundary (p := p)
  have hPU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.integralClosurePowOnChartExists (p := p)
  have hTB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.tiltNormConstantOnBalls (p := p)
  intro s T hT X J hJ
  let Z : Set X.V := (X.π.support : Set X.V)
  have hch : ∀ z : Z, ∃ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ),
      χ.IsStrictWithColours X L γ ∧ IsOpenImmersion χ.c ∧ (z : X.V) ∈ Set.range χ.c.base := fun z => by
    obtain ⟨χ, L, γ, h1, h2, h3, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p hS s X ⊤ z trivial z.2
    exact ⟨χ, L, γ, h1, h2, h3⟩
  choose χ L γ hL hoi hzr using hch
  let tb : ∀ z : Z, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p (χ z).S := fun z => Classical.choice (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.tilt_nonempty p X (χ z) (L z) (γ z) (hL z))
  have hD0 := fun z : Z => hTE s X J hJ (χ z) (L z) (γ z) (hL z) (tb z)
  choose Dz hDz Jb0 hJb0 using hD0
  have : QuasiCompact X.str := X.crs.2.2.1
  have : CompactSpace X.V := QuasiCompact.compactSpace_of_compactSpace X.str
  obtain ⟨t, ht⟩ := (X.π.support.isClosed.isCompact).elim_finite_subcover
    (fun z : Z => Set.range (χ z).c.base)
    (fun z => by have := hoi z; exact (χ z).c.isOpenEmbedding.isOpen_range)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzr ⟨z, hz⟩⟩)
  have hcov : ∀ z' ∈ Z, ∃ z ∈ t, z' ∈ Set.range (χ z).c.base := fun z' hz' => by
    have := ht hz'
    simp only [Set.mem_iUnion] at this
    obtain ⟨z, hz, h⟩ := this
    exact ⟨z, hz, h⟩
  let D : ℕ := ∏ z ∈ t, Dz z
  have hDpos : 0 < D := Finset.prod_pos fun z _ => hDz z
  have hJb1 : ∀ z ∈ t, ∃ Jb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J D (χ z) (L z) (tb z) Jb := by
    intro z hz
    obtain ⟨Jb', h1, h2, h3⟩ := hIcl _ (Jb0 z) (∏ w ∈ t.erase z, Dz w) (Finset.prod_pos fun w _ => hDz w)
    refine ⟨Jb', h1, h2.trans (hJb0 z).2.1, fun O _ _ _ Vp hac hsf j τb hj hc => ?_⟩
    rw [h3, (hJb0 z).2.2 O Vp hac hsf j τb hj hc, ← pow_mul, Finset.mul_prod_erase t Dz hz]
  have hTI' := hTI s X J D hJ (by
    intro z' hz'
    obtain ⟨z, hz, h⟩ := hcov z' hz'
    obtain ⟨Jb, hJb⟩ := hJb1 z hz
    exact ⟨χ z, L z, γ z, hL z, hoi z, h, tb z, Jb, hJb⟩)
  have hJ2 := fun z : Z => hTI' (χ z) (L z) (γ z) (hL z) (tb z)
  choose Jb hJbT hJbS using hJ2
  have hN := fun z : Z => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.exists_topologicalKrullDim_tilt_le (χ z).S (hL z).2.2.1 (tb z)
  choose Nz hNz using hN
  let m : ℕ := t.sup Nz
  have hdim : ∀ z ∈ t, topologicalKrullDim (tb z).Vb.X ≤ (m : WithBot ℕ∞) := fun z hz =>
    (hNz z).trans (by exact_mod_cast Finset.le_sup (f := Nz) hz)
  have hF := fun z : Z => hT.1 (tb z).Vb ((tb z).colour (χ z).C (L z)) (Jb z) (hJbS z)
  choose G hG hGi using hF
  have hbd := fun z : Z => ((hGi z m).2.2.2.2.2.2.2.1).bddAbove
  choose bz hbz using hbd
  let s' : ℕ := t.sup bz + 1
  obtain ⟨A, hA⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.blowupCentersFamilyExist p s T hT (↥t) (fun k => (χ k.1).S) (fun k => (χ k.1).n) (fun k => (χ k.1).C)
    (fun k => L k.1) (fun k => tb k.1) (fun k => Jb k.1) (fun k m' => ((hL k.1).2.2.2.2.2.2.2 m').1)
    (fun k => hJbS k.1) m (fun k => hdim k.1 k.2)
  choose Kb e he hKs hKn hKv using hA
  have hKi := fun k : ↥t => hIcl _ (Kb k) 1 one_pos
  choose Kbi hKbi hKbis hKbin using hKi
  have hTU : ∀ k : ↥t, ∃ d : ℕ, 0 < d ∧ ∃ KC : (Spec (CommRingCat.of ((χ k.1).S ⧸ Ideal.span {(χ k.1).C.equation p}))).IdealSheafData,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf KC ∧
      (KC.support : Set (Spec (CommRingCat.of ((χ k.1).S ⧸ Ideal.span {(χ k.1).C.equation p})))) ⊆
        ((X.π.comap (χ k.1).c).support : Set (Spec (CommRingCat.of ((χ k.1).S ⧸ Ideal.span {(χ k.1).C.equation p})))) ∧
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
        ∀ (j : (χ k.1).S →+* WittVector p O) (τb : ((χ k.1).S ⧸ Ideal.span {((p : ℕ) : (χ k.1).S)}) →+* O),
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp (χ k.1) j → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp (χ k.1).C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp (χ k.1).asChartOfDomain j KC = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ((tb k.1).point τb) (Kbi k) ^ d := by
    intro k
    have hr : 2 ≤ X.r0 := hR0 s X k.1 k.1.2
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.transfer_tilt_ideal_to_chart p s X (χ k.1) (L k.1) (γ k.1) (hL k.1) (tb k.1) (Kbi k) (hKbi k) ((hKbis k).trans (hKs k)) ?_
    intro O _ _ _ Vp hac hsf τb τb' h1 h2 hsc hd
    rw [hKbin k, hKbin k, hKv k O Vp hac hsf τb h1, hKv k O Vp hac hsf τb' h2]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    have hlt : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist Vp (χ k.1).C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') : ℝ) <
        Vp.v (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) ((χ k.1).C.coord l) ^ γ k.1 l) :=
      lt_of_le_of_lt hd (by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuation_lt_of_isStrict X (χ k.1) (L k.1) (γ k.1) (hL k.1) hr Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) h1)
    exact hBall s T hT (χ k.1).n (χ k.1).S (χ k.1).C (hL k.1).1 (γ k.1) (hL k.1).2.2.2.2.2.2.1 (tb k.1) (L k.1)
      (fun m' => ((hL k.1).2.2.2.2.2.2.2 m').1) (Jb k.1) (hJbS k.1) (hJbT k.1).1 (hJbT k.1).2.1
      (hTB s X J hJ D (χ k.1) (L k.1) (γ k.1) (hL k.1) (tb k.1) (Jb k.1) (hJbT k.1))
      O Vp hac hsf τb τb' h1 h2 hsc hlt i
  choose d hd KC hKCi hKCs hKCv using hTU
  let D' : ℕ := ∏ k : ↥t, e k * d k
  have hD'pos : 0 < D' := Finset.prod_pos fun k _ => Nat.mul_pos (he k) (hd k)
  have hKC' : ∀ k : ↥t, ∃ KC' : (Spec (CommRingCat.of ((χ k.1).S ⧸ Ideal.span {(χ k.1).C.equation p}))).IdealSheafData,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf KC' ∧
      (KC'.support : Set (Spec (CommRingCat.of ((χ k.1).S ⧸ Ideal.span {(χ k.1).C.equation p})))) ⊆
        ((X.π.comap (χ k.1).c).support : Set (Spec (CommRingCat.of ((χ k.1).S ⧸ Ideal.span {(χ k.1).C.equation p})))) ∧
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
        ∀ (j : (χ k.1).S →+* WittVector p O) (τb : ((χ k.1).S ⧸ Ideal.span {((p : ℕ) : (χ k.1).S)}) →+* O),
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp (χ k.1) j → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp (χ k.1).C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp (χ k.1).asChartOfDomain j KC' =
            (∏ i : Fin m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T (tb k.1).Vb ((tb k.1).colour (χ k.1).C (L k.1)) (Jb k.1)) i ((tb k.1).point τb) ^ A i)
              ^ D' := by
    intro k
    obtain ⟨KC', h1, h2, h3⟩ := hPU s X (χ k.1) (KC k) (hKCi k) (hKCs k)
      (∏ k' ∈ Finset.univ.erase k, e k' * d k') (Finset.prod_pos fun k' _ => Nat.mul_pos (he k') (hd k'))
    refine ⟨KC', h1, h2, ?_⟩
    intro O _ _ _ Vp hac hsf j τb hj hc
    rw [h3 O Vp hac hsf j hj, hKCv k O Vp hac hsf j τb hj hc, hKbin k, pow_one, hKv k O Vp hac hsf τb hc.1, ← pow_mul, ← pow_mul]
    congr 1
    rw [← mul_assoc]
    exact Finset.mul_prod_erase Finset.univ (fun k' => e k' * d k') (Finset.mem_univ k)
  choose KC' hKC'i hKC's hKC'v using hKC'
  refine ⟨{ D := D, m := m, A := A, D' := D', s' := s' }, hDpos, hD'pos, fun z' hz' => ?_⟩
  obtain ⟨z, hz, hzr'⟩ := hcov z' hz'
  have hgood := (hGi z m).2.2.2.2.2.2.2.2 (hdim z hz)
  refine ⟨χ z, L z, γ z, hL z, hoi z, hzr', tb z, Jb z, hJbT z, hJbS z, hgood.1, hgood.2, ?_,
    ⟨Kb ⟨z, hz⟩, e ⟨z, hz⟩, he ⟨z, hz⟩, hKs ⟨z, hz⟩, hKn ⟨z, hz⟩, ?_⟩, KC' ⟨z, hz⟩, hKC'i ⟨z, hz⟩,
    hKC's ⟨z, hz⟩, ?_⟩
  · intro m' hm'
    refine Set.not_nonempty_iff_eq_empty.mp fun hne => ?_
    have h1 := hbz z hne
    have h2 := Finset.le_sup (f := bz) hz
    change t.sup bz + 1 ≤ m' at hm'
    omega
  · intro O _ _ _ Vp hac hsf τb h
    exact hKv ⟨z, hz⟩ O Vp hac hsf τb h
  · intro O _ _ _ Vp hac hsf j τb hj hc
    exact hKC'v ⟨z, hz⟩ O Vp hac hsf j τb hj hc

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsFromCharts
