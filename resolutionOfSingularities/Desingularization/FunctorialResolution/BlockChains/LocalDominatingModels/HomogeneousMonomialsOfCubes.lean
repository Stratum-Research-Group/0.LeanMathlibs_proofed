import Desingularization.SemistableReduction.LocalDominatingModels.HomogeneousMonomialsOfCubes
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LaurentMonomialLocalization
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeLiftDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial.isLocalizationOfHomogeneousMonomials_of_cubeProperties (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (h : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (hCubeBlowupLiesOverBlowup : BallFamilies.CubeBlowupLiesOverBlowup k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial.IsLocalizationOfHomogeneousMonomials k := by
  intro A B i μ N hc s hs u hu w hw hg y' R' hy' hLogBlowupPoint
  classical
  have hB := L.base
  obtain ⟨y, hCy, hgood⟩ := hg
  have hdom : Desingularization.LogRegularModels.Dominates y' (y.map i) := by
    obtain ⟨-, -, -, -, -, -, hpts, -⟩ := h A B i Unit (fun _ => μ) (fun _ => N) hc
    obtain ⟨w₀, -, hr₀, -, -, hdm⟩ := hpts u hu
    rw [eq_of_isRestriction hr₀ hw] at hdm
    exact hdm s hs y y' hCy hy'
  have hQV : IsCubeVariables i (fun _ : Unit => μ) (fun _ => N) := ⟨hc.pos, hc.indep, hc.gen⟩
  have hy'mem : y' ∈ Desingularization.LogRegularModels.normalizedBlowup (cubeExtensionSpace i A.F.X A.F.π (fun _ : Unit => μ) (fun _ => N)) (pullAlong i A.F.X s) := by
    rw [← hc.X_eq]; exact hy'.1
  obtain ⟨y₀, hy₀, hdom₀, huniq, ⟨g, hgy, hg0, hπy, hspec⟩, hpull⟩ :=
    hCubeBlowupLiesOverBlowup i Unit (fun _ => μ) (fun _ => N) A.F hQV A.pp s hs y' hy'mem
  have hyy := huniq y hCy.1 hdom
  subst hyy
  let v : Fin 1 → B.K := fun _ => μ
  let Nf : Fin 1 → ℕ := fun _ => N
  have hv : AlgebraicIndependent i.fieldRange v :=
    hc.indep.comp (fun _ => ()) (fun a b _ => Subsingleton.elim a b)
  have hrange : Set.range v = Set.range (fun _ : Unit => μ) := by simp [v]
  have hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ := by rw [hrange]; exact hc.gen
  have hv0 : ∀ b, v b ≠ 0 := fun b => hv.ne_zero b
  have hspec' : y' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i y g v Nf) := by
    have : cubeChartOfGenerator i y g v Nf = cubeChartOfGenerator i y g (fun _ : Unit => μ) (fun _ => N) := by
      simp only [cubeChartOfGenerator, v, Nf, Set.range_const]
    rw [this]; exact hspec
  have hRpt : IsPoint y := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogBlowupPoint.isPoint_of_mem_normalizedBlowup L A.F.var hs.1 hCy.1
  obtain ⟨ch⟩ := nonempty_logChartData hB L.goodChart L.chartSat L.monoForm i v Nf hv hgen hv0 y (Desingularization.LogRegularModels.pullback A.F.X A.F.π) g hRpt
    hgy hg0 hπy hgood y' hspec' hdom
  let π₂ : Desingularization.LogRegularModels.IdealSheaf k B.K := fun S => Desingularization.LogRegularModels.spanIn S {i g}
  have hBπ : B.uniformizerIdeal y' = π₂ y' := by
    have h1 : Desingularization.LogRegularModels.pullback B.F.X B.F.π y' = Desingularization.LogRegularModels.pullback B.F.X (pullAlong i A.F.X A.F.π) y' := by
      unfold Desingularization.LogRegularModels.pullback
      congr 1
      ext f
      constructor
      · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [← hc.π_eq R hR]; exact hf⟩
      · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [hc.π_eq R hR]; exact hf⟩
    show Desingularization.LogRegularModels.pullback B.F.X B.F.π y' = _
    rw [h1, hc.X_eq, hpull A.F.π, hπy]
    show (Submodule.span y' (i '' Desingularization.LogRegularModels.spanIn y {g}) : Set B.K) = Submodule.span y' {i g}
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, rfl⟩ := (mem_spanIn_singleton (R := y)).1 hx
      rw [map_mul]
      exact (mem_spanIn_singleton (R := y')).2 ⟨i r, hdom.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩), rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨g, (mem_spanIn_singleton (R := y)).2 ⟨1, y.one_mem, by ring⟩, rfl⟩
  have higy' : i g ∈ y' := hdom.1 (Subalgebra.mem_map.2 ⟨g, hgy, rfl⟩)
  have hπy' : π₂ y' ⊆ y' := spanIn_subset y' (Set.singleton_subset_iff.2 higy')
  obtain ⟨Q'', hQQ'', hLoc, hQ''R⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial.exists_isLocalizationOf_adjoin_laurentMonomials L ch.hLC ch.hy' hπy' (isLogBlowupPoint_congr hBπ hLogBlowupPoint)
  obtain ⟨hdR', E, -, -, hsp⟩ := hLogBlowupPoint
  have hR'loc : BirationalAlgebra.IsLocalSubalgebra R' := (hB.spec_iff.1 hsp).1
  have hsub : B.uniformizerIdeal R' ⊆ Desingularization.LogRegularModels.spanIn R' {i g} := by
    show ((Submodule.span R' _ : Submodule R' B.K) : Set B.K) ⊆
      ((Submodule.span R' {i g} : Submodule R' B.K) : Set B.K)
    apply SetLike.coe_subset_coe.2
    rw [Submodule.span_le]
    rintro f ⟨R, hR, hdR, hfR⟩
    obtain ⟨R0, hR0, j, -, -, A', -, -, hd0⟩ := hy'.1
    have hRR0 : R = R0 := L.var.dom_eq B.F.var hR hR0 hR'loc hdR (Desingularization.SemistableReduction.Cubes.LogBlowupPoint.dominates_trans hdR' hd0)
    subst hRR0
    have hf' : f ∈ B.uniformizerIdeal y' := Submodule.subset_span ⟨R, hR, hd0, hfR⟩
    rw [hBπ] at hf'
    obtain ⟨r, hr, rfl⟩ := (mem_spanIn_singleton (R := y')).1 hf'
    exact (mem_spanIn_singleton (R := R')).2 ⟨r, hdR'.1 hr, rfl⟩
  let M : Set B.K := {f | ∃ q ∈ Q'', f = laurentMonomial (extendUnitsByVars i ch.e v hv0) q}
  refine ⟨M, ?_, ?_, hR'loc⟩
  · rintro m ⟨q, hq, rfl⟩
    refine ⟨⟨(hQ''R q hq).1, laurentMonomial_ne_zero _ _, fun f hf => ?_⟩, ?_⟩
    · have hig : i g ∈ Desingularization.LogRegularModels.radical R' {laurentMonomial (extendUnitsByVars i ch.e v hv0) q} :=
        (hQ''R q hq).2 (i g) (Submodule.subset_span rfl)
      obtain ⟨r, hr, rfl⟩ := (mem_spanIn_singleton (R := R')).1 (hsub hf)
      exact mul_mem_radical_singleton hig hr
    · rw [laurentMonomial_extendUnitsByVars]
      refine ⟨laurentMonomial ch.e (fun j => q (Fin.castAdd 1 j)), q (Fin.natAdd ch.r 0), ?_⟩
      simp [v]
  · have hMR' : ∀ x ∈ M, x ∈ R' := by rintro x ⟨q, hq, rfl⟩; exact (hQ''R q hq).1
    have hA1y : ch.A1 ≤ y := le_of_mem_spec hB ch.hyA1
    have hμM : μ ∈ M := by
      refine ⟨embedRight ch.r 1 (Pi.single 0 1), hQQ'' (prodNatSubmonoid_le_cubeChartSubmonoid _ _ _ ⟨?_, fun b => ?_⟩), ?_⟩
      · have : (fun j => embedRight ch.r 1 (Pi.single 0 1) (Fin.castAdd 1 j)) = 0 := by funext j; simp
        rw [this]; exact ch.Q.zero_mem
      · have : b = 0 := Subsingleton.elim b 0
        subst this; simp
      · rw [laurentMonomial_extendUnitsByVars]
        have : (fun j => embedRight ch.r 1 (Pi.single 0 1) (Fin.castAdd 1 j)) = 0 := by funext j; simp
        rw [this, laurentMonomial_zero]
        simp [v]
    refine isLocalizationOf_of_le hLoc ?_ ?_
    · apply Algebra.adjoin_le
      rintro x (hx | hx)
      · have hB1 : cubeChartBase i ch.A1 v ≤ Algebra.adjoin k ((Set.range i ∩ (R' : Set B.K)) ∪ M) := by
          apply Algebra.adjoin_le
          rintro z (⟨a, ha, rfl⟩ | ⟨b, rfl⟩)
          · exact Algebra.subset_adjoin (Or.inl ⟨⟨a, rfl⟩,
              hdR'.1 (hdom.1 (Subalgebra.mem_map.2 ⟨a, hA1y ha, rfl⟩))⟩)
          · exact Algebra.subset_adjoin (Or.inr hμM)
        have hA3 : Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.cubeChart i ch.A1 ch.e v hv0 ch.Q ch.a Nf ≤ Algebra.adjoin k ((Set.range i ∩ (R' : Set B.K)) ∪ M) := by
          apply Algebra.adjoin_le
          rintro z (hz | ⟨q, hq, rfl⟩)
          · exact hB1 hz
          · exact Algebra.subset_adjoin (Or.inr ⟨q, hQQ'' hq, rfl⟩)
        exact hA3 hx
      · exact Algebra.subset_adjoin (Or.inr hx)
    · apply Algebra.adjoin_le
      rintro x (⟨-, hx⟩ | hx)
      · exact hx
      · exact hMR' x hx

end Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
