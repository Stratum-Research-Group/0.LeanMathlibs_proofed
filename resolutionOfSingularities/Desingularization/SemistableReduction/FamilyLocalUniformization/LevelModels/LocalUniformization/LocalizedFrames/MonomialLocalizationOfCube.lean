import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.LocalizedFrames.LogBlowupPointCongr
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeLifting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.localRingIsLocalizationOfMonomials_of_cubeProperties (L : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas vk) (h : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.CubeProperties vk) (hCubeBlowupLiesOverBlowup : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeBlowupLiesOverBlowup vk) : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.LocalRingIsLocalizationOfMonomials vk := by
  intro A B i μ N hc s hs u hu w hw hg y' R' hy' hLogBlowupPoint
  classical
  have hB := L.base
  obtain ⟨y, hCy, hgood⟩ := hg
  have hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates y' (y.map (i.restrictScalars vk.integer)) := by
    obtain ⟨-, -, -, -, -, -, hpts, -⟩ := h A B i Unit (fun _ => μ) (fun _ => N) hc
    obtain ⟨w₀, -, hr₀, -, -, hdm⟩ := hpts u hu
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.isRestriction_unique hr₀ hw] at hdm
    exact hdm s hs y y' hCy hy'
  have hQV : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsCubeVariables i (fun _ : Unit => μ) (fun _ => N) := ⟨hc.pos, hc.indep, hc.gen⟩
  have hy'mem : y' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.cubeModelSpace i A.F.X A.F.π (fun _ : Unit => μ) (fun _ => N)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullbackIdeal i A.F.X s) := by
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
  have hspec' : y' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.cubeChartOfGenerator i y g v Nf) := by
    have : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.cubeChartOfGenerator i y g v Nf = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.cubeChartOfGenerator i y g (fun _ : Unit => μ) (fun _ => N) := by
      simp only [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.cubeChartOfGenerator, v, Nf, Set.range_const]
    rw [this]; exact hspec
  have hRpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint y := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isPoint_of_mem_normalizedBlowup L A.F.var hs.1 hCy.1
  let π₂ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk B.K := fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {i g}
  have hBπ : B.boundaryIdeal y' = π₂ y' := by
    have h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback B.F.X B.F.π y' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback B.F.X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullbackIdeal i A.F.X A.F.π) y' := by
      unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback
      congr 1
      ext f
      constructor
      · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [← hc.π_eq R hR]; exact hf⟩
      · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [hc.π_eq R hR]; exact hf⟩
    show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback B.F.X B.F.π y' = _
    rw [h1, hc.X_eq, hpull A.F.π, hπy]
    show (Submodule.span y' (i '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span y {g}) : Set B.K) = Submodule.span y' {i g}
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, rfl⟩ := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_span_singleton (R := y)).1 hx
      rw [map_mul]
      exact (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_span_singleton (R := y')).2 ⟨i r, hdom.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩), rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨g, (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_span_singleton (R := y)).2 ⟨1, y.one_mem, by ring⟩, rfl⟩
  have higy' : i g ∈ y' := hdom.1 (Subalgebra.mem_map.2 ⟨g, hgy, rfl⟩)
  have hπy' : π₂ y' ⊆ y' := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.span_subset_of_subset y' (Set.singleton_subset_iff.2 higy')
  have hLB₂ : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsPointOfLogBlowup π₂ y' R' := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.isPointOfLogBlowup_congr hBπ hLogBlowupPoint
  obtain ⟨hdR', E, -, hE, hsp⟩ := hLogBlowupPoint
  have hR'loc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R' := (hB.spec_iff.1 hsp).1
  have hsub : B.boundaryIdeal R' ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' {i g} := by
    show ((Submodule.span R' _ : Submodule R' B.K) : Set B.K) ⊆
      ((Submodule.span R' {i g} : Submodule R' B.K) : Set B.K)
    apply SetLike.coe_subset_coe.2
    rw [Submodule.span_le]
    rintro f ⟨R, hR, hdR, hfR⟩
    obtain ⟨R0, hR0, j, -, -, A', -, -, hd0⟩ := hy'.1
    have hRR0 : R = R0 := L.var.dom_eq B.F.var hR hR0 hR'loc hdR (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.dominates_trans hdR' hd0)
    subst hRR0
    have hf' : f ∈ B.boundaryIdeal y' := Submodule.subset_span ⟨R, hR, hd0, hfR⟩
    rw [hBπ] at hf'
    obtain ⟨r, hr, rfl⟩ := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_span_singleton (R := y')).1 hf'
    exact (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_span_singleton (R := R')).2 ⟨r, hdR'.1 hr, rfl⟩
  have hB1 : ∀ (A1 : Subalgebra vk.integer A.K) (M : Set B.K), A1 ≤ y → μ ∈ M →
      Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.adjoinVars i A1 v ≤ Algebra.adjoin vk.integer ((Set.range i ∩ (R' : Set B.K)) ∪ M) := by
    intro A1 M hA1y hμM
    apply Algebra.adjoin_le
    rintro z (⟨a, ha, rfl⟩ | ⟨b, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨⟨a, rfl⟩,
        hdR'.1 (hdom.1 (Subalgebra.mem_map.2 ⟨a, hA1y ha, rfl⟩))⟩)
    · exact Algebra.subset_adjoin (Or.inr hμM)
  rcases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.nonempty_verticalChart_or_horizontalChart hB L.goodChart L.chartSat L.monoForm i v Nf hv hgen hv0 y (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π) g hRpt
    hgy hg0 hπy hgood y' hspec' hdom with ⟨⟨ch⟩⟩ | ⟨⟨ch⟩⟩
  · obtain ⟨Q'', hQQ'', hLoc, hQ''R⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.exists_monomials_isLocalizationOf_of_isPointOfLogBlowup L ch.hLC ch.hy' hπy' hLB₂
    let M : Set B.K := {f | ∃ q ∈ Q'', q.1 ≠ 0 ∧ f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.appendVarUnits i ch.e v hv0) q}
    refine ⟨M, ?_, ?_, hR'loc⟩
    · rintro m ⟨q, hq, hq0, rfl⟩
      refine ⟨⟨(hQ''R q hq hq0).1, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_ne_zero _ hq0, fun f hf => ?_⟩, ?_⟩
      · have hig : i g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R' {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.appendVarUnits i ch.e v hv0) q} :=
          (hQ''R q hq hq0).2 (i g) (Submodule.subset_span rfl)
        obtain ⟨r, hr, rfl⟩ := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_span_singleton (R := R')).1 (hsub hf)
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mul_mem_radical hig hr
      · refine ⟨algebraMap k A.K q.1 * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial ch.e (fun j => q.2 (Fin.castAdd 1 j)), q.2 (Fin.natAdd ch.r 0), ?_⟩
        show algebraMap k B.K q.1 * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.appendVarUnits i ch.e v hv0) q.2 = _
        rw [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.laurentMonomial_appendVarUnits, map_mul, AlgHom.commutes]
        simp [v, mul_assoc]
    · have hMR' : ∀ x ∈ M, x ∈ R' := by rintro x ⟨q, hq, hq0, rfl⟩; exact (hQ''R q hq hq0).1
      have hA1y : ch.A1 ≤ y := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.le_of_mem_spec hB ch.hyA1
      have hμM : μ ∈ M := by
        refine ⟨(1, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.inrExponents ch.r 1 (Pi.single 0 1)), hQQ'' ch.hv, one_ne_zero, ?_⟩
        show μ = algebraMap k B.K 1 * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.appendVarUnits i ch.e v hv0) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.inrExponents ch.r 1 (Pi.single 0 1))
        rw [map_one, one_mul, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.laurentMonomial_appendVarUnits]
        have : (fun j => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.inrExponents ch.r 1 (Pi.single 0 1) (Fin.castAdd 1 j)) = 0 := by funext j; simp
        rw [this, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.laurentMonomial_zero]
        simp [v]
      have hterm : ∀ q ∈ Q'', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.appendVarUnits i ch.e v hv0) q ∈
          Algebra.adjoin vk.integer ((Set.range i ∩ (R' : Set B.K)) ∪ M) := by
        intro q hq
        by_cases hq0 : q.1 = 0
        · have : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.appendVarUnits i ch.e v hv0) q = 0 := by simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm, hq0]
          rw [this]; exact Subalgebra.zero_mem _
        · exact Algebra.subset_adjoin (Or.inr ⟨q, hq, hq0, rfl⟩)
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.isLocalizationOf_of_le hLoc ?_ ?_
      · apply Algebra.adjoin_le
        rintro x (hx | ⟨q, hq, rfl⟩)
        · have hA3 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.verticalCubeChart i ch.A1 ch.e v hv0 ch.Qc ≤ Algebra.adjoin vk.integer ((Set.range i ∩ (R' : Set B.K)) ∪ M) := by
            apply Algebra.adjoin_le
            rintro z (hz | ⟨q, hq, rfl⟩)
            · exact hB1 ch.A1 M hA1y hμM hz
            · exact hterm q (hQQ'' hq)
          exact hA3 hx
        · exact hterm q hq
      · apply Algebra.adjoin_le
        rintro x (⟨-, hx⟩ | hx)
        · exact hx
        · exact hMR' x hx
  · have hA1y : ch.A1 ≤ y := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.le_of_mem_spec hB ch.hyA1
    have h1 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i ch.A1 v) y' := (hB.spec_iff.1 ch.hy').2
    have hNy : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal y' := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.normal_of_isLocalizationOf hB L.icl h1 ch.hch.2.2
    have higU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn y' (i g) := ⟨higy', (map_ne_zero i).2 hg0, by
      rw [← map_inv₀]; exact hdom.1 (Subalgebra.mem_map.2 ⟨g⁻¹, ch.hg.2.2, rfl⟩)⟩
    have hmU : ∀ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials B.boundaryIdeal y', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn y' m := by
      intro m hm
      have h2 : i g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical y' {m} := hm.2.2 (by rw [hBπ]; exact Submodule.subset_span rfl)
      obtain ⟨-, n, r, hr, e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_iff.1 h2
      refine ⟨hm.1, hm.2.1, ?_⟩
      have h3 : (i g) ^ n ≠ 0 := pow_ne_zero _ higU.2.1
      have h4 : m⁻¹ = r * ((i g) ^ n)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ h3, e, mul_comm r m, ← mul_assoc, inv_mul_cancel₀ hm.2.1, one_mul]
      rw [h4, ← inv_pow]
      exact y'.mul_mem hr (y'.pow_mem higU.2.2 n)
    have hEy : ∀ x ∈ E, x ∈ y' := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hE x hx
      rw [div_eq_mul_inv]
      exact y'.mul_mem ha.1 (hmU b hb).2.2
    have hny : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((y' : Set B.K) ∪ E)) = y' :=
      le_antisymm (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.normalize_le hB (Algebra.adjoin_le (by rintro x (hx | hx); exacts [hx, hEy x hx])) hNy)
        (fun x hx => Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.le_normalize _ (Algebra.subset_adjoin (Or.inl hx)))
    have h4 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf y' R' := by have := (hB.spec_iff.1 hsp).2; rwa [hny] at this
    have h5 := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isLocalizationOf_trans h1 h4
    have hμy : μ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i ch.A1 v := Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩)))
    have hμi : μ⁻¹ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i ch.A1 v := Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩)
    have hμ0 : μ ≠ 0 := hv0 0
    let M : Set B.K := {μ, μ⁻¹}
    refine ⟨M, ?_, ?_, hR'loc⟩
    · have hunit : ∀ m, m ∈ R' → m ≠ 0 → m⁻¹ ∈ R' → m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials B.boundaryIdeal R' := fun m h1 h2 h3 =>
        ⟨h1, h2, fun f hf => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_iff.2 ⟨Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.pullback_subset L B.F R' hf, 1, f * m⁻¹,
          R'.mul_mem (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.pullback_subset L B.F R' hf) h3, by rw [pow_one, mul_assoc, inv_mul_cancel₀ h2, mul_one]⟩⟩
      rintro m (hm | hm)
      · rw [hm]; exact ⟨hunit _ (h5.1 hμy) hμ0 (h5.1 hμi), 1, 1, by simp⟩
      · rw [Set.mem_singleton_iff.1 hm]
        exact ⟨hunit _ (h5.1 hμi) (inv_ne_zero hμ0) (by rw [inv_inv]; exact h5.1 hμy), 1, -1, by simp⟩
    · refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.isLocalizationOf_of_le h5 ?_ ?_
      · apply Algebra.adjoin_le
        rintro x (hx | ⟨b, rfl⟩)
        · exact hB1 ch.A1 M hA1y (Or.inl rfl) hx
        · exact Algebra.subset_adjoin (Or.inr (Or.inr rfl))
      · apply Algebra.adjoin_le
        rintro x (⟨-, hx⟩ | hx | hx)
        · exact hx
        · rw [hx]; exact h5.1 hμy
        · rw [Set.mem_singleton_iff.1 hx]; exact h5.1 hμi

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
