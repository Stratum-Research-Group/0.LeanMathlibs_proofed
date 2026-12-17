import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TiltIntegral
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.BasicOpenCompatibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace TiltIntegrality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing κ] [Field Kb] [Algebra κ Kb]
  {m : ℕ} {t : Fin m → Λ} {V : PerfectCompleteValuation p O}

theorem isUntiltIntegral_of_isChartLift {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O}
    (hj : D.IsChartLift V P j) (x : D.R) : IsUntiltIntegral P (x : K) := by
  obtain ⟨hR, -, -, -, hη⟩ := hj
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι x)
  exact ⟨hR x, _, hη x s hs⟩

theorem isTiltIntegral_of_isChartForm {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} {τP : TiltPoint V κ Kb} {τ : D.S →+* O}
    (hτ : D.IsChartForm V τP τ) (x : D.Rb) : IsTiltIntegral τP (x : Kb) := by
  obtain ⟨hRb, -, hηb⟩ := hτ
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb x)
  exact ⟨hRb x, _, hηb x s hs⟩

def untiltIntegralSubalgebra (P : UntiltPoint V Λ K t) (h0 : ∀ c : Λ, IsUntiltIntegral P (algebraMap Λ K c)) : Subalgebra Λ K where
  carrier := {y | IsUntiltIntegral P y}
  mul_mem' := by
    rintro a b ⟨ha, x, hx⟩ ⟨hb, y, hy⟩
    refine ⟨P.R.mul_mem ha hb, x * y, ?_⟩
    have e : (⟨a * b, P.R.mul_mem ha hb⟩ : P.R) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [e, map_mul, hx, hy, map_mul]
  add_mem' := by
    rintro a b ⟨ha, x, hx⟩ ⟨hb, y, hy⟩
    refine ⟨P.R.add_mem ha hb, x + y, ?_⟩
    have e : (⟨a + b, P.R.add_mem ha hb⟩ : P.R) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [e, map_add, hx, hy, map_add]
  algebraMap_mem' := h0

def tiltIntegralSubalgebra (τP : TiltPoint V κ Kb) (h0 : ∀ c : κ, IsTiltIntegral τP (algebraMap κ Kb c)) : Subalgebra κ Kb where
  carrier := {y | IsTiltIntegral τP y}
  mul_mem' := by
    rintro a b ⟨ha, x, hx⟩ ⟨hb, y, hy⟩
    refine ⟨τP.R.mul_mem ha hb, x * y, ?_⟩
    have e : (⟨a * b, τP.R.mul_mem ha hb⟩ : τP.R) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [e, map_mul, hx, hy, map_mul]
  add_mem' := by
    rintro a b ⟨ha, x, hx⟩ ⟨hb, y, hy⟩
    refine ⟨τP.R.add_mem ha hb, x + y, ?_⟩
    have e : (⟨a + b, τP.R.add_mem ha hb⟩ : τP.R) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [e, map_add, hx, hy, map_add]
  algebraMap_mem' := h0

theorem isUntiltIntegral_of_mem_adjoinInverse {P : UntiltPoint V Λ K t} (A : Subalgebra Λ K) (g : K) (hA : ∀ a ∈ A, IsUntiltIntegral P a)
    (hg : IsUntiltIntegral P g⁻¹) : ∀ y ∈ adjoinInverse A g, IsUntiltIntegral P y := by
  have h0 : ∀ c : Λ, IsUntiltIntegral P (algebraMap Λ K c) := fun c => hA _ (A.algebraMap_mem c)
  have hle : adjoinInverse A g ≤ untiltIntegralSubalgebra P h0 := by
    refine Algebra.adjoin_le (Set.union_subset (fun a ha => hA a ha) ?_)
    rintro _ rfl
    exact hg
  exact fun y hy => hle hy

theorem isTiltIntegral_of_mem_adjoinInverse {τP : TiltPoint V κ Kb} (A : Subalgebra κ Kb) (g : Kb) (hA : ∀ a ∈ A, IsTiltIntegral τP a)
    (hg : IsTiltIntegral τP g⁻¹) : ∀ y ∈ adjoinInverse A g, IsTiltIntegral τP y := by
  have h0 : ∀ c : κ, IsTiltIntegral τP (algebraMap κ Kb c) := fun c => hA _ (A.algebraMap_mem c)
  have hle : adjoinInverse A g ≤ tiltIntegralSubalgebra τP h0 := by
    refine Algebra.adjoin_le (Set.union_subset (fun a ha => hA a ha) ?_)
    rintro _ rfl
    exact hg
  exact fun y hy => hle hy

theorem mem_adjoinInverse_of_mem {k L : Type u} [CommRing k] [Field L] [Algebra k L] (A : Subalgebra k L) (g : L) {a : L}
    (ha : a ∈ A) : a ∈ adjoinInverse A g := Algebra.subset_adjoin (Or.inl ha)

theorem inv_mem_adjoinInverse {k L : Type u} [CommRing k] [Field L] [Algebra k L] (A : Subalgebra k L) (g : L) :
    g⁻¹ ∈ adjoinInverse A g := Algebra.subset_adjoin (Or.inr rfl)

theorem exists_eval_mem_range_of_isUntiltIntegral {P : UntiltPoint V Λ K t} {y : K} (h : IsUntiltIntegral P y) :
    ∃ hx : y ∈ P.R, P.η ⟨y, hx⟩ ∈ Set.range (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)) := by
  obtain ⟨hx, b, hb⟩ := h
  exact ⟨hx, b, hb.symm⟩

theorem isUntiltIntegral_of_eval_mem_range {P : UntiltPoint V Λ K t} {y : K}
    (h : ∃ hx : y ∈ P.R, P.η ⟨y, hx⟩ ∈ Set.range (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ))) : IsUntiltIntegral P y := by
  obtain ⟨hx, b, hb⟩ := h
  exact ⟨hx, b, hb.symm⟩

theorem exists_residueMap_mem_range_of_isTiltIntegral {τP : TiltPoint V κ Kb} {y : Kb} (h : IsTiltIntegral τP y) :
    ∃ hx : y ∈ τP.R, τP.η ⟨y, hx⟩ ∈ Set.range (algebraMap O (FractionRing O)) := by
  obtain ⟨hx, b, hb⟩ := h
  exact ⟨hx, b, hb.symm⟩

theorem seminorm_le_one_of_isUntiltIntegral {P : UntiltPoint V Λ K t} {y : K} (h : IsUntiltIntegral P y) : P.seminorm y ≤ 1 := by
  obtain ⟨hx, b, hb⟩ := h
  rw [UntiltPoint.seminorm, dif_pos hx, hb]
  exact_mod_cast (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_le_one_iff V P.ξ (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) P.dist _).2 ⟨b, rfl⟩

theorem seminorm_le_one_of_isTiltIntegral {τP : TiltPoint V κ Kb} {y : Kb} (h : IsTiltIntegral τP y) : τP.seminorm y ≤ 1 := by
  obtain ⟨hx, b, hb⟩ := h
  rw [TiltPoint.seminorm, dif_pos hx, hb, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap V b]
  exact_mod_cast V.le_one b

theorem seminorm_tiltUniformizer_pos_and_lt_one {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} {τP : TiltPoint V κ Kb} {τ : D.S →+* O} (hτ : D.IsChartForm V τP τ) :
    0 < τP.seminorm ((D.πRb : D.Rb) : Kb) ∧ τP.seminorm ((D.πRb : D.Rb) : Kb) < 1 := by
  obtain ⟨hRb, ⟨h0, h1⟩, hηb⟩ := hτ
  have hxa : τ D.C.monomial = boundaryMonomialAt D.C τ := by
    rw [boundaryMonomialAt, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod]
    simp only [map_pow]
  have e := hηb D.πRb D.C.monomial D.hπb.symm
  rw [TiltPoint.seminorm, dif_pos (hRb D.πRb), e, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap V, hxa]
  refine ⟨?_, by exact_mod_cast h1⟩
  have : V.v (boundaryMonomialAt D.C τ) ≠ 0 := fun h => h0 (V.eq_zero _ h)
  exact_mod_cast pos_iff_ne_zero.2 this
end

section
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [Field Kb] [Algebra κ Kb]
  {m : ℕ} {t : Fin m → Λ} {V : PerfectCompleteValuation p O} {jj r : ℕ} (T : TiltPairWithChartBasis V Λ K κ Kb t jj)
  (AA : Subalgebra Λ K) (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
  (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i})

theorem isUntiltIntegral_inv_iff_of_isDoubleChartOfTilt {D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} (hT' : IsDoubleChartOfTilt AA AAb α X Xb eκ D')
    {P : UntiltPoint V Λ K t} {τP : TiltPoint V κ Kb} (hc : D'.Corresponds V P τP) (g : AA) (hb : AAb) (hg0 : (g : K) ≠ 0)
    (hhb0 : (hb : Kb) ≠ 0) (hgb : eκ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb) :
    IsUntiltIntegral P ((g : AA) : K)⁻¹ ↔ IsTiltIntegral τP ((hb : AAb) : Kb)⁻¹ := by
  obtain ⟨⟨g', hb', -, -, hDR', hDRb', -⟩, -, -, -, he1', -⟩ := hT'
  have mg : ((g : AA) : K) ∈ D'.R := by
    rw [hDR']
    exact mem_adjoinInverse_of_mem _ _ g.2
  have mhb : ((hb : AAb) : Kb) ∈ D'.Rb := by
    rw [hDRb']
    exact mem_adjoinInverse_of_mem _ _ hb.2
  exact isUntiltIntegral_inv_iff_isTiltIntegral_inv D' hc ⟨_, mg⟩ ⟨_, mhb⟩ (he1' g hb ⟨_, mg⟩ ⟨_, mhb⟩ hgb rfl rfl) hg0 hhb0

theorem isUntiltIntegral_of_isDoubleChartOfTilt {D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} (hT' : IsDoubleChartOfTilt AA AAb α X Xb eκ D') {P : UntiltPoint V Λ K t}
    {j : D'.S →+* WittVector p O} (hj : D'.IsChartLift V P j) : ∀ a ∈ AA, IsUntiltIntegral P a := by
  obtain ⟨⟨g', hb', -, -, hDR', -, -⟩, -⟩ := hT'
  intro a ha
  have : a ∈ D'.R := by
    rw [hDR']
    exact mem_adjoinInverse_of_mem _ _ ha
  exact isUntiltIntegral_of_isChartLift hj ⟨a, this⟩

theorem isTiltIntegral_of_isDoubleChartOfTilt {D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} (hT' : IsDoubleChartOfTilt AA AAb α X Xb eκ D') {τP : TiltPoint V κ Kb}
    {τ : D'.S →+* O} (hτ : D'.IsChartForm V τP τ) : ∀ a ∈ AAb, IsTiltIntegral τP a := by
  obtain ⟨⟨g', hb', -, -, -, hDRb', -⟩, -⟩ := hT'
  intro a ha
  have : a ∈ D'.Rb := by
    rw [hDRb']
    exact mem_adjoinInverse_of_mem _ _ ha
  exact isTiltIntegral_of_isChartForm hτ ⟨a, this⟩

theorem exists_isChartForm_of_isChartLift (hTie : ∀ D ∈ T.ch, IsDoubleChartOfTilt AA AAb α X Xb eκ D) :
    ∀ D ∈ T.ch, ∀ D' ∈ T.ch, ∀ (P : UntiltPoint V Λ K t) (τP : TiltPoint V κ Kb), D'.Corresponds V P τP →
      (∃ j, D.IsChartLift V P j) → ∃ τ, D.IsChartForm V τP τ := by
  intro D hD D' hD' P τP hc ⟨j, hj⟩
  obtain ⟨⟨g, hb, hg0, hhb0, hDR, hDRb, hgb⟩, -, -, hπb, -⟩ := hTie D hD
  obtain ⟨-, -, -, hπb', -⟩ := hTie D' hD'
  have hgU : IsUntiltIntegral P ((g : AA) : K)⁻¹ := by
    have : ((g : AA) : K)⁻¹ ∈ D.R := by
      rw [hDR]
      exact inv_mem_adjoinInverse _ _
    exact isUntiltIntegral_of_isChartLift hj ⟨_, this⟩
  have hgT := (isUntiltIntegral_inv_iff_of_isDoubleChartOfTilt AA AAb α X Xb eκ (hTie D' hD') hc g hb hg0 hhb0 hgb).1 hgU
  obtain ⟨j', τ', hj', hτ', -⟩ := hc
  have hgood : ∀ y ∈ D.Rb, IsTiltIntegral τP y := by
    rw [hDRb]
    exact isTiltIntegral_of_mem_adjoinInverse AAb _ (isTiltIntegral_of_isDoubleChartOfTilt AA AAb α X Xb eκ (hTie D' hD') hτ') hgT
  have hπ := seminorm_tiltUniformizer_pos_and_lt_one hτ'
  have e : ((D.πRb : D.Rb) : Kb) = ((D'.πRb : D'.Rb) : Kb) := hπb.trans hπb'.symm
  rw [← e] at hπ
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartFormOfTiltPoint V Λ K κ Kb T.red D τP (T.compat D hD) (fun x => (hgood x x.2).1)
    (fun x => seminorm_le_one_of_isTiltIntegral (hgood x x.2)) hπ.1 hπ.2

theorem exists_isChartLift_of_isChartForm [IsLocalRing Λ] [CharP κ p] {red₀ : Λ →+* κ} {ee : ℕ} {s : Fin ee → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ) (hAC : MonicPolynomialsHaveRoots V) (hPi : ValuationUniformizerEq V Λ K κ Kb t)
    (hTie : ∀ D ∈ T.ch, IsDoubleChartOfTilt AA AAb α X Xb eκ D) :
    ∀ D ∈ T.ch, ∀ D' ∈ T.ch, ∀ (P : UntiltPoint V Λ K t) (τP : TiltPoint V κ Kb), D'.Corresponds V P τP →
      (∃ τ, D.IsChartForm V τP τ) → ∃ j, D.IsChartLift V P j := by
  intro D hD D' hD' P τP hc ⟨τ, hτ⟩
  obtain ⟨⟨g, hb, hg0, hhb0, hDR, hDRb, hgb⟩, -, hπ, -, -⟩ := hTie D hD
  obtain ⟨-, -, hπ', -, -⟩ := hTie D' hD'
  have hgT : IsTiltIntegral τP ((hb : AAb) : Kb)⁻¹ := by
    have : ((hb : AAb) : Kb)⁻¹ ∈ D.Rb := by
      rw [hDRb]
      exact inv_mem_adjoinInverse _ _
    exact isTiltIntegral_of_isChartForm hτ ⟨_, this⟩
  have hgU := (isUntiltIntegral_inv_iff_of_isDoubleChartOfTilt AA AAb α X Xb eκ (hTie D' hD') hc g hb hg0 hhb0 hgb).2 hgT
  have hpi := hPi D' P τP hc
  obtain ⟨j', τ', hj', hτ', -⟩ := hc
  have hgood : ∀ y ∈ D.R, IsUntiltIntegral P y := by
    rw [hDR]
    exact isUntiltIntegral_of_mem_adjoinInverse AA _ (isUntiltIntegral_of_isDoubleChartOfTilt AA AAb α X Xb eκ (hTie D' hD') hj') hgU
  have hπv := seminorm_tiltUniformizer_pos_and_lt_one hτ'
  have e : ((D.πR : D.R) : K) = ((D'.πR : D'.R) : K) := hπ.trans hπ'.symm
  rw [← hpi, ← e] at hπv
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartLiftOfUntiltPoint_of_frobeniusLiftBase V Λ K κ Kb hB hAC T.red D P (T.compat D hD)
    (fun x => (hgood x x.2).1) (fun x => seminorm_le_one_of_isUntiltIntegral (hgood x x.2)) hπv.1 hπv.2

theorem isChartLift_iff_isChartForm_of_valuationUniformizerEq [IsLocalRing Λ] [CharP κ p] {red₀ : Λ →+* κ} {ee : ℕ} {s : Fin ee → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ) (hAC : MonicPolynomialsHaveRoots V) (hPi : ValuationUniformizerEq V Λ K κ Kb t)
    (hTie : ∀ D ∈ T.ch, IsDoubleChartOfTilt AA AAb α X Xb eκ D) :
    ∀ D ∈ T.ch, ∀ D' ∈ T.ch, ∀ (P : UntiltPoint V Λ K t) (τP : TiltPoint V κ Kb), D'.Corresponds V P τP →
      ((∃ j, D.IsChartLift V P j) ↔ (∃ τ, D.IsChartForm V τP τ)) := fun D hD D' hD' P τP hc =>
  ⟨exists_isChartForm_of_isChartLift T AA AAb α X Xb eκ hTie D hD D' hD' P τP hc,
    exists_isChartLift_of_isChartForm T AA AAb α X Xb eκ hB hAC hPi hTie D hD D' hD' P τP hc⟩

theorem exists_chart_subset_of_existsBasicOpenAtCenters (hTie : ∀ D ∈ T.ch, IsDoubleChartOfTilt AA AAb α X Xb eκ D) (hLoc : IsClosedUnderLocalization V t T.ch AA AAb α X Xb eκ)
    (hCh : ∀ D ∈ T.ch, HasCompatibleBasicOpenAtCenters V t T.F T.Fb AA AAb α X Xb eκ D) :
    ∀ D ∈ T.ch, ∀ (P : UntiltPoint V Λ K t) (τP : TiltPoint V κ Kb), D.Corresponds V P τP →
      ∀ (O' : PointSpace Λ K) (Ob : PointSpace κ Kb) (R : Subalgebra Λ K) (Rb : Subalgebra κ Kb),
      IsOpenSubspace O' T.F.X → IsOpenSubspace Ob T.Fb.X → IsCenterOfUntiltPointIn T.F.X P R → IsCenterOfTiltPointIn T.Fb.X τP Rb → R ∈ O' → Rb ∈ Ob →
      ∃ D' ∈ T.ch, D'.Corresponds V P τP ∧ spec D'.R ⊆ O' ∧ spec D'.Rb ⊆ Ob := by
  intro D hD P τP hc O' Ob R Rb hO hOb hR hRb hRO hRbO
  obtain ⟨g, hb, hg0, hhb0, hgb, hsub, hsubb, hgU⟩ := hCh D hD P τP hc O' Ob R Rb hO hOb hR hRb hRO hRbO
  obtain ⟨D'', hD'', hR'', hRb'', hcorr⟩ := hLoc D hD g hb hg0 hhb0 hgb
  have hgU' : IsUntiltIntegral P ((g : AA) : K)⁻¹ := isUntiltIntegral_of_eval_mem_range hgU
  have hgT := (isUntiltIntegral_inv_iff_of_isDoubleChartOfTilt AA AAb α X Xb eκ (hTie D hD) hc g hb hg0 hhb0 hgb).1 hgU'
  obtain ⟨j, τ, hj, hτ, hcr⟩ := hc
  have hU : ∀ y ∈ D''.R, IsUntiltIntegral P y := by
    rw [hR'']
    exact isUntiltIntegral_of_mem_adjoinInverse D.R _ (fun a ha => isUntiltIntegral_of_isChartLift hj ⟨a, ha⟩) hgU'
  have hT : ∀ y ∈ D''.Rb, IsTiltIntegral τP y := by
    rw [hRb'']
    exact isTiltIntegral_of_mem_adjoinInverse D.Rb _ (fun a ha => isTiltIntegral_of_isChartForm hτ ⟨a, ha⟩) hgT
  refine ⟨D'', hD'', hcorr P τP ⟨j, τ, hj, hτ, hcr⟩ (fun x => exists_eval_mem_range_of_isUntiltIntegral (hU x x.2))
    (fun x => exists_residueMap_mem_range_of_isTiltIntegral (hT x x.2)), ?_, ?_⟩
  · rw [hR'']
    exact hsub
  · rw [hRb'']
    exact hsubb

end

end TiltIntegrality
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
