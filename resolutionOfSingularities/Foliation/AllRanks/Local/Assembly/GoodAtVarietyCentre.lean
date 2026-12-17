import Foliation.AllRanks.Local.Assembly.NormalisationLocalRingsConjugate
import Foliation.AllRanks.Local.TowerCharts.RationalChartBlowup
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField

universe u

namespace Foliation.AllRanks.Local.Assembly

set_option linter.style.haveILetI false

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Curves.GlobalStep

def GoodAtNormalisationOfVarietyCentre (n ρ : ℕ) : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E), D.IsValid n ρ → D.StandingConventions →
  ∀ C : RationalChart D, C.IsOfRationalType → C.IsFreeStronglyGood →
  ∀ (W : Model k D.K) (AK : Subalgebra k D.K) (w : SeminormPoint k D.K) (IsBlow : Model k D.K → Prop),
    ChartConclusions D C W AK w IsBlow →
  ∀ y₁ : Subalgebra k D.K, Desingularization.SemistableReduction.BirationalAlgebra.IsPoint y₁ → w.HasCenter y₁ → ((Statement.mapToExtension D.K y₁ : Set E) = (C.S : Set E) ∩ D.K) →
    IsFreeStronglyGoodAfterKummer D.K D.F (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder

set_option maxHeartbeats 4000000 in
theorem goodAtNormalisationOfVarietyCentre (n ρ : ℕ) : GoodAtNormalisationOfVarietyCentre.{u} n ρ := by
  intro k Ω E _ _ _ _ _ _ _ D hV hConv C hR hGG W AK w IsBlow hP y₁ hpt hcy hS
  classical
  have hVB : D.IsValidWithoutGoodOrDensity n ρ := hV.1.toIsValidWithoutGoodOrDensity
  haveI := hVB.isAlgClosed
  haveI := hVB.isAlgebraic
  obtain ⟨⟨M₀, hM₀, hSnEq⟩, -, ⟨hreg, nb, hnb, -⟩, ⟨hle2, hind⟩, -⟩ := hP.Sn_isWeakKummerData y₁ hcy hS
  haveI := hreg
  obtain ⟨hOloc, hOno, hOic, hOft, hOfrac⟩ := toE_localNoetherianNormal_of_isPoint D.K y₁ hpt
  haveI := hOloc
  haveI := hOno
  haveI := hOic
  have hC := hR.1
  obtain ⟨-, hmp, -, heps, -, -, -, -, -, hnsg⟩ := hR.2.1
  obtain ⟨-, ζ, -, hζ⟩ := hR.2.2.2.2
  have hOK : ∀ x ∈ Statement.mapToExtension D.K y₁, x ∈ D.K := by
    intro x hx
    obtain ⟨x', -, rfl⟩ := Subalgebra.mem_map.1 hx
    exact x'.2
  have hn1 : ∀ i, C.kummerRoots i ^ C.chartRootOrder = C.kummerRadicands i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [RationalChart.kummerRadicands, RationalChart.kummerRoots]
    · simp [RationalChart.kummerRadicands, RationalChart.kummerRoots]
  have hn1R : ∀ i, C.kummerRoots i ∈ C.R := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [RationalChart.kummerRoots, Fin.append_left]; exact (C.monomialParam j).2
    · simp only [RationalChart.kummerRoots, Fin.append_right]; exact (C.boundaryParam j).2
  have hG1K : ∀ i, C.kummerRadicands i ∈ D.K := fun i => chartRootPowers_mem_K hVB hR i
  have hG1O : ∀ i, C.kummerRadicands i ∈ Statement.mapToExtension D.K y₁ := by
    intro i
    have : C.kummerRadicands i ∈ (Statement.mapToExtension D.K y₁ : Set E) := by
      rw [hS]
      refine ⟨⟨?_, ?_⟩, hG1K i⟩
      · rw [← hn1 i]; exact C.R.pow_mem (hn1R i) _
      · show C.kummerRadicands i ∈ C.chartGaloisExtension
        exact C.chartGaloisExtension.algebraMap_mem (⟨C.kummerRadicands i, hG1K i⟩ : D.K)
    exact this
  have hn1int : ∀ i, IsIntegral D.K (C.kummerRoots i) := by
    intro i
    refine ⟨Polynomial.X ^ C.chartRootOrder - Polynomial.C ⟨C.kummerRadicands i, hG1K i⟩, Polynomial.monic_X_pow_sub_C _ hmp.ne', ?_⟩
    simp [Polynomial.eval₂_sub, hn1 i]
  have hKp : ∀ z ∈ D.K, z ∈ kummerExtension D.K C.kummerRoots C.chartRootOrder := fun z hz => by
    show z ∈ (IntermediateField.adjoin D.K (Set.range C.kummerRoots ∪ {z : E | z ^ C.chartRootOrder = 1})).restrictScalars k
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem _ (⟨z, hz⟩ : D.K)
  have hleO : Statement.mapToExtension D.K y₁ ≤ kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder := by
    intro x hx
    refine ⟨?_, hKp x (hOK x hx)⟩
    show IsIntegral (Statement.mapToExtension D.K y₁) x
    exact isIntegral_algebraMap (R := Statement.mapToExtension D.K y₁) (A := E) (x := ⟨x, hx⟩)
  have hft : Algebra.EssFiniteType k C.Sn := by
    rw [hSnEq]
    exact locAt_onor_essFiniteType D.K (Statement.mapToExtension D.K y₁) (fun x hx => hOK x hx) hOft hOfrac C.kummerRoots C.chartRootOrder hmp hn1int hleO M₀
      hM₀.isPrime
  have hOSn : ∀ x ∈ Statement.mapToExtension D.K y₁, x ∈ C.Sn := fun x hx => by
    rw [hSnEq]; exact Slicing.mem_localizationAt_of_mem _ hM₀.isPrime ⟨x, hleO hx⟩
  have hfracSn : ∀ x ∈ D.K, ∃ a ∈ C.Sn, ∃ b ∈ C.Sn, b ≠ 0 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, he⟩ := hOfrac x hx
    exact ⟨a, hOSn a ha, b, hOSn b hb, hb0, he⟩
  have hbr : ∀ θ ∈ extendedFoliation D.K D.F, ∀ η ∈ extendedFoliation D.K D.F, ⁅θ, η⁆ ∈ extendedFoliation D.K D.F := fun θ hθ η hη =>
    Foliation.AllRanks.Local.LieAlgebroid.lie_mem_extendedFoliation_of_forall_lie_mem hVB.F_lie_closed hθ hη
  obtain ⟨-, hH, -⟩ := hC.isHenselizationAtOrigin
  haveI := hH
  let x' : Fin (C.r + D.numBoundary) → C.R := C.boundary ∘ finSumFinEquiv.symm
  have hx' : ∀ i, (x' i : E) = nb i := by
    intro i
    rw [hnb i]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [x', RationalChart.boundary, RationalChart.kummerRoots]
    · simp [x', RationalChart.boundary, RationalChart.kummerRoots]
  have hGGR : IsFreeStronglyGoodAt D.K D.F C.R x' := (isFreeStronglyGoodAt_comp_equiv_iff D.K D.F C.R C.boundary finSumFinEquiv.symm).2 hGG
  have hGGSn : IsFreeStronglyGoodAt D.K D.F C.Sn nb :=
    isFreeStronglyGoodAt_descend_indEtale D.K D.F hbr C.Sn C.R ⟨hle2, hind⟩ hft hfracSn nb x' hx' hGGR

  have hn0 := boundaryRoot_ne_zero hVB
  have hn10 : ∀ i, C.kummerRoots i ≠ 0 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [RationalChart.kummerRoots, Fin.append_left]
      intro h0; apply heps j
      have : C.monomialParam j = 0 := Subtype.ext h0
      rw [this, map_zero]
    · simp only [RationalChart.kummerRoots, Fin.append_right]
      intro h0; apply hn0 j
      rw [hnsg j, h0, zero_mul]
  intro M hM
  obtain ⟨τ, hτ⟩ := locAt_onor_conjugate_of_maximal D.K (Statement.mapToExtension D.K y₁) hOK hOfrac hmp hζ C.kummerRadicands C.kummerRoots hG1O hn1 M₀ M hM₀ hM
  have hOO' : ∀ z, z ∈ Statement.RationalCharts.localizationAt (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M ↔ τ.symm z ∈ C.Sn := fun z => by
    rw [hSnEq]; exact hτ z
  let nb'' : Fin (C.r + D.numBoundary) → Statement.RationalCharts.localizationAt (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M := fun i =>
    ⟨τ (nb i), (hOO' _).2 (by rw [AlgEquiv.symm_apply_apply]; exact (nb i).2)⟩
  have hGG'' : IsFreeStronglyGoodAt D.K D.F (Statement.RationalCharts.localizationAt (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M) nb'' :=
    isFreeStronglyGoodAt_of_algEquiv D.F τ C.Sn (Statement.RationalCharts.localizationAt (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M) hOO' nb nb'' (fun i => rfl) hGGSn
  have hmemM : ∀ z ∈ kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder, z ∈ Statement.RationalCharts.localizationAt (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M := fun z hz =>
    Slicing.mem_localizationAt_of_mem _ hM.isPrime ⟨z, hz⟩
  have hn1On : ∀ i, C.kummerRoots i ∈ kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder := by
    intro i
    refine ⟨?_, ?_⟩
    · show IsIntegral (Statement.mapToExtension D.K y₁) (C.kummerRoots i)
      refine ⟨Polynomial.X ^ C.chartRootOrder - Polynomial.C ⟨C.kummerRadicands i, hG1O i⟩, Polynomial.monic_X_pow_sub_C _ hmp.ne', ?_⟩
      simp [Polynomial.eval₂_sub, hn1 i]
    · show C.kummerRoots i ∈ (IntermediateField.adjoin D.K (Set.range C.kummerRoots ∪ {z : E | z ^ C.chartRootOrder = 1})).restrictScalars k
      rw [IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  have hmuOn : ∀ z : E, z ^ C.chartRootOrder = 1 → z ∈ kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder := by
    intro z hz
    refine ⟨?_, ?_⟩
    · show IsIntegral (Statement.mapToExtension D.K y₁) z
      refine ⟨Polynomial.X ^ C.chartRootOrder - Polynomial.C 1, Polynomial.monic_X_pow_sub_C _ hmp.ne', ?_⟩
      simp [Polynomial.eval₂_sub, hz]
    · show z ∈ (IntermediateField.adjoin D.K (Set.range C.kummerRoots ∪ {z : E | z ^ C.chartRootOrder = 1})).restrictScalars k
      rw [IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin _ _ (Or.inr hz)
  let ζi : Fin (C.r + D.numBoundary) → E := fun i => τ (C.kummerRoots i) / C.kummerRoots i
  have hζi : ∀ i, ζi i ^ C.chartRootOrder = 1 := by
    intro i
    simp only [ζi]
    rw [div_pow, ← map_pow, hn1 i]
    have : τ (C.kummerRadicands i) = C.kummerRadicands i := τ.commutes (⟨C.kummerRadicands i, hG1K i⟩ : D.K)
    rw [this, ← hn1 i, div_self (pow_ne_zero _ (hn10 i))]
  let u : Fin (C.r + D.numBoundary) → Statement.RationalCharts.localizationAt (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M := fun i => ⟨ζi i, hmemM _ (hmuOn _ (hζi i))⟩
  have hu : ∀ i, IsUnit (u i) := by
    intro i
    have hp : (ζi i ^ (C.chartRootOrder - 1)) ^ C.chartRootOrder = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζi i, one_pow]
    refine IsUnit.of_mul_eq_one (⟨ζi i ^ (C.chartRootOrder - 1), hmemM _ (hmuOn _ hp)⟩ : Statement.RationalCharts.localizationAt (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M)
      (Subtype.ext ?_)
    show ζi i * ζi i ^ (C.chartRootOrder - 1) = 1
    rw [← pow_succ', Nat.sub_add_cancel hmp, hζi i]
  let nbM : Fin (C.r + D.numBoundary) → Statement.RationalCharts.localizationAt (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M := fun i => ⟨C.kummerRoots i, hmemM _ (hn1On i)⟩
  have heq : (fun i => u i * nbM i) = nb'' := by
    funext i
    apply Subtype.ext
    show ζi i * C.kummerRoots i = τ (nb i)
    rw [hnb i]
    exact div_mul_cancel₀ _ (hn10 i)
  have hGGM : IsFreeStronglyGoodAt D.K D.F (Statement.RationalCharts.localizationAt (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M) nbM :=
    (Slicing.isFreeStronglyGoodAt_units_mul_iff D.K D.F _ nbM u hu).1 (heq ▸ hGG'')
  exact ⟨nbM, fun i => rfl, hGGM⟩

end Foliation.AllRanks.Local.Assembly
