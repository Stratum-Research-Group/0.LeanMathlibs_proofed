import Foliation.AllRanks.Local.Slicing.SlicingLemmaAssembly
import Foliation.AllRanks.Local.Slicing.DerivationAndFlowOnCompletion
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank

universe u

open IsLocalRing Foliation.Curves.Local.Derivations Foliation.Statement.RationalCharts Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem sliceKummerCoordinatesUnitsAtCentre : SliceKummerCoordinatesUnitsAtCentre.{u} k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hj cmp hcmp Vh hVh uth huth epsh hepsh qA hqp hqA i
  classical
  obtain ⟨hSH, hP1, hR1, hR1R, hComp, hSl⟩ := hP
  have h5' := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hSH hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSl
  dsimp only at h5'
  obtain ⟨-, -, -, h54⟩ := h5'
  obtain ⟨⟨hadd, hmul, hone, -, -, -, -, -, hker, -⟩, -, hiii, -⟩ := (h54 cmp hcmp).2 Vh hVh uth huth

  set Φ := completionFlow Vh uth with hΦ
  let F : P.chart.R → Ω := fun z => epsh (Φ (cmp z))
  have hFmul : ∀ z w, F (z * w) = F z * F w := by
    intro z w; simp only [F, map_mul, hmul]
  have hFone : F 1 = 1 := by simp only [F, map_one, hone]
  have hFpow : ∀ z (m : ℕ), F (z ^ m) = F z ^ m := by
    intro z m
    induction m with
    | zero => simp [hFone]
    | succ m ih => rw [pow_succ, hFmul, ih, pow_succ]
  have hΦsub : ∀ f g, Φ f = Φ (f - g) + Φ g := by
    intro f g; rw [← hadd, sub_add_cancel]
  have hwd : ∀ z w : P.chart.R, jH z = jH w → F z = F w := by
    intro z w h
    have h0 : jH (z - w) = 0 := by rw [map_sub, h, sub_self]
    have h1 : Φ (cmp (z - w)) = 0 := (hker (z - w)).mpr ((hj.2.1 _).mp h0)
    simp only [F]
    rw [hΦsub (cmp z) (cmp w), ← map_sub, h1, zero_add]
  have hunit : ∀ z w : P.chart.R, z * w = 1 → F z ≠ 0 := by
    intro z w h h0
    have := hFmul z w
    rw [h, hFone, h0, zero_mul] at this
    exact one_ne_zero this
  have hnotq : ∀ (a : P.sliceAffineRing jH) (z : P.chart.R), jH z = (a : EH) → F z ≠ 0 → a ∉ qA := by
    intro a z hz hF ha
    obtain ⟨z', hz', h0⟩ := (hqA a).mp ha
    exact hF ((hwd z z' (hz.trans hz'.symm)).trans h0)
  have hj0 : ∀ z : P.chart.R, F z ≠ 0 → jH z ≠ 0 := by
    intro z hF h0
    apply hF
    have := hwd z 0 (by rw [h0, map_zero])
    rw [this]
    have hΦ0 : Φ 0 = 0 := by
      have := hadd 0 0
      rw [add_zero] at this
      exact left_eq_add.mp this
    simp only [F, map_zero, hΦ0]

  obtain ⟨hN1, hNM, -, hepU, hKiff, -⟩ := hR1
  have hepR : P.boundaryScale (.inl i) ∈ P.chart.R := hR1R.1 _
  have hFep : F ⟨_, hepR⟩ ≠ 0 := by
    obtain ⟨hin, hne, hinv⟩ := hepU (.inl i)
    have hinvR : (P.boundaryScale (.inl i) ^ P.chart.chartRootOrder)⁻¹ ∈ P.chart.R := hinv.1
    have hprod : (⟨_, hepR⟩ : P.chart.R) ^ P.chart.chartRootOrder * ⟨_, hinvR⟩ = 1 := Subtype.ext (by
      push_cast
      exact mul_inv_cancel₀ hne)
    have := hunit _ _ hprod
    rw [hFpow] at this
    exact fun h => this (by rw [h, zero_pow (hSH.isOfRationalType.2.1.2.1.ne')])

  have hFx : F (P.chart.monomialParam i) ≠ 0 := by
    obtain ⟨w, hw, -, hΦx⟩ := hiii (.inl i) (Or.inl rfl)
    have hc : cmp (P.chart.monomialParam i) = MvPowerSeries.X (.inl i) := hcmp.2 (.inl i)
    simp only [F]
    rw [hc, hΦx, map_mul]
    refine mul_ne_zero ?_ ?_
    · obtain ⟨u, hu⟩ := hw
      intro h0
      have := congrArg epsh u.mul_inv
      rw [map_mul, map_one, hu, h0, zero_mul] at this
      exact zero_ne_one this
    · rw [← hc, hepsh.1]
      exact hSH.isOfRationalType.2.1.2.2.2.1 i

  have hxR : ((P.chart.monomialParam i : P.chart.R) : E) ∈ P.chart.R := (P.chart.monomialParam i).2
  have hzsE : scaledBoundary P.chart P.boundaryScale (.inl i) = P.boundaryScale (.inl i) * ((P.chart.monomialParam i : P.chart.R) : E) := rfl
  have hzR : scaledBoundary P.chart P.boundaryScale (.inl i) ∈ P.chart.R := by rw [hzsE]; exact P.chart.R.mul_mem hepR hxR
  have hzeq : (⟨_, hzR⟩ : P.chart.R) = ⟨_, hepR⟩ * P.chart.monomialParam i := Subtype.ext (by
    show scaledBoundary P.chart P.boundaryScale (.inl i) = P.boundaryScale (.inl i) * ((P.chart.monomialParam i : P.chart.R) : E)
    exact hzsE)
  have hFz : F ⟨_, hzR⟩ ≠ 0 := by rw [hzeq, hFmul]; exact mul_ne_zero hFep hFx

  have hzK : scaledBoundary P.chart P.boundaryScale (.inl i) ^ P.gradingExponent ∈ D.K := by
    rw [← laurentMonomial_nsmul_single]
    exact (hKiff _).mpr (hNM _)
  have hzO : scaledBoundary P.chart P.boundaryScale (.inl i) ^ P.gradingExponent ∈ chartIntersectBase P.chart := ⟨P.chart.R.pow_mem hzR _, hzK⟩
  obtain ⟨-, -, -, hA1O, -, -, ⟨M, hMp, hMiff, hO1⟩, -⟩ := hP1
  rw [hO1] at hzO
  obtain ⟨a, b, hbM, hab⟩ := (mem_localizationAt_iff P.affineRing M hMp _).mp hzO
  have haR : (a : E) ∈ P.chart.R := (hA1O a.2).1
  have hbR : (b : E) ∈ P.chart.R := (hA1O b.2).1
  have hbU : IsUnitIn P.chart.R (b : E) := by
    by_contra h
    exact hbM ((hMiff b).mpr ⟨hbR, h⟩)
  obtain ⟨-, hb0, hbinv⟩ := hbU
  have hFb : F ⟨_, hbR⟩ ≠ 0 :=
    hunit _ ⟨_, hbinv⟩ (Subtype.ext (by push_cast; exact mul_inv_cancel₀ hb0))
  have haeq : (⟨_, haR⟩ : P.chart.R) = ⟨_, hzR⟩ ^ P.gradingExponent * ⟨_, hbR⟩ := Subtype.ext (by
    push_cast
    rw [hab, div_mul_cancel₀ _ hb0])
  have hFa : F ⟨_, haR⟩ ≠ 0 := by
    rw [haeq, hFmul, hFpow]; exact mul_ne_zero (pow_ne_zero _ hFz) hFb

  have hmemA : ∀ x : P.affineRing, jH ⟨x, (hA1O x.2).1⟩ ∈ P.sliceAffineRing jH := by
    intro x
    have h1 : jH ⟨x, (hA1O x.2).1⟩ ∈ P.sliceAffineImage jH :=
      Subalgebra.mem_map.mpr ⟨⟨x, (hA1O x.2).1⟩, x.2, rfl⟩
    refine ⟨?_, ?_⟩
    · exact (isIntegral_algebraMap (R := P.sliceAffineImage jH) (A := EH) (x := ⟨_, h1⟩))
    · apply IntermediateField.subset_adjoin
      exact Subalgebra.mem_map.mpr ⟨⟨x, (hA1O x.2).1⟩, hA1O x.2, rfl⟩
  let aH : P.sliceAffineRing jH := ⟨_, hmemA a⟩
  let bH : P.sliceAffineRing jH := ⟨_, hmemA b⟩
  have haq : aH ∉ qA := hnotq aH _ rfl hFa
  have hbq : bH ∉ qA := hnotq bH _ rfl hFb
  have ha0 : (aH : EH) ≠ 0 := hj0 _ hFa
  have hb0' : (bH : EH) ≠ 0 := hj0 _ hFb

  have hzb : P.sliceScaledBoundary jH (.inl i) = jH ⟨_, hzR⟩ := by
    simp only [SliceChoices.sliceScaledBoundary, SliceChoices.sliceMapExtendByZero, dif_pos hzR]
  have hrel : P.sliceScaledBoundary jH (.inl i) ^ P.gradingExponent = (aH : EH) / (bH : EH) := by
    rw [eq_div_iff hb0', hzb, ← map_pow]
    show jH (⟨_, hzR⟩ ^ P.gradingExponent) * jH ⟨_, hbR⟩ = jH ⟨_, haR⟩
    rw [← map_mul, haeq]
  refine ⟨(mem_localizationAt_iff (P.sliceAffineRing jH) qA hqp _).mpr ⟨aH, bH, hbq, hrel⟩, ?_, ?_⟩
  · rw [hrel]; exact div_ne_zero ha0 hb0'
  · rw [hrel, inv_div]
    exact (mem_localizationAt_iff (P.sliceAffineRing jH) qA hqp _).mpr ⟨bH, aH, haq, rfl⟩

end Foliation.AllRanks.Local.Slicing
