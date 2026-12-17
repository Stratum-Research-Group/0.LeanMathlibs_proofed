import Foliation.Curves.Local.Uniformization.ChartLocalRings
import Foliation.Curves.Local.Derivations.ChartCoordinateDerivations
import Foliation.Curves.Local.Derivations.CoordinateFields
import Foliation.Curves.Local.Uniformization.ChartGaloisAction

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations

section P

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem range_coord (c : TowerChart F T) :
    Set.range c.coord = Set.range F.residueCoord ∪ Set.range c.monomial ∪ Set.range c.normalizedCoord := by
  ext v
  constructor
  · rintro ⟨(i | j | p), rfl⟩
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inl (Or.inl ⟨j, rfl⟩)
    · exact Or.inr ⟨p, rfl⟩
  · rintro ((⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨p, rfl⟩)
    · exact ⟨.inr (.inl j), rfl⟩
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr (.inr p), rfl⟩

theorem chartPolyRing_eq_adjoin (c : TowerChart F T) : chartPolyRing c = Algebra.adjoin k (Set.range c.coord) := by
  rw [chartPolyRing, range_coord]

theorem norm_le_one_of_mem_chartPolyRing (hstd : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) :
    ∀ a ∈ chartPolyRing c, ‖a‖ ≤ 1 := by
  have hF := hstd.2
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨p, rfl⟩
    · exact hF.norm_residueCoord_le_one j
    · exact (c.norm_xp_lt hF hc.isBaseChart i).le
    · exact (c.norm_u_lt_one hF hc p).le
  | algebraMap r =>
    by_cases hr : r = 0
    · simp [hr]
    · exact (hstd.1.2.2.norm_algebraMap_eq_one r hr).le
  | add x y _ _ hx hy => exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

theorem chartPolyRing_le_chartLocalRing (c : TowerChart F T) : chartPolyRing c ≤ chartLocalRing c := fun a ha =>
  ⟨a, ha, 1, (chartPolyRing c).one_mem, norm_one, (div_one a).symm⟩

theorem exists_prime_chartPolyRing_norm_lt_one (hstd : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) :
    ∃ q : Ideal (chartPolyRing c), q.IsPrime ∧ ∀ a : chartPolyRing c, a ∈ q ↔ ‖(a : Ω)‖ < 1 := by
  have hn := norm_le_one_of_mem_chartPolyRing hstd hc
  let q : Ideal (chartPolyRing c) :=
    { carrier := {a | ‖(a : Ω)‖ < 1}
      add_mem' := fun {a b} ha hb => by
        show ‖((a + b : chartPolyRing c) : Ω)‖ < 1
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
      zero_mem' := by show ‖((0 : chartPolyRing c) : Ω)‖ < 1; simp
      smul_mem' := fun x y hy => by
        show ‖((x * y : chartPolyRing c) : Ω)‖ < 1
        rw [Subalgebra.coe_mul, norm_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right (hn x x.2) (norm_nonneg _) hy }
  refine ⟨q, ⟨fun h => ?_, fun {a b} hab => ?_⟩, fun a => Iff.rfl⟩
  · have : (1 : chartPolyRing c) ∈ q := h ▸ Submodule.mem_top
    have h1 : ‖((1 : chartPolyRing c) : Ω)‖ < 1 := this
    simp at h1
  · have h : ‖(a : Ω)‖ * ‖(b : Ω)‖ < 1 := by
      have : ‖((a * b : chartPolyRing c) : Ω)‖ < 1 := hab
      rwa [Subalgebra.coe_mul, norm_mul] at this
    by_contra hh
    push Not at hh
    have ha : ¬ ‖(a : Ω)‖ < 1 := hh.1
    have hb : ¬ ‖(b : Ω)‖ < 1 := hh.2
    have ha1 : ‖(a : Ω)‖ = 1 := le_antisymm (hn a a.2) (not_lt.1 ha)
    have hb1 : ‖(b : Ω)‖ = 1 := le_antisymm (hn b b.2) (not_lt.1 hb)
    rw [ha1, hb1, one_mul] at h
    exact lt_irrefl _ h

end P

section Loc

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem isLocalization_chartLocalRing (hstd : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) (q : Ideal (chartPolyRing c))
    [q.IsPrime] (hq : ∀ a : chartPolyRing c, a ∈ q ↔ ‖(a : Ω)‖ < 1) :
    letI := (Subalgebra.inclusion (chartPolyRing_le_chartLocalRing c)).toRingHom.toAlgebra
    IsLocalization q.primeCompl (chartLocalRing c) := by
  let _ := (Subalgebra.inclusion (chartPolyRing_le_chartLocalRing c)).toRingHom.toAlgebra
  have hn := norm_le_one_of_mem_chartPolyRing hstd hc
  have h1 : ∀ y : q.primeCompl, ‖((y : chartPolyRing c) : Ω)‖ = 1 := fun y =>
    le_antisymm (hn _ (y : chartPolyRing c).2) (not_lt.1 fun h => y.2 ((hq _).2 h))
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
  · have hy0 : ((y : chartPolyRing c) : Ω) ≠ 0 := fun h => by simpa [h] using h1 y
    refine isUnit_iff_exists_inv.2 ⟨⟨((y : chartPolyRing c) : Ω)⁻¹, 1, (chartPolyRing c).one_mem, (y : chartPolyRing c),
      (y : chartPolyRing c).2, h1 y, by rw [one_div]⟩, Subtype.ext ?_⟩
    show ((y : chartPolyRing c) : Ω) * ((y : chartPolyRing c) : Ω)⁻¹ = 1
    exact mul_inv_cancel₀ hy0
  · obtain ⟨a, ha, s, hs, hs1, hz⟩ := z.2
    have hsq : (⟨s, hs⟩ : chartPolyRing c) ∈ q.primeCompl := fun h => by
      have := (hq _).1 h; simp only at this; rw [hs1] at this; exact lt_irrefl _ this
    refine ⟨(⟨a, ha⟩, ⟨⟨s, hs⟩, hsq⟩), Subtype.ext ?_⟩
    have hs0 : s ≠ 0 := fun h => by rw [h, norm_zero] at hs1; exact zero_ne_one hs1
    show (z : Ω) * s = a
    rw [hz, div_mul_cancel₀ _ hs0]
  · have : x = y := by
      apply Subtype.ext
      have := congrArg (fun w : chartLocalRing c => (w : Ω)) hxy
      exact this
    rw [this]

noncomputable def chartPolyRingEquiv (hstd : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hT : T.IsBlockTower F) {c : TowerChart F T}
    (hc : c.IsTowerChart) : MvPolynomial (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) k ≃+* chartPolyRing c :=
  ((c.algebraicIndependent_coord hstd hL1 hT hc).aevalEquiv.trans (Subalgebra.equivOfEq _ _ (chartPolyRing_eq_adjoin c).symm)).toRingEquiv

theorem isRegularRing_chartPolyRing (hstd : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hT : T.IsBlockTower F) {c : TowerChart F T}
    (hc : c.IsTowerChart) : IsRegularRing (chartPolyRing c) :=
  IsRegularRing.of_ringEquiv (chartPolyRingEquiv hstd hL1 hT hc)

theorem isIntegrallyClosed_chartPolyRing (hstd : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hT : T.IsBlockTower F) {c : TowerChart F T}
    (hc : c.IsTowerChart) : IsIntegrallyClosed (chartPolyRing c) :=
  IsIntegrallyClosed.of_equiv (chartPolyRingEquiv hstd hL1 hT hc)

theorem isRegularLocalRing_chartLocalRing (hstd : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hT : T.IsBlockTower F) {c : TowerChart F T}
    (hc : c.IsTowerChart) : IsRegularLocalRing (chartLocalRing c) := by
  obtain ⟨q, hqp, hq⟩ := exists_prime_chartPolyRing_norm_lt_one hstd hc
  have := isRegularRing_chartPolyRing hstd hL1 hT hc
  let _ := (Subalgebra.inclusion (chartPolyRing_le_chartLocalRing c)).toRingHom.toAlgebra
  have := isLocalization_chartLocalRing hstd hc q hq
  have hR : IsRegularLocalRing (Localization.AtPrime q) :=
    IsRegularRing.isRegularLocalRing_localization q
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (chartLocalRing c)).toRingEquiv

theorem isIntegrallyClosed_chartLocalRing (hstd : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hT : T.IsBlockTower F) {c : TowerChart F T}
    (hc : c.IsTowerChart) : IsIntegrallyClosed (chartLocalRing c) := by
  obtain ⟨q, hqp, hq⟩ := exists_prime_chartPolyRing_norm_lt_one hstd hc
  have := isIntegrallyClosed_chartPolyRing hstd hL1 hT hc
  let _ := (Subalgebra.inclusion (chartPolyRing_le_chartLocalRing c)).toRingHom.toAlgebra
  have := isLocalization_chartLocalRing hstd hc q hq
  exact isIntegrallyClosed_of_isLocalization (chartLocalRing c) q.primeCompl q.primeCompl_le_nonZeroDivisors

end Loc

section Frac

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem chartPolyRing_le_chartFunctionField (c : TowerChart F T) : chartPolyRing c ≤ (chartFunctionField c).toSubalgebra :=
  IntermediateField.algebra_adjoin_le_adjoin k _

theorem chartLocalRing_le_chartFunctionField (c : TowerChart F T) : ∀ z ∈ chartLocalRing c, z ∈ chartFunctionField c := by
  rintro z ⟨a, ha, s, hs, -, rfl⟩
  exact div_mem (chartPolyRing_le_chartFunctionField c ha) (chartPolyRing_le_chartFunctionField c hs)

theorem exists_frac_chartLocalRing (c : TowerChart F T) :
    ∀ z ∈ chartFunctionField c, ∃ a ∈ chartLocalRing c, ∃ b ∈ chartLocalRing c, b ≠ 0 ∧ z * b = a := by
  intro z hz
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  by_cases hs0 : s = 0
  · refine ⟨0, (chartLocalRing c).zero_mem, 1, (chartLocalRing c).one_mem, one_ne_zero, ?_⟩
    rw [hs0, div_zero, zero_mul]
  · exact ⟨r, chartPolyRing_le_chartLocalRing c hr, s, chartPolyRing_le_chartLocalRing c hs, hs0, div_mul_cancel₀ r hs0⟩

theorem chartPolyRing_le_R (hC7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) :
    chartPolyRing c ≤ c.stageRing T.numBlocks := by
  rw [chartPolyRing_eq_adjoin, Algebra.adjoin_le_iff]
  rintro _ ⟨e, rfl⟩
  exact coord_mem_ring hc hC7 hT e

theorem mem_R_of_mem_chartLocalRing (hC7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) :
    ∀ z ∈ chartLocalRing c, z ∈ c.stageRing T.numBlocks := by
  rintro z ⟨a, ha, s, hs, hs1, rfl⟩
  obtain ⟨-, hH, -⟩ := (hC7 T hT c hc).2 T.numBlocks le_rfl
  rw [div_eq_mul_inv]
  exact mul_mem (chartPolyRing_le_R hC7 hT hc ha) (hH.1.2 s (chartPolyRing_le_R hC7 hT hc hs) hs1)

end Frac

section Fin

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
variable {K₀ : Type u} [Field K₀] [Algebra k K₀] {ι : K₀ →ₐ[k] Ω} {D₀ : Derivation k K₀ K₀}
  {ν₀ : AddValuation K₀ (WithTop ℝ)} {c : TowerChart F T} {G : Finset Ω}
  {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {γ : ℝ} {Φ₀ : Finset K₀}

theorem chartFunctionField_le_chartGaloisField (h5 : DescentStandingData ι D₀ ν₀ c G D γ Φ₀) :
    chartFunctionField c ≤ (chartGaloisField c).restrictScalars k := by
  rw [chartFunctionField, IntermediateField.adjoin_le_iff]
  rintro _ ((⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨p, rfl⟩)
  · exact mem_chartGaloisField_of_mem c (h5.isStandardFramedSetup.2.residueCoord_mem j)
  · exact (chartParamInField c i).2
  · obtain ⟨-, ζ, -, -, -, hp⟩ := chartGaloisAct_on_params h5.isStandardFramedSetup h5.valueGroupAndRankBounds h5.chartRingsRegularHenselisation h5.descentConditions AlgEquiv.refl
    exact (hp p).1

theorem isIntegral_chartFunctionField_of_mem_chartGaloisField (h5 : DescentStandingData ι D₀ ν₀ c G D γ Φ₀) :
    ∀ z ∈ chartGaloisField c, IsIntegral (chartFunctionField c) z := by
  intro z hz
  have hstd := h5.isStandardFramedSetup
  have : IsUltrametricDist Ω := hstd.1.2.1
  obtain ⟨hOL, -⟩ := (h5.chartRingsRegularHenselisation T h5.descentConditions.isTower c h5.descentConditions.isChart).2 T.numBlocks le_rfl
  obtain ⟨-, -, hfrac⟩ := finiteDimensional_isGalois_chartGaloisField hstd h5.valueGroupAndRankBounds h5.descentConditions
  have hzL : z ∈ T.stageField F T.numBlocks :=
    (IntermediateField.adjoin_le_iff.2 fun x hx => (hOL hx).1) (hfrac hz)
  have := TowerChart.L_le_relAlgClosure_coordField hstd h5.descentConditions.isTower h5.descentConditions.isChart T.numBlocks le_rfl hzL
  rw [mem_relAlgClosure_iff, ← chartFunctionField_eq_coordField] at this
  exact this

theorem exists_finiteDimensional_chartGaloisField_over_chartFunctionField (h5 : DescentStandingData ι D₀ ν₀ c G D γ Φ₀) :
    ∃ Kt : IntermediateField (chartFunctionField c) Ω, (Kt : Set Ω) = chartGaloisField c ∧
      FiniteDimensional (chartFunctionField c) Kt := by
  classical
  have hle := chartFunctionField_le_chartGaloisField h5
  refine ⟨IntermediateField.extendScalars hle, rfl, ?_⟩
  obtain ⟨hfin, -, -⟩ := finiteDimensional_isGalois_chartGaloisField h5.isStandardFramedSetup h5.valueGroupAndRankBounds h5.descentConditions
  obtain ⟨S0, hS0⟩ := h5.isStandardFramedSetup.1.2.2.fg
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := K) (M := chartGaloisField c)
  obtain ⟨Sf, hSf⟩ : ∃ Sf : Set Ω, Sf = ↑S0 ∪ Set.range (fun i => ((b i : chartGaloisField c) : Ω)) :=
    ⟨_, rfl⟩
  have hS0f : ∀ y ∈ (↑S0 : Set Ω), y ∈ Sf := fun y hy => by rw [hSf]; exact Or.inl hy
  have hbf : ∀ i, ((b i : chartGaloisField c) : Ω) ∈ Sf := fun i => by rw [hSf]; exact Or.inr ⟨i, rfl⟩
  have hSfin : Sf.Finite := by rw [hSf]; exact (S0.finite_toSet).union (Set.finite_range _)
  have : Finite Sf := hSfin.to_subtype
  have hint : ∀ x ∈ Sf, IsIntegral (chartFunctionField c) x := by
    rw [hSf]
    rintro x (hx | ⟨i, rfl⟩)
    · refine isIntegral_chartFunctionField_of_mem_chartGaloisField h5 x (mem_chartGaloisField_of_mem c ?_)
      rw [← hS0]; exact IntermediateField.subset_adjoin _ _ hx
    · exact isIntegral_chartFunctionField_of_mem_chartGaloisField h5 _ (b i).2
  have hFD : FiniteDimensional (chartFunctionField c) (IntermediateField.adjoin (chartFunctionField c) Sf) :=
    IntermediateField.finiteDimensional_adjoin hint
  have hKle : ∀ x ∈ K, x ∈ IntermediateField.adjoin (chartFunctionField c) Sf := by
    intro x hx
    have hx' : x ∈ IntermediateField.adjoin k (↑S0 : Set Ω) := by rw [hS0]; exact hx
    have h1 : IntermediateField.adjoin k (↑S0 : Set Ω) ≤
        (IntermediateField.adjoin (chartFunctionField c) Sf).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      exact IntermediateField.subset_adjoin (chartFunctionField c) Sf (hS0f y hy)
    exact h1 hx'
  have hle2 : IntermediateField.extendScalars hle ≤ IntermediateField.adjoin (chartFunctionField c) Sf := by
    intro z hz
    have hz' : z ∈ chartGaloisField c := hz
    have hmem : (⟨z, hz'⟩ : chartGaloisField c) ∈ Submodule.span K (Set.range b) := by
      rw [hb]; exact Submodule.mem_top
    suffices H : ∀ w ∈ Submodule.span K (Set.range b),
        ((w : chartGaloisField c) : Ω) ∈ IntermediateField.adjoin (chartFunctionField c) Sf from H _ hmem
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact IntermediateField.subset_adjoin (chartFunctionField c) Sf (hbf i)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      have e : ((a • x : chartGaloisField c) : Ω) = (a : Ω) * (x : Ω) := rfl
      rw [e]
      exact mul_mem (hKle _ a.2) hx
  exact Module.Finite.of_injective (IntermediateField.inclusion hle2).toLinearMap
    (IntermediateField.inclusion hle2).injective

end Fin

end Foliation.Curves.Local.Uniformization
