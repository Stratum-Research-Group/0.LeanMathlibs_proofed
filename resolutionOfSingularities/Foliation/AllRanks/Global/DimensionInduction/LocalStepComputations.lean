import Foliation.AllRanks.Global.DimensionInduction.GluingCompactPieces
import Foliation.AllRanks.Global.FoliationFreePatching.NormalizedBlowupOpens

universe u

namespace Foliation.AllRanks.Global.DimensionInduction

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep Statement.RationalCharts LocalGoodness Classical

section gen
variable {k L : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field L] [Algebra k L]

theorem exists_chart_principal_near_centre {W V : Model k L} {P β : IdealSheaf k L} (hW : IsNormalVariety W) (hP : IsCoherentIdeal W P) (hβ : IsCoherentIdeal W β)
    (hV : IsOpenSubspace V W) {c ξT : Subalgebra k L} (hc : c ∈ W) (hcξ : c ≤ ξT) (hξT : ξT ∈ V)
    {g₀ : L} (hg₀ : g₀ ≠ 0) (hPc : P c = spanIn c {g₀}) :
    ∃ (A : Subalgebra k L) (fπ g : L) (Sβ : Finset L), IsAffineChart A ∧ spec A ⊆ W ∧ c ∈ spec A ∧ ξT ∈ spec A ∧
      fπ ∈ A ∧ (∀ R ∈ spec A, P R = spanIn R {fπ}) ∧ (∀ b ∈ Sβ, b ∈ A) ∧
      (∀ R ∈ spec A, β R = spanIn R (Sβ : Set L)) ∧ g ∈ A ∧ IsUnitIn ξT g ∧ ∀ R ∈ spec A, IsUnitIn R g → R ∈ V := by
  obtain ⟨A₀, hA₀, hcA₀, hA₀W⟩ := (ChartProperties.normalVarietyProperties k).pt hW hc
  obtain ⟨S, hSfin, hSA, -, hPS⟩ := hP A₀ hA₀ hA₀W
  have hcloc : IsLocalSubalgebra c := FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hW hc
  obtain ⟨t, htS, ht0, hct⟩ := (ChartProperties.subalgebraSpectrumProperties k).gen_of_princ hcloc hg₀ ((hPS c hcA₀).symm.trans hPc)
  have hq : ∀ s ∈ S, s / t ∈ c := by
    intro s hs
    have hs' : s ∈ spanIn c {t} := by rw [← hct]; exact Submodule.subset_span hs
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hs'
    rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self ht0, mul_one]
    exact a.2
  obtain ⟨f₁, hf₁A, hf₁u, hf₁T⟩ := (ChartProperties.subalgebraSpectrumProperties k).spread hcA₀ (hSfin.image (fun s => s / t))
    (by rintro _ ⟨s, hs, rfl⟩; exact hq s hs)
  have hf₁0 : f₁ ≠ 0 := hf₁u.2.1
  obtain ⟨hA₁, hA₁spec⟩ := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA₀ hf₁A hf₁0
  have hA₀A₁ : A₀ ≤ away A₀ f₁ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hA₁W : spec (away A₀ f₁) ⊆ W := fun R hR => hA₀W (by rw [hA₁spec] at hR; exact hR.1)
  have hcA₁ : c ∈ spec (away A₀ f₁) := by rw [hA₁spec]; exact ⟨hcA₀, hf₁u⟩
  have hle_of : ∀ R ∈ spec (away A₀ f₁), away A₀ f₁ ≤ R := fun R hR => ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hR).2.1
  have htA₁ : t ∈ away A₀ f₁ := hA₀A₁ (hSA htS)
  have hPgen : ∀ R ∈ spec (away A₀ f₁), P R = spanIn R {t} := by
    intro R hR
    have hR₀ : R ∈ spec A₀ := by rw [hA₁spec] at hR; exact hR.1
    rw [hPS R hR₀]
    have hspan : Submodule.span R S = Submodule.span R {t} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        intro s hs
        have hst : s / t ∈ R := hle_of R hR (hf₁T ⟨s, hs, rfl⟩)
        have hs_eq : s = (⟨s / t, hst⟩ : R) • t := by
          rw [Subalgebra.smul_def, smul_eq_mul]
          show s = s / t * t
          rw [div_mul_cancel₀ s ht0]
        rw [hs_eq]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self t)
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.subset_span htS
    show (Submodule.span R S : Set L) = (Submodule.span R {t} : Set L)
    rw [hspan]
  have hξTW : ξT ∈ W := hV.1 hξT
  have hξTA₁ : ξT ∈ spec (away A₀ f₁) :=
    (ChartProperties.normalVarietyProperties k).chart_mem hW hA₁W hξTW ((hle_of c hcA₁).trans hcξ)
  obtain ⟨g, hgA, hgu, hgV⟩ := (ChartProperties.normalVarietyProperties k).basis hV hξT hA₁ hξTA₁
  have hg0 : g ≠ 0 := hgu.2.1
  have hgspec := ((ChartProperties.subalgebraSpectrumProperties k).away_chart hA₁ hgA hg0).2
  obtain ⟨Sb, hSbfin, hSbA, -, hβS⟩ := hβ (away A₀ f₁) hA₁ hA₁W
  refine ⟨away A₀ f₁, t, g, hSbfin.toFinset, hA₁, hA₁W, hcA₁, hξTA₁, htA₁, hPgen,
    fun b hb => hSbA (hSbfin.mem_toFinset.1 hb), fun R hR => ?_, hgA, hgu, fun R hR hu => hgV ?_⟩
  · rw [Set.Finite.coe_toFinset]; exact hβS R hR
  · rw [hgspec]; exact ⟨hR, hu⟩

theorem one_mem_of_one_mem_span_of_dominates {R R₀ : Subalgebra k L} (hR : IsLocalSubalgebra R) (hd : Dominates R R₀) {I : Set L}
    (hIR : I ⊆ R₀) (hI : spanIn R₀ I = I) (h1 : (1 : L) ∈ spanIn R I) : (1 : L) ∈ I := by
  by_contra hn
  have hsub : I ⊆ nonUnits R := fun f hf => hd.2 ⟨hIR hf, fun hu => hn (one_mem_of_mem_of_isUnitIn hI hf hu)⟩
  exact (Curves.GlobalStep.spanIn_subset_nonUnits hR le_rfl hsub h1).2 (Curves.GlobalStep.isUnitIn_one R)

theorem overCentre_of_overBad {X W W₁ : Model k L} {π β : IdealSheaf k L} (hXv : IsNormalVariety X) (hπ : IsCoherentIdeal X π)
    (hW : IsNormalVariety W) (hOWX : LiesOver W X) (hβ : IsCoherentIdeal W β) (hβπ : IsCosupportedIn W β (pullback X π)) (hW₁ : IsNormalVariety W₁)
    (hO : LiesOver W₁ W) {y : Subalgebra k L} (hy : y ∈ W₁) (hB : (1 : L) ∉ pullback W β y) : (1 : L) ∉ pullback X π y := by
  intro h1
  obtain ⟨R₀, hR₀, hd⟩ := hO y hy
  have hyloc := FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hW₁ hy
  have hPidl : IsCoherentIdeal W (pullback X π) := ((ChartProperties.idealSheafAxioms k).pull_idl hXv (FrameOfVariety.isOpenIn_self hW) hOWX hπ).1
  have heq : pullback X π y = spanIn y (pullback X π R₀) := by
    rw [← (ChartProperties.idealSheafAxioms k).pull_pull hXv hW hOWX hyloc ⟨R₀, hR₀, hd⟩, (ChartProperties.idealSheafAxioms k).pull_at hW hR₀ hyloc hd]
  rw [heq] at h1
  have h1R₀ : (1 : L) ∈ pullback X π R₀ :=
    one_mem_of_one_mem_span_of_dominates hyloc hd (FrameOfVariety.isCoherentIdeal_subset hW hPidl hR₀) (Seeing.spanIn_isCoherentIdeal_eq hW hPidl hR₀) h1
  obtain ⟨-, n, hn⟩ := hβπ R₀ hR₀ h1R₀
  rw [one_pow, Seeing.spanIn_isCoherentIdeal_eq hW hβ hR₀] at hn
  exact hB (Submodule.subset_span ⟨R₀, hR₀, hd, hn⟩)

theorem one_mem_innerBadIdeal {W W₁ V₁ : Model k L} {β : IdealSheaf k L} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β)
    (hW₁ : IsNormalVariety W₁) (hO : LiesOver W₁ W) {y₁ R : Subalgebra k L} (hy₁ : y₁ ∈ W₁)
    (hy₁B : (1 : L) ∉ pullback W β y₁) (hR : R ∈ W₁) (h1 : (1 : L) ∈ pullback W β R) :
    (1 : L) ∈ {f | f ∈ R ∧ ∀ R' ∈ W₁, R ≤ R' → R' ≤ y₁ → R' ∉ V₁ → f ∈ nonUnits R'} := by
  refine ⟨R.one_mem, fun R' _ hRR' hR'y _ => ?_⟩
  exfalso
  have hPidl : IsCoherentIdeal W₁ (pullback W β) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (FrameOfVariety.isOpenIn_self hW₁) hO hβ).1
  apply hy₁B
  rw [(ChartProperties.idealSheafAxioms k).gen hW₁ hPidl hR hy₁ (hRR'.trans hR'y)]
  exact Submodule.subset_span h1

theorem isCosupportedIn_innerBadIdeal {W W₁ V₁ : Model k L} {β : IdealSheaf k L} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β)
    (hW₁ : IsNormalVariety W₁) (hO : LiesOver W₁ W) {y₁ : Subalgebra k L} (hy₁ : y₁ ∈ W₁)
    (hy₁B : (1 : L) ∉ pullback W β y₁) :
    IsCosupportedIn W₁ (fun R => {f | f ∈ R ∧ ∀ R' ∈ W₁, R ≤ R' → R' ≤ y₁ → R' ∉ V₁ → f ∈ nonUnits R'}) (pullback W β) := by
  have hPidl : IsCoherentIdeal W₁ (pullback W β) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (FrameOfVariety.isOpenIn_self hW₁) hO hβ).1
  intro R hR f hf
  have hfR : f ∈ R := FrameOfVariety.isCoherentIdeal_subset hW₁ hPidl hR hf
  refine ⟨hfR, 1, ?_⟩
  rw [pow_one]
  refine Submodule.subset_span ⟨hfR, fun R' hR'W hRR' hR'y _ => ?_⟩
  have hgen := (ChartProperties.idealSheafAxioms k).gen hW₁ hPidl hR hR'W hRR'
  have hfR' : f ∈ pullback W β R' := by rw [hgen]; exact Submodule.subset_span hf
  have h1R' : (1 : L) ∉ pullback W β R' := by
    intro h1
    apply hy₁B
    rw [(ChartProperties.idealSheafAxioms k).gen hW₁ hPidl hR'W hy₁ hR'y]
    exact Submodule.subset_span h1
  refine ⟨FrameOfVariety.isCoherentIdeal_subset hW₁ hPidl hR'W hfR', fun hu => h1R' ?_⟩
  exact one_mem_of_mem_of_isUnitIn (Seeing.spanIn_isCoherentIdeal_eq hW₁ hPidl hR'W) hfR' hu

theorem isFrameBlowupModel_trans {W : Model k L} {β : IdealSheaf k L} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {J : IdealSheaf k L}
    (hJ : IsFrameSupportedIdeal W β J) {β₁ : IdealSheaf k L} (hβ₁I : IsCoherentIdeal (normalizedBlowup W J) β₁) (hβ₁ : IsCosupportedIn (normalizedBlowup W J) β₁ (pullback W β))
    {W₂ : Model k L} (h : IsFrameBlowupModel (normalizedBlowup W J) β₁ W₂) : IsFrameBlowupModel W β W₂ := by
  obtain ⟨J₁, ⟨hJ₁i, hJ₁c⟩, rfl⟩ := h
  have hW₁v : IsNormalVariety (normalizedBlowup W J) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).1
  have hO : LiesOver (normalizedBlowup W J) W := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).2.1.1
  have hPβ : IsCoherentIdeal (normalizedBlowup W J) (pullback W β) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (FrameOfVariety.isOpenIn_self hW₁v) hO hβ).1
  have hc : IsCosupportedIn (normalizedBlowup W J) J₁ (pullback W β) := FrameOfVariety.isCosupportedIn_trans hW₁v hβ₁I hJ₁i hPβ hJ₁c hβ₁
  obtain ⟨dd, J', hJ', heq, -, -⟩ := FoliationFreePatching.exists_extendedIdeal_of_blowup hW hβ hJ (FrameOfVariety.isOpenIn_self hW₁v) hJ₁i hc
  refine ⟨mulIdeal J J', FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hJ hJ', ?_⟩
  rw [heq]
  ext R'
  exact ⟨fun h => h.1, fun h => ⟨h, FoliationFreePatching.nbl_mulIdeal_over_left hW hJ.1 hJ'.1 R' h⟩⟩

theorem pow_div_pow_mem_of_eq_prod_mul {R : Subalgebra k L} {r : ℕ} {x' : Fin r → L} (hx : ∀ l, x' l ∈ R) {b c : L} (hc : c ∈ R)
    (hb : b = (∏ l, x' l) * c) (m₁ : ℕ) (l : Fin r) : b ^ m₁ / x' l ^ m₁ ∈ R := by
  rw [← div_pow]
  refine R.pow_mem ?_ m₁
  by_cases h0 : x' l = 0
  · rw [h0, div_zero]; exact R.zero_mem
  · rw [hb, ← Finset.mul_prod_erase Finset.univ x' (Finset.mem_univ l), mul_assoc, mul_div_cancel_left₀ _ h0]
    exact R.mul_mem (R.prod_mem (fun i _ => hx i)) hc

theorem pow_div_pow_monomial_mem {R : Subalgebra k L} {r : ℕ} {x' : Fin r → L} (hx : ∀ l, x' l ∈ R) {b c g u : L} (hc : c ∈ R)
    (hb : b = (∏ l, x' l) * c) (hu : u⁻¹ ∈ R) (eg : Fin r → ℕ) (hg : g = u * ∏ l, x' l ^ eg l) (hg0 : g ≠ 0)
    (m₁ : ℕ) : b ^ (m₁ * ∑ l, eg l) / g ^ m₁ ∈ R := by
  have hP0 : (∏ l, x' l ^ eg l) ≠ 0 := fun h => hg0 (by rw [hg, h, mul_zero])
  have hu0 : u ≠ 0 := fun h => hg0 (by rw [hg, h, zero_mul])
  have hpow : ∀ l, x' l ^ (m₁ * ∑ i, eg i) = (x' l ^ eg l) ^ m₁ * x' l ^ (m₁ * ((∑ i, eg i) - eg l)) := by
    intro l
    have h := Finset.single_le_sum (f := eg) (fun i _ => Nat.zero_le _) (Finset.mem_univ l)
    rw [← pow_mul, ← pow_add, mul_comm (eg l) m₁, ← mul_add, Nat.add_sub_cancel' h]
  have key : b ^ (m₁ * ∑ l, eg l) = g ^ m₁ *
      (c ^ (m₁ * ∑ l, eg l) * u⁻¹ ^ m₁ * ∏ l, x' l ^ (m₁ * ((∑ i, eg i) - eg l))) := by
    rw [hb, hg, mul_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    simp_rw [hpow, Finset.prod_mul_distrib]
    rw [inv_pow]
    field_simp
  rw [key, mul_div_cancel_left₀ _ (pow_ne_zero _ hg0)]
  exact R.mul_mem (R.mul_mem (R.pow_mem hc _) (R.pow_mem hu _)) (R.prod_mem (fun l _ => R.pow_mem (hx l) _))

end gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem ne_top_of_overBad [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {y : Subalgebra k K} (hy : ff.IsOverResidualLocus y) :
    y ≠ ⊤ := by
  rintro rfl
  apply hy
  refine Submodule.subset_span ⟨⊤, (ChartProperties.normalVarietyProperties k).top ff.isNormalVariety, ⟨le_rfl, subset_rfl⟩, Subalgebra.one_mem _,
    fun R' _ h1 h2 h3 => ?_⟩
  have hR' : R' = ⊤ := top_le_iff.1 h1
  rw [hR'] at h2 h3
  have hξ : ff.ξ = ⊤ := top_le_iff.1 h2
  exact absurd (hξ ▸ ff.mem_adaptedNbhd) h3

end Foliation.AllRanks.Global.DimensionInduction
