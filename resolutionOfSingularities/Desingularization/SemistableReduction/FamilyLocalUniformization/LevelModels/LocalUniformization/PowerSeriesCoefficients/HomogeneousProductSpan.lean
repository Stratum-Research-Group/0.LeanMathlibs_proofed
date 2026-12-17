import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PrincipalAffineChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HomogeneousPartsOfSubalgebras
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ}

theorem set_pow_finite {S : Set K} (h : S.Finite) : ∀ n : ℕ, (S ^ n).Finite
  | 0 => by rw [pow_zero]; exact Set.finite_one
  | n + 1 => by rw [pow_succ]; exact (set_pow_finite h n).mul h

theorem isHomogeneous_of_mem_set_pow {G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading vk K j} {S : Set K} (h : ∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f) : ∀ n : ℕ, ∀ f ∈ S ^ n, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f
  | 0 => fun f hf => by rw [pow_zero, Set.mem_one] at hf; rw [hf]; exact ⟨0, G.one⟩
  | n + 1 => fun f hf => by
    rw [pow_succ] at hf
    obtain ⟨a, ha, b, hb, rfl⟩ := hf
    obtain ⟨l, hl⟩ := isHomogeneous_of_mem_set_pow h n a ha
    obtain ⟨l', hl'⟩ := h b hb
    exact ⟨l + l', G.mul _ _ _ _ hl hl'⟩

def homogeneousProductSpan (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading vk K j) (A : Subalgebra vk.integer K) (T : Set K) (wt : K → Fin j → ℤ) (l : Fin j → ℤ) :
    Submodule vk.integer K :=
  Submodule.span vk.integer {y | ∃ t ∈ T, ∃ e ∈ A, e ∈ G.pc (l - wt t) ∧ y = e * t}

theorem mem_component_of_mem_homogeneousProductSpan (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading vk K j) {A : Subalgebra vk.integer K} {T : Set K} {wt : K → Fin j → ℤ}
    (hT : ∀ t ∈ T, t ∈ G.pc (wt t)) (l : Fin j → ℤ) {x : K} (hx : x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.homogeneousProductSpan G A T wt l) : x ∈ G.pc l := by
  have hle : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.homogeneousProductSpan G A T wt l ≤ (G.pc l).restrictScalars vk.integer := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨t, ht, e, -, he, rfl⟩
    have := G.mul _ _ e t he (hT t ht)
    rw [sub_add_cancel] at this
    exact this
  exact hle hx

theorem mul_mem_homogeneousProductSpan (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading vk K j) {A : Subalgebra vk.integer K} {T : Set K} {wt : K → Fin j → ℤ} {m l : Fin j → ℤ}
    {r y : K} (hr : r ∈ A) (hrm : r ∈ G.pc m) (hy : y ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.homogeneousProductSpan G A T wt l) : r * y ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.homogeneousProductSpan G A T wt (m + l) := by
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.homogeneousProductSpan at hy ⊢
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, ht, e, he, hem, rfl⟩ := hy
    refine Submodule.subset_span ⟨t, ht, r * e, A.mul_mem hr he, ?_, (mul_assoc _ _ _).symm⟩
    have := G.mul _ _ r e hrm hem
    rw [← add_sub_assoc] at this
    exact this
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

theorem mem_iSup_homogeneousProductSpan_of_mem_span (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading vk K j) {A : Subalgebra vk.integer K} {T : Set K} {wt : K → Fin j → ℤ} (hA : G.IsHomogeneousSubalgebra A)
    {x : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T) : x ∈ ⨆ l, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.homogeneousProductSpan G A T wt l := by
  have hx' : x ∈ Submodule.span A T := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem t ht =>
    refine Submodule.mem_iSup_of_mem (wt t) (Submodule.subset_span ⟨t, ht, 1, A.one_mem, ?_, (one_mul t).symm⟩)
    rw [sub_self]; exact G.one
  | zero => exact zero_mem _
  | add y z _ _ h1 h2 => exact add_mem h1 h2
  | smul r y _ h =>
    have hr : (r : K) ∈ ⨆ l, (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule A := hA r.2
    rw [Subalgebra.smul_def, smul_eq_mul]
    refine Submodule.iSup_induction (motive := fun a => a * y ∈ ⨆ l, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.homogeneousProductSpan G A T wt l) _ hr ?_ (by simp) ?_
    · intro m a ha
      obtain ⟨ha1, ha2⟩ := Submodule.mem_inf.mp ha
      refine Submodule.iSup_induction (motive := fun y => a * y ∈ ⨆ l, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.homogeneousProductSpan G A T wt l) _ h ?_ (by simp) ?_
      · intro l y hy
        exact Submodule.mem_iSup_of_mem (m + l) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.mul_mem_homogeneousProductSpan G ha2 ha1 hy)
      · intro b c hb hc; rw [mul_add]; exact add_mem hb hc
    · intro a b ha hb; rw [add_mul]; exact add_mem ha hb

theorem mem_homogeneousProductSpan_of_mem_span_of_mem_component (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading vk K j) {A : Subalgebra vk.integer K} {T : Set K} {wt : K → Fin j → ℤ} (hA : G.IsHomogeneousSubalgebra A)
    (hT : ∀ t ∈ T, t ∈ G.pc (wt t)) {x : K} {n : Fin j → ℤ} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T) (hn : x ∈ G.pc n) :
    x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.homogeneousProductSpan G A T wt n := by
  classical
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).mp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.mem_iSup_homogeneousProductSpan_of_mem_span G (wt := wt) hA hx)
  have hsum' : ∑ l ∈ f.support, f l = x := hsum
  have key := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties.eq_zero_of_sum_component_eq_zero G (insert n f.support) (fun l => f l - if l = n then x else 0)
    (fun l _ => Submodule.sub_mem _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.mem_component_of_mem_homogeneousProductSpan G hT l (hf l)) (by
      split_ifs with h
      · rw [h]; exact hn
      · exact zero_mem _))
    (by
      have h2 : ∑ l ∈ insert n f.support, f l = ∑ l ∈ f.support, f l :=
        (Finset.sum_subset (Finset.subset_insert _ _) fun l _ hl => Finsupp.notMem_support_iff.mp hl).symm
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self _ _), h2, hsum', sub_self])
  have h3 := key n (Finset.mem_insert_self _ _)
  simp only [if_true, sub_eq_zero] at h3
  rw [← h3]; exact hf n

theorem exists_homogeneous_generators_integralClosureIdeal (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties vk) (hIc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties vk) (hII : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureIdealInvariant vk) {G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading vk K j}
    {E : Subalgebra vk.integer K} (hE : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart E) (hEi : G.IsHomogeneousSubalgebra E) {I : Set K} (hIf : I.Finite) (hIE : I ⊆ E)
    (hIh : ∀ f ∈ I, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f) (hI0 : ∃ f ∈ I, f ≠ 0) :
    ∃ H : Set K, H.Finite ∧ H ⊆ E ∧ (∀ f ∈ H, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal E I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span E H := by
  have hgen : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn E (fun R => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I) I := ⟨hIE, fun _ _ => rfl⟩
  have hIdl : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec E) (fun R => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I) := hI.loc fun R hR => ⟨E, I, hE, hR, hIf, hgen, hI0⟩
  have hInv : G.IsHomogeneousIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec E) (fun R => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I) := hI.inv_loc fun R hR => ⟨E, I, hE, hEi, hR, hgen, hIh⟩
  obtain ⟨H, hHf, hHg, hHh, -, -⟩ := hI.inv_fin (hIc.idl hIdl) (hII hIdl hInv) hE hEi subset_rfl
  refine ⟨H, hHf, hHg.1, hHh, ?_⟩
  rw [← (hI.sec_gen hHg).1]
  ext f
  constructor
  · intro hf
    refine ⟨(hIc.sub hE.2.2 hIE hf).1, fun R hR => ?_⟩
    show f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I)
    rw [hIc.span.2.1]
    exact hIc.mono ((hB.spec_iff.mp hR).2).1 (fun g hg => hIc.span.2.2.1 (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.subset_span _ _ hg)) hf
  · rintro ⟨-, hf⟩
    rw [hIc.val]
    intro O hO hEO
    obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hB.centre (hB.val hO).1 hEO
    have h1 : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R I) := hf R hR
    rw [hIc.span.2.1] at h1
    exact hIc.val.1 h1 O hO hdom.1
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_finite_span_eq_preimage_span_homogeneous (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties vk) {i : K →ₐ[k] K'} {μ : K'} {G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading vk K' 1}
    (hG : ∀ l, (G.pc l : Set K') = {x | Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasWeight i μ (l 0) x})
    {D : Subalgebra vk.integer K} {E : Subalgebra vk.integer K'} (hEi : G.IsHomogeneousSubalgebra E)
    (hDE : ∀ d ∈ D, i d ∈ E) (hEc : ∀ y, i y ∈ E → y ∈ D)
    (hfin : ∀ l : ℤ, ∃ S : Set K', S.Finite ∧ S ⊆ E ∧ (∀ f ∈ S, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasWeight i μ l f) ∧
      ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec E, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' {f | f ∈ R' ∧ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasWeight i μ l f} = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' S)
    {H : Set K'} (hHf : H.Finite) (hHE : H ⊆ E) (hHh : ∀ f ∈ H, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f) :
    ∃ T : Set K, T.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span D T = {d | d ∈ D ∧ i d ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span E H} := by
  classical
  choose Sl hSf hSpanEq hSw hSs using hfin
  have hEl : ∀ (l : ℤ) (e : K'), e ∈ E → Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasWeight i μ l e → e ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span E (Sl l) := by
    intro l e he hw
    have hgen : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn E (fun R => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Sl l)) (Sl l) := ⟨hSpanEq l, fun _ _ => rfl⟩
    rw [← (hI.sec_gen hgen).1]
    refine ⟨he, fun R' hR' => ?_⟩
    show e ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' (Sl l)
    rw [← hSs l R' hR']
    exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.subset_span _ _ ⟨((hB.spec_iff.mp hR').2).1 he, hw⟩
  have hw0 : ∀ x : K', x ∈ G.pc 0 → ∃ y : K, x = i y := by
    intro x hx
    obtain ⟨y, hy⟩ := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.mem_component_iff hG).1 hx
    exact ⟨y, by rw [hy]; simp⟩
  choose! wt hwt using hHh
  let P : Set K' := ⋃ h ∈ H, (fun s => s * h) '' Sl ((0 - wt h) 0)
  have hPf : P.Finite := hHf.biUnion fun h _ => (hSf _).image _
  have hPm : ∀ h ∈ H, ∀ s ∈ Sl ((0 - wt h) 0), s * h ∈ P := fun h hh s hs =>
    Set.mem_iUnion₂.2 ⟨h, hh, s, hs, rfl⟩
  refine ⟨i ⁻¹' P, hPf.preimage i.injective.injOn, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h, hh, s, hs, hsy⟩ := Set.mem_iUnion₂.1 hy
      have e : i y = s * h := hsy.symm
      have h1 : i y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span E H := by rw [e]; exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.mul_mem_span (hSpanEq _ hs) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.subset_span _ _ hh)
      exact ⟨hEc y (by rw [e]; exact mul_mem (hSpanEq _ hs) (hHE hh)), h1⟩
    | zero => exact ⟨zero_mem _, by rw [map_zero]; exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.zero_mem_span⟩
    | add y z _ _ hy hz => exact ⟨add_mem hy.1 hz.1, by rw [map_add]; exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.add_mem_span hy.2 hz.2⟩
    | smul r y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact ⟨mul_mem r.2 hy.1, by rw [map_mul]; exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.mul_mem_span (hDE _ r.2) hy.2⟩
  · rintro d ⟨-, hdH⟩
    let Z : Submodule vk.integer K' :=
      ((Submodule.span D (i ⁻¹' P)).restrictScalars vk.integer).map (i.restrictScalars vk.integer).toLinearMap
    have hZ : ∀ d' : K, d' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span D (i ⁻¹' P) → i d' ∈ Z := fun d' h => Submodule.mem_map.2 ⟨d', h, rfl⟩
    have step : ∀ h ∈ H, ∀ e ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.homogeneousProductSpan G E (Sl ((0 - wt h) 0)) (fun _ => 0 - wt h) (0 - wt h), e * h ∈ Z := by
      intro h hh e he
      unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.homogeneousProductSpan at he
      induction he using Submodule.span_induction with
      | mem e he =>
        obtain ⟨s, hs, a, haE, ham, rfl⟩ := he
        have ham0 : a ∈ G.pc 0 := by simpa using ham
        obtain ⟨a', rfl⟩ := hw0 a ham0
        have hsh : s * h ∈ G.pc 0 := by
          have := G.mul _ _ s h ((Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.mem_component_iff hG).2 (hSw _ s hs)) (hwt h hh)
          rw [sub_add_cancel] at this
          exact this
        obtain ⟨t, ht⟩ := hw0 _ hsh
        have htP : t ∈ i ⁻¹' P := by show i t ∈ P; rw [← ht]; exact hPm h hh s hs
        have := hZ (a' * t) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.mul_mem_span (hEc a' haE) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.subset_span _ _ htP))
        rw [map_mul, ← ht, ← mul_assoc] at this
        exact this
      | zero => rw [zero_mul]; exact zero_mem _
      | add y z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
      | smul c y _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h1
    have h0 : i d ∈ G.pc 0 := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.mem_component_iff hG).2 ⟨d, by simp⟩
    have h1 : i d ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.homogeneousProductSpan G E H wt 0 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.mem_homogeneousProductSpan_of_mem_span_of_mem_component G hEi hwt hdH h0
    have hle : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.homogeneousProductSpan G E H wt 0 ≤ Z := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨h, hh, e, heE, hem, rfl⟩
      exact step h hh e (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts.mem_homogeneousProductSpan_of_mem_span_of_mem_component G hEi (wt := fun _ => 0 - wt h) (fun s hs => (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.mem_component_iff hG).2 (hSw _ s hs))
        (hEl _ e heE ((Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts.mem_component_iff hG).1 hem)) hem)
    obtain ⟨d', hd', hdd⟩ := Submodule.mem_map.1 (hle h1)
    have : d' = d := i.injective hdd
    rw [← this]; exact hd'
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.NormalizedCharts
