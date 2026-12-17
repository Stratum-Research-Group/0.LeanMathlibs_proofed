import Foliation.AllRanks.Global.LocalGoodness.ListMonotonicity
import Foliation.AllRanks.Global.LocalGoodness.PiGeneratorsAway
import Foliation.AllRanks.Global.JoinOfModels.GluingOfListedPiecesOfFrame

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => h hy) R.zero_mem
    (fun _ _ _ _ hy hz => R.add_mem hy hz) (fun r y _ hy => ?_) hx
  rw [Algebra.smul_def]
  exact R.mul_mem r.2 hy

theorem divisorAdd_eq_spanIn_mul {D D' : IdealSheaf k K} {R : Subalgebra k K} {x y : K} (hD : D R = spanIn R {x})
    (hD' : D' R = spanIn R {y}) : divisorAdd D D' R = spanIn R {x * y} := by
  unfold divisorAdd
  rw [hD, hD']
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨u, hu, v, hv, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have : (a • x) * (b • y) = (a * b) • (x * y) := by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]; ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨x, Submodule.subset_span rfl, y, Submodule.subset_span rfl, rfl⟩

theorem divisorNsmul_eq_spanIn_pow {D : IdealSheaf k K} {R : Subalgebra k K} {g : K} (hD : D R = spanIn R {g}) :
    ∀ C, divisorNsmul D C R = spanIn R {g ^ C}
  | 0 => by rw [pow_zero]; rfl
  | C + 1 => by
    show divisorAdd (divisorNsmul D C) D R = _
    rw [divisorAdd_eq_spanIn_mul (divisorNsmul_eq_spanIn_pow hD C) hD, pow_succ]

theorem pull_eq_spanIn_one_of_one_mem {W : Model k K} {J : IdealSheaf k K} {R : Subalgebra k K} (hJ : ∀ R' ∈ W, J R' ⊆ R')
    (h1 : (1 : K) ∈ pullback W J R) : pullback W J R = spanIn R {1} := by
  unfold pullback at h1 ⊢
  unfold spanIn at h1 ⊢
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨R₀, hR₀, hd, hf⟩
    have hfR : f ∈ R := hd.1 (hJ R₀ hR₀ hf)
    have : f = (⟨f, hfR⟩ : R) • (1 : K) := by rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact h1

theorem pull_subset_self {W : Model k K} {J : IdealSheaf k K} {R : Subalgebra k K} (hJ : ∀ R' ∈ W, J R' ⊆ R') :
    pullback W J R ⊆ R := by
  apply spanIn_subset_of_subset
  rintro f ⟨R₀, hR₀, hd, hf⟩
  exact hd.1 (hJ R₀ hR₀ hf)

theorem β_subset_self (ff : FrameData K F X π) : ∀ R' ∈ ff.model, ff.β R' ⊆ R' := fun _ _ _ hf => hf.1

theorem isDivisorZeroAt_pull_β_of_not_overB (ff : FrameData K F X π) {R : Subalgebra k K} (h : ¬ ff.IsOverResidualLocus R) :
    IsDivisorZeroAt (pullback ff.model ff.β) R :=
  pull_eq_spanIn_one_of_one_mem (β_subset_self ff) (not_not.1 h)

theorem effectiveList_divisor_castAdd (La : DivisorList k K) (D₀ : IdealSheaf k K) (C : ℕ) (a : Fin La.length) :
    (effectiveList La D₀ C).divisor (Fin.castAdd La.length a) = divisorAdd (La.divisor a) (divisorNsmul D₀ C) := by
  show Fin.append (fun a => divisorAdd (La.divisor a) (divisorNsmul D₀ C)) (fun _ => D₀) (Fin.castAdd La.length a) = _
  exact Fin.append_left _ _ a

theorem effectiveList_divisor_natAdd (La : DivisorList k K) (D₀ : IdealSheaf k K) (C : ℕ) (a : Fin La.length) :
    (effectiveList La D₀ C).divisor (Fin.natAdd La.length a) = D₀ := by
  show Fin.append (fun a => divisorAdd (La.divisor a) (divisorNsmul D₀ C)) (fun _ => D₀) (Fin.natAdd La.length a) = _
  exact Fin.append_right _ _ a

theorem effectiveList_order_castAdd (La : DivisorList k K) (D₀ : IdealSheaf k K) (C : ℕ) (a : Fin La.length) :
    (effectiveList La D₀ C).order (Fin.castAdd La.length a) = La.order a := by
  show Fin.append La.order La.order (Fin.castAdd La.length a) = _
  exact Fin.append_left _ _ a

theorem effectiveList_order_natAdd (La : DivisorList k K) (D₀ : IdealSheaf k K) (C : ℕ) (a : Fin La.length) :
    (effectiveList La D₀ C).order (Fin.natAdd La.length a) = La.order a := by
  show Fin.append La.order La.order (Fin.natAdd La.length a) = _
  exact Fin.append_right _ _ a

theorem exists_chart_principal_two [Desingularization.PerfectBaseField k] {V : Model k K} {D D' : IdealSheaf k K} (hD : IsCartierOn V D) (hD' : IsCartierOn V D')
    {R : Subalgebra k K} (hR : R ∈ V) : ∃ A, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V ∧ ∃ x : K, x ≠ 0 ∧ ∃ y : K,
      y ≠ 0 ∧ ∀ R' ∈ spec A, D R' = spanIn R' {x} ∧ D' R' = spanIn R' {y} := by
  obtain ⟨A₁, hA₁, hRA₁, hA₁V, x, hx0, hx⟩ := hD R hR
  obtain ⟨A₂, hA₂, hRA₂, -, y, hy0, hy⟩ := hD' R hR
  have hO : IsOpenSubspace (spec A₁ ∩ spec A₂) (spec A₁) :=
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).inter (isOpenIn_spec_self hA₁) (isOpenIn_spec_self hA₂)
  obtain ⟨A₃, hA₃, hR₃, hA₃s⟩ := hO.2 R ⟨hRA₁, hRA₂⟩
  exact ⟨A₃, hA₃, hR₃, fun R' hR' => hA₁V (hA₃s hR').1, x, hx0, y, hy0,
    fun R' hR' => ⟨hx R' (hA₃s hR').1, hy R' (hA₃s hR').2⟩⟩

theorem isCartierOn_pull_β (hS : FoliationSetting K F X π) (hβI : JoinOfModels.FrameReducedIdealIsIdeal.{u}) (ff : FrameData K F X π)
    {V : Model k K} (hV : ff.IsFrameOpen V)
    (hprinc : ∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback ff.model ff.β R = spanIn R {g}) :
    IsCartierOn V (pullback ff.model ff.β) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  intro R hR
  obtain ⟨WV, hWV, hVWV, hdom⟩ := exists_ambientVariety_of_isFrameOpen ff hV
  obtain ⟨A₁, hA₁, hRA₁, hA₁V⟩ := exists_chart_of_isFrameOpen ff hV hR
  have hOver : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (spec A₁) ff.model := fun R' hR' => hdom R' (hVWV.1 (hA₁V hR'))
  obtain ⟨S, hSfin, hSA, -, hSgen⟩ :=
    ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_idl ff.isNormalVariety (isOpenIn_spec_self hA₁) hOver (hβI k E K F X π hS ff)).1 A₁ hA₁
      subset_rfl
  obtain ⟨g, hg0, hg⟩ := hprinc R hR
  have hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := isLocalSubalgebra_of_mem_variety hWV (hVWV.1 hR)
  obtain ⟨t, htS, ht0, hteq⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_generator_mem_of_spanIn_eq_singleton k hRl hg0 ((hSgen R hRA₁).symm.trans hg)
  have hcoef : ∀ s : S, ∃ r : R, r • t = (s : K) := by
    intro s
    have hs : (s : K) ∈ spanIn R S := Submodule.subset_span s.2
    rw [hteq] at hs
    exact Submodule.mem_span_singleton.1 hs
  choose r hr using hcoef
  haveI : Finite S := hSfin.to_subtype
  obtain ⟨f, hfA, hfU, hTf⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_isUnitIn_subset_away k hRA₁ (Set.finite_range (fun s : S => ((r s : R) : K)))
    (by rintro _ ⟨s, rfl⟩; exact (r s).2)
  have hf0 : f ≠ 0 := hfU.2.1
  obtain ⟨hAc, hAsp⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hA₁ hfA hf0
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A₁ f, hAc, ?_, ?_, t, ht0, fun R' hR' => ?_⟩
  · rw [hAsp]; exact ⟨hRA₁, hfU⟩
  · intro R' hR'
    rw [hAsp] at hR'
    exact hA₁V hR'.1
  · have hR'1 : R' ∈ spec A₁ := by rw [hAsp] at hR'; exact hR'.1
    rw [hSgen R' hR'1]
    unfold spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro s hs
      have hrs : ((r ⟨s, hs⟩ : R) : K) ∈ R' :=
        Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR' (hTf ⟨⟨s, hs⟩, rfl⟩)
      have : s = (⟨_, hrs⟩ : R') • t := by
        rw [Algebra.smul_def]
        have := hr ⟨s, hs⟩
        rw [Algebra.smul_def] at this
        exact this.symm
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span htS

theorem isFrameList_effectiveList [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    (hL : IsFrameList ff V La) (hCart : IsCartierOn V (pullback ff.model ff.β)) (C : ℕ) :
    IsFrameList ff V (effectiveList La (pullback ff.model ff.β) C) := by
  refine ⟨hL.1, fun j => ?_⟩
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · rw [effectiveList_divisor_castAdd, effectiveList_order_castAdd]
    refine ⟨fun R hR => ?_, fun R hR hnot => ?_, (hL.2 a).2.2⟩
    · obtain ⟨A, hA, hRA, hAV, x, hx0, y, hy0, hxy⟩ := exists_chart_principal_two (hL.2 a).1 hCart hR
      exact ⟨A, hA, hRA, hAV, x * y ^ C, mul_ne_zero hx0 (pow_ne_zero _ hy0), fun R' hR' =>
        divisorAdd_eq_spanIn_mul (hxy R' hR').1 (divisorNsmul_eq_spanIn_pow (hxy R' hR').2 C)⟩
    · show divisorAdd (La.divisor a) (divisorNsmul (pullback ff.model ff.β) C) R = spanIn R {1}
      rw [divisorAdd_eq_spanIn_mul ((hL.2 a).2.1 R hR hnot) (divisorNsmul_eq_spanIn_pow (isDivisorZeroAt_pull_β_of_not_overB ff hnot) C), one_pow, mul_one]
  · rw [effectiveList_divisor_natAdd, effectiveList_order_natAdd]
    exact ⟨hCart, fun R _ hnot => isDivisorZeroAt_pull_β_of_not_overB ff hnot, (hL.2 a).2.2⟩

theorem listDominatesAt_effectiveList [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    (hL : IsFrameList ff V La) (hCart : IsCartierOn V (pullback ff.model ff.β)) (C : ℕ) {y : Subalgebra k K} (hy : y ∈ V) :
    ListDominatesAt V La (effectiveList La (pullback ff.model ff.β) C) y := by
  have hCall : ∀ i, IsCartierOn V (Fin.append La.divisor (fun _ : Fin 1 => pullback ff.model ff.β) i) := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact (hL.2 a).1
    · rw [Fin.append_right]; exact hCart
  obtain ⟨A, hA, hyA, hAV, hs⟩ := exists_chart_principal_divisors (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) _ hCall (exists_chart_of_isFrameOpen ff hL.1 hy)
    Finset.univ
  choose q hq using fun i => hs i (Finset.mem_univ i)
  let h : Fin La.length → K := fun a => q (Fin.castAdd 1 a)
  let g : K := q (Fin.natAdd La.length 0)
  have hh : ∀ a, h a ≠ 0 ∧ ∀ R ∈ spec A, La.divisor a R = spanIn R {h a} := by
    intro a
    have := hq (Fin.castAdd 1 a)
    rw [Fin.append_left] at this
    exact this
  have hg : g ≠ 0 ∧ ∀ R ∈ spec A, pullback ff.model ff.β R = spanIn R {g} := by
    have := hq (Fin.natAdd La.length 0)
    rw [Fin.append_right] at this
    exact this
  let h'' : Fin (La.length + La.length) → K := Fin.append (fun a => h a * g ^ C) (fun _ => g)
  have htr : IsTrivializedAffine V La A h := ⟨hA, hAV, hh⟩
  have htr'' : IsTrivializedAffine V (effectiveList La (pullback ff.model ff.β) C) A h'' := by
    refine ⟨hA, hAV, fun j => ?_⟩
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp only [h'', Fin.append_left]
      rw [effectiveList_divisor_castAdd]
      exact ⟨mul_ne_zero (hh a).1 (pow_ne_zero _ hg.1), fun R hR =>
        divisorAdd_eq_spanIn_mul ((hh a).2 R hR) (divisorNsmul_eq_spanIn_pow (hg.2 R hR) C)⟩
    · simp only [h'', Fin.append_right]
      rw [effectiveList_divisor_natAdd]
      exact hg
  refine ⟨A, hyA, h, h'', htr, htr'', fun a => ⟨1, le_rfl, Fin.append (fun b => if b = a then (1 : ℤ) else 0)
    (fun b => if b = a then -(C : ℤ) else 0), fun R _ => ?_, fun b => ?_⟩⟩
  · have hprod : ∏ b, h'' b ^ (Fin.append (fun b => if b = a then (1 : ℤ) else 0)
        (fun b => if b = a then -(C : ℤ) else 0) : Fin (La.length + La.length) → ℤ) b = h a := by
      rw [Fin.prod_univ_add]
      simp only [h'', Fin.append_left, Fin.append_right]
      rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp),
        Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp), if_pos rfl, if_pos rfl, zpow_one, zpow_neg,
        zpow_natCast, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg.1), mul_one]
    refine congrArg (fun x => spanIn R {x}) ?_
    rw [pow_one]
    exact hprod.symm
  · refine Fin.addCases (fun b => ?_) (fun b => ?_) b
    · rw [Fin.append_left, effectiveList_order_castAdd]
      split_ifs with hb
      · subst hb; exact ⟨1, by push_cast; ring⟩
      · simp
    · rw [Fin.append_right, effectiveList_order_natAdd]
      split_ifs with hb
      · subst hb; exact ⟨-(C : ℤ), by push_cast; ring⟩
      · simp

variable (K F X π) in

def EffectiveListEventually : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K), IsFrameList ff V La →
    (∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback ff.model ff.β R = spanIn R {g}) → IsCartierOn V (pullback ff.model ff.β) →
    ∃ C₀ : ℕ, ∀ C, C₀ ≤ C → ∀ a, ∀ R ∈ V, divisorAdd (La.divisor a) (divisorNsmul (pullback ff.model ff.β) C) R ⊆ (R : Set K)

theorem effectiveListIsListedPiece_of_dominates_eventually (hβI : JoinOfModels.FrameReducedIdealIsIdeal.{u}) (hmono : ListedPieceOfDominates K F X π) (heff : EffectiveListEventually K F X π) :
    EffectiveListIsListedPiece K F X π := by
  intro hS ff V La hP hprinc
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hCart : IsCartierOn V (pullback ff.model ff.β) := isCartierOn_pull_β hS hβI ff hP.1.1 hprinc
  obtain ⟨C₀, hC₀⟩ := heff hS ff V La hP.1 hprinc hCart
  refine ⟨C₀, fun C hC => ?_⟩
  have hList := isFrameList_effectiveList ff hP.1 hCart C
  have hdom : ∀ y ∈ V, ListDominatesAt V La (effectiveList La (pullback ff.model ff.β) C) y := fun y hy =>
    listDominatesAt_effectiveList ff hP.1 hCart C hy
  refine ⟨hList, fun j R hR => ?_, hdom, hmono hS ff V La _ hP hList hdom⟩
  revert R
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · intro R hR; rw [effectiveList_divisor_castAdd]; exact hC₀ C hC a R hR
  · intro R _; rw [effectiveList_divisor_natAdd]; exact pull_subset_self (β_subset_self ff)

end Foliation.AllRanks.Global.LocalGoodness
