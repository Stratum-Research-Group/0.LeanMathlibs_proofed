import Foliation.AllRanks.Local.Slicing.GoodAtSlicePrimes

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section LieSpan

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

theorem derivation_lie_smul_left' (a : A) (X Y : Derivation k A A) : ⁅a • X, Y⁆ = a • ⁅X, Y⁆ - (Y a) • X := by
  ext f
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.sub_apply,
    Derivation.leibniz]
  ring

theorem derivation_lie_smul_right (a : A) (X Y : Derivation k A A) : ⁅X, a • Y⁆ = a • ⁅X, Y⁆ + (X a) • Y := by
  ext f
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.add_apply,
    Derivation.leibniz]
  ring

theorem lie_mem_span_of_lie_mem_span (S : Set (Derivation k A A)) (h : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ Submodule.span A S) :
    ∀ x ∈ Submodule.span A S, ∀ y ∈ Submodule.span A S, ⁅x, y⁆ ∈ Submodule.span A S := by
  have step1 : ∀ y ∈ S, ∀ x ∈ Submodule.span A S, ⁅x, y⁆ ∈ Submodule.span A S := by
    intro y hy x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx y hy
    | zero => simp
    | add x x' _ _ h1 h2 => rw [add_lie]; exact Submodule.add_mem _ h1 h2
    | smul a x hx h1 =>
      rw [derivation_lie_smul_left']
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hx)
  intro x hx y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact step1 y hy x hx
  | zero => simp
  | add y y' _ _ h1 h2 => rw [lie_add]; exact Submodule.add_mem _ h1 h2
  | smul a y hy h1 =>
    rw [derivation_lie_smul_right]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hy)

end LieSpan

section Split

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} (P : SliceChoices D) {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart}
  (hc : IsCompletionMap P.chart cmp) {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh)
  {uth : ChartCompletion P.chart} (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω)

include hP hc hVh hu in

theorem lie_mem_completedSliceTangentDerivations : ∀ x ∈ P.completedSliceTangentDerivations cmp, ∀ y ∈ P.completedSliceTangentDerivations cmp, ⁅x, y⁆ ∈ P.completedSliceTangentDerivations cmp := by
  apply lie_mem_span_of_lie_mem_span
  rintro _ ⟨θ₁, h₁, hW₁⟩ _ ⟨θ₂, h₂, hW₂⟩
  apply Submodule.subset_span
  refine ⟨⁅θ₁, θ₂⁆, lie_mem_sliceTangentDerivations P hP θ₁ h₁ θ₂ h₂, ?_⟩
  exact isCompletionDerivationExtension_lie P (sliceTangentDerivations_apply_mem_chartRing P hP h₁) (sliceTangentDerivations_apply_mem_chartRing P hP h₂) hW₁ hW₂

include hP hc hVh hu in
theorem lie_mem_flowInvariantDerivations {Y₁ Y₂ : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (h₁ : Y₁ ∈ P.flowInvariantDerivations cmp Vh) (h₂ : Y₂ ∈ P.flowInvariantDerivations cmp Vh) :
    ⁅Y₁, Y₂⁆ ∈ P.flowInvariantDerivations cmp Vh := by
  refine ⟨lie_mem_completedSliceTangentDerivations P hP hc hVh hu _ h₁.1 _ h₂.1, ?_⟩
  rw [leibniz_lie, h₁.2, h₂.2, zero_lie, lie_zero, add_zero]

variable {P hP hc hVh hu}

theorem localizedDerivation_mem_span {S : Set (Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))} {Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)}
    (hY : Y ∈ Submodule.span (ChartCompletion P.chart) S) :
    localizedDerivation (RingHom.ker epsh) Y ∈ Submodule.span (localizedCompletion P.chart epsh) {X | ∃ Y' ∈ S, X = localizedDerivation (RingHom.ker epsh) Y'} := by
  induction hY using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [localizedDerivation_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [localizedDerivation_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have e : localizedDerivation (RingHom.ker epsh) (a • x) = algebraMap (ChartCompletion P.chart) (localizedCompletion P.chart epsh) a • localizedDerivation (RingHom.ker epsh) x :=
      Derivation.ext fun z => by rw [localizedDerivation_smul, Derivation.smul_apply, smul_eq_mul]
    rw [e]; exact Submodule.smul_mem _ _ hx

end Split

section Abstract

variable {k : Type u} [Field k] {O : Type u} [CommRing O] [Algebra k O] [IsLocalRing O] [IsNoetherianRing O]
  [IsRegularLocalRing O]

theorem isFreeFiniteStronglyGood_of_split (T M : Submodule O (Derivation k O O)) (v : Derivation k O O) (w : O) (G : Set (Derivation k O O))
    (hTeq : T = Submodule.span O {v} ⊔ M) (hMG : M = Submodule.span O G) (hMw : ∀ X ∈ M, X w = 0) (hvw : v w = 1)
    (hGv : ∀ X ∈ G, ⁅v, X⁆ = 0) (hinv : GoodLocus.IsInvolutive M) (hT : IsFreeFiniteStronglyGood T) : IsFreeFiniteStronglyGood M := by
  classical
  obtain ⟨hfree, hfin, hSG⟩ := hT
  have hvT : v ∈ T := by rw [hTeq]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)
  have hMT : M ≤ T := by rw [hTeq]; exact le_sup_right
  have hproj : ∀ X ∈ T, X - X w • v ∈ M := by
    intro X hX
    rw [hTeq] at hX
    obtain ⟨y, hy, m, hm, rfl⟩ := Submodule.mem_sup.mp hX
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have : (a • v + m) w = a := by
      rw [Derivation.add_apply, Derivation.smul_apply, hvw, hMw m hm, smul_eq_mul, mul_one, add_zero]
    rw [this, add_sub_cancel_left]
    exact hm
  let π : T →ₗ[O] M :=
    { toFun := fun X => ⟨(X : Derivation k O O) - (X : Derivation k O O) w • v, hproj X X.2⟩
      map_add' := fun X Y => Subtype.ext (by
        show ((X : Derivation k O O) + Y) - ((X : Derivation k O O) + Y) w • v = _ + _
        rw [Derivation.add_apply, add_smul, sub_add_sub_comm])
      map_smul' := fun a X => Subtype.ext (by
        show a • (X : Derivation k O O) - (a • (X : Derivation k O O)) w • v = a • ((X : Derivation k O O) - (X : Derivation k O O) w • v)
        rw [Derivation.smul_apply, smul_eq_mul, smul_sub, mul_smul]) }
  let ι' : M →ₗ[O] T := Submodule.inclusion hMT
  have hπι : π.comp ι' = LinearMap.id := by
    refine LinearMap.ext fun m => Subtype.ext ?_
    show (m : Derivation k O O) - (m : Derivation k O O) w • v = m
    rw [hMw m m.2, zero_smul, sub_zero]
  haveI := hfree
  haveI := hfin
  haveI : Module.Projective O M := Module.Projective.of_split ι' π hπι
  haveI hMfin : Module.Finite O M :=
    Module.Finite.of_surjective π (fun m => ⟨ι' m, by rw [← LinearMap.comp_apply, hπι, LinearMap.id_apply]⟩)
  haveI hMfree : Module.Free O M := Module.free_of_flat_of_isLocalRing
  haveI : Module.FinitePresentation O M := Module.finitePresentation_of_finite _ _
  let vv : G → M := fun x => ⟨x.1, by rw [hMG]; exact Submodule.subset_span x.2⟩
  have hvv : Submodule.span O (Set.range vv) = ⊤ := by
    apply Submodule.map_injective_of_injective M.injective_subtype
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    have : M.subtype ∘ vv = Subtype.val := rfl
    rw [this, Subtype.range_coe, hMG]
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat vv hvv
  haveI : Finite κ := Module.Finite.finite_basis b
  haveI : Fintype κ := Fintype.ofFinite κ
  let Yb := b.reindex (Fintype.equivFin κ)
  have hYG : ∀ j, ((Yb j : M) : Derivation k O O) ∈ G := by
    intro j
    have : (Yb j : M) = vv (a ((Fintype.equivFin κ).symm j)) := by
      rw [Module.Basis.reindex_apply, hb]
    rw [this]
    exact (a ((Fintype.equivFin κ).symm j)).2
  have hYw : ∀ j, ((Yb j : M) : Derivation k O O) w = 0 := fun j => hMw _ (Yb j).2
  have hYbr : ∀ j, ⁅v, ((Yb j : M) : Derivation k O O)⁆ = 0 := fun j => hGv _ (hYG j)
  have hL6 := GoodLocus.isStronglyGood_transversalSup_iff k O w v M Yb hvw hinv hYw hYbr
  have hSGiff := hL6.2.2.2.2.2.2.2.2.2
  rw [hTeq] at hSG
  exact ⟨hMfree, hMfin, hSGiff.mp hSG⟩

end Abstract

section PartL

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} (P : SliceChoices D) {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart}
  (hc : IsCompletionMap P.chart cmp) {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh)
  {uth : ChartCompletion P.chart} (hu : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω)

include hP hVh in
theorem localizedTransversal_mem_localizedCompletedLogDerivations : localizedDerivation (RingHom.ker epsh) Vh ∈ localizedCompletedLogDerivations P cmp epsh :=
  Submodule.subset_span ⟨P.normalizedDerivation, foliationLogDerivations_subset_chartFoliationLogDerivations P hP (v_mem_foliationLogDerivations P hP), Vh, hVh, rfl⟩

include hP in
theorem localizedCommutingLogDerivations_le : localizedCommutingLogDerivations P cmp Vh epsh ≤ localizedCompletedLogDerivations P cmp epsh := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨Y, hY, rfl⟩
  have h1 := localizedDerivation_mem_span (P := P) epsh hY.1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨W, ⟨θ, hθ, hW⟩, rfl⟩
  exact ⟨θ, foliationLogDerivations_subset_chartFoliationLogDerivations P hP hθ.1, W, hW, rfl⟩

include hP hc hVh hu in
theorem localizedCompletedLogDerivations_le_span_transversal_sup (hGG : IsFreeStronglyGoodAtCentreLocalization P.chart) :
    localizedCompletedLogDerivations P cmp epsh ≤ Submodule.span (localizedCompletion P.chart epsh) {localizedDerivation (RingHom.ker epsh) Vh} ⊔ localizedCommutingLogDerivations P cmp Vh epsh := by
  have h3 := completionFlatDerivationsDescription n ρ _ D P hP hGG cmp hc Vh hVh uth hu
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨θ, hθ, θh, hθh, rfl⟩
  obtain ⟨Y, hY, he⟩ := h3.2.2.2.2 θ hθ θh hθh
  have e : localizedDerivation (RingHom.ker epsh) θh = algebraMap (ChartCompletion P.chart) (localizedCompletion P.chart epsh) (θh uth) • localizedDerivation (RingHom.ker epsh) Vh +
      localizedDerivation (RingHom.ker epsh) Y := by
    conv_lhs => rw [he]
    rw [localizedDerivation_add]
    congr 1
    exact Derivation.ext fun z => by rw [localizedDerivation_smul, Derivation.smul_apply, smul_eq_mul]
  rw [SetLike.mem_coe, e]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    (Submodule.mem_sup_right (localizedDerivation_mem_span (P := P) epsh hY))

include hP hu in
theorem localizedCommutingLogDerivations_apply_sliceCoord : ∀ X ∈ localizedCommutingLogDerivations P cmp Vh epsh, X (algebraMap (ChartCompletion P.chart) (localizedCompletion P.chart epsh) uth) = 0 := by
  intro X hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    rw [localizedDerivation_algebraMap, completedSliceTangentDerivations_apply_ut_image_eq_zero P hP hu hY.1, map_zero]
  | zero => rfl
  | add x y _ _ hx hy => rw [Derivation.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [Derivation.smul_apply, hx, smul_zero]

include hP hc hVh hu in
theorem localizedTransversal_apply_sliceCoord : localizedDerivation (RingHom.ker epsh) Vh (algebraMap (ChartCompletion P.chart) (localizedCompletion P.chart epsh) uth) = 1 := by
  rw [localizedDerivation_algebraMap, (completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu).2.2.2.2.2.2.2.2, map_one]

include hP hc hVh hu in
theorem isInvolutive_localizedCommutingLogDerivations : GoodLocus.IsInvolutive (localizedCommutingLogDerivations P cmp Vh epsh) := by
  apply lie_mem_span_of_lie_mem_span
  rintro _ ⟨Y₁, h₁, rfl⟩ _ ⟨Y₂, h₂, rfl⟩
  rw [← localizedDerivation_lie]
  exact Submodule.subset_span ⟨_, lie_mem_flowInvariantDerivations P hP hc hVh hu h₁ h₂, rfl⟩

theorem lie_localizedTransversal_localizedCommuting_eq_zero : ∀ X ∈ {X | ∃ Y ∈ P.flowInvariantDerivations cmp Vh, X = localizedDerivation (RingHom.ker epsh) Y},
    ⁅localizedDerivation (RingHom.ker epsh) Vh, X⁆ = 0 := by
  rintro _ ⟨Y, hY, rfl⟩
  rw [← localizedDerivation_lie, hY.2, localizedDerivation_zero]

end PartL

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem logDerivationsSplitOffTransversal : LogDerivationsSplitOffTransversal k Ω := by
  intro n ρ E _ _ D P hP hGG cmp hc Vh hVh uth hu epsh heps hT
  have hTeq : localizedCompletedLogDerivations P cmp epsh = Submodule.span (localizedCompletion P.chart epsh) {localizedDerivation (RingHom.ker epsh) Vh} ⊔ localizedCommutingLogDerivations P cmp Vh epsh :=
    le_antisymm (localizedCompletedLogDerivations_le_span_transversal_sup P hP hc hVh hu epsh hGG)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (localizedTransversal_mem_localizedCompletedLogDerivations P hP hVh epsh)) (localizedCommutingLogDerivations_le P hP epsh))
  exact isFreeFiniteStronglyGood_of_split (localizedCompletedLogDerivations P cmp epsh) (localizedCommutingLogDerivations P cmp Vh epsh) _ _ _ hTeq rfl (localizedCommutingLogDerivations_apply_sliceCoord P hP hu epsh)
    (localizedTransversal_apply_sliceCoord P hP hc hVh hu epsh) (lie_localizedTransversal_localizedCommuting_eq_zero P epsh) (isInvolutive_localizedCommutingLogDerivations P hP hc hVh hu epsh) hT

end Foliation.AllRanks.Local.Slicing
