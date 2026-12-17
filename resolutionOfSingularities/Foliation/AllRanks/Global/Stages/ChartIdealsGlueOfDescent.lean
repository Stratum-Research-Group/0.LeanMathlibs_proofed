import Foliation.AllRanks.Global.Stages.ChartIdealFamilies
import Foliation.AllRanks.Global.Stages.IdealDescent
import Foliation.AllRanks.Global.Stages.ZigzagInvariants
import Foliation.AllRanks.Global.Stages.StageDatumInvariant

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.AllRanks.Resolution

universe u

section Loc

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def localizationAtPrimeLift (B : Subalgebra k E) (Q : Ideal B) [Q.IsPrime] : Localization.AtPrime Q →+* E :=
  IsLocalization.lift (M := Q.primeCompl) (S := Localization.AtPrime Q) (g := B.val.toRingHom) (fun y => by
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    apply y.2
    have : (y : B) = 0 := Subtype.ext h0
    rw [this]
    exact Q.zero_mem)

theorem localizationAtPrimeLift_algebraMap (B : Subalgebra k E) (Q : Ideal B) [Q.IsPrime] (b : B) :
    Foliation.AllRanks.Global.Stages.localizationAtPrimeLift B Q (algebraMap B (Localization.AtPrime Q) b) = b :=
  IsLocalization.lift_eq _ _

theorem self_le_locE (B : Subalgebra k E) (Q : Ideal B) : B ≤ Foliation.AllRanks.Global.Stages.locE B Q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem localizationAtPrimeLift_mem_locE (B : Subalgebra k E) (Q : Ideal B) [Q.IsPrime] (t : Localization.AtPrime Q) :
    Foliation.AllRanks.Global.Stages.localizationAtPrimeLift B Q t ∈ Foliation.AllRanks.Global.Stages.locE B Q := by
  obtain ⟨⟨b, s⟩, hspec⟩ := IsLocalization.surj Q.primeCompl t
  have h1 := congrArg (Foliation.AllRanks.Global.Stages.localizationAtPrimeLift B Q) hspec
  simp only at h1
  rw [map_mul, Foliation.AllRanks.Global.Stages.localizationAtPrimeLift_algebraMap, Foliation.AllRanks.Global.Stages.localizationAtPrimeLift_algebraMap] at h1
  have hs0 : ((s : B) : E) ≠ 0 := by
    intro h0
    apply s.2
    have : (s : B) = 0 := Subtype.ext h0
    rw [this]
    exact Q.zero_mem
  have e : Foliation.AllRanks.Global.Stages.localizationAtPrimeLift B Q t = (b : E) * ((s : B) : E)⁻¹ := by
    rw [← h1, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
  rw [e]
  exact (Foliation.AllRanks.Global.Stages.locE B Q).mul_mem (Foliation.AllRanks.Global.Stages.self_le_locE B Q b.2) (Algebra.subset_adjoin (Or.inr ⟨s, s.2, rfl⟩))

theorem spanIn_image_eq_spanIn_image_map {M T : Type u} [CommRing M] [CommRing T] (L : Subalgebra k E) (ι : T →+* E)
    (hι : ∀ t, ι t ∈ L) (φ : M →+* T) (τ : M → E) (hτ : ∀ m, ι (φ m) = τ m) (I : Ideal M) :
    spanIn L (τ '' (I : Set M)) = spanIn L (ι '' ((I.map φ : Ideal T) : Set T)) := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨φ m, Ideal.mem_map_of_mem φ hm, hτ m⟩
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      rw [hτ]
      exact Submodule.subset_span ⟨m, hm, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      rw [smul_eq_mul, map_mul]
      have : ι t * ι x = (⟨ι t, hι t⟩ : L) • ι x := rfl
      rw [this]
      exact Submodule.smul_mem _ _ hx

theorem spanIn_subset_subalgebra_of_subset {R : Subalgebra k E} {S : Set E} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx =>
    show (r : E) * x ∈ R
    exact R.mul_mem r.2 hx

theorem spanIn_spanIn_of_le {R L : Subalgebra k E} (hRL : R ≤ L) (S : Set E) :
    spanIn L (spanIn R S) = spanIn L S := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      have : r • x = (⟨(r : E), hRL r.2⟩ : L) • x := rfl
      rw [this]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem spanIn_image_spanIn_of_autImage_le (K : IntermediateField k E) (σ : E ≃ₐ[K] E) {R L : Subalgebra k E}
    (hRL : Foliation.AllRanks.Global.Stages.autImage K σ R ≤ L) (S : Set E) :
    spanIn L (σ '' spanIn R S) = spanIn L (σ '' S) := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      have hr : σ (r : E) ∈ L := hRL (Subalgebra.mem_map.mpr ⟨r, r.2, rfl⟩)
      have : σ (r • x) = (⟨σ (r : E), hr⟩ : L) • σ x := by
        show σ ((r : E) * x) = σ (r : E) * σ x
        exact map_mul σ _ _
      rw [this]
      exact Submodule.smul_mem _ _ hx
  · apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Submodule.subset_span hx, rfl⟩

end Loc

section Loc2

theorem map_eq_terminalRees_or_top_of_not_invariantLexLt {M T : Type*} [CommRing M] [CommRing T] [IsLocalRing T] (Δ : DerivationDatum M) (φ : M →+* T)
    (C : ℚ → Ideal M) (v : List ℚ) (e : ℚ)
    (hC : ∀ P' : Ideal M, P'.IsPrime → ¬ (Δ.ideal ≤ P' ∧ InvariantLexLt v (Δ.invariantAt P')) →
      (Δ.ideal ≤ P' ∧ Δ.invariantAt P' = v → FiltrationEqAt P' C (Δ.terminalReesAt P')) ∧ (¬ (Δ.ideal ≤ P' ∧ Δ.invariantAt P' = v) → FiltrationTrivialAt P' C))
    (hU : ¬ (Δ.ideal ≤ (IsLocalRing.maximalIdeal T).comap φ ∧ InvariantLexLt v (Δ.invariantAt ((IsLocalRing.maximalIdeal T).comap φ)))) :
    (Δ.ideal ≤ (IsLocalRing.maximalIdeal T).comap φ ∧ Δ.invariantAt ((IsLocalRing.maximalIdeal T).comap φ) = v →
      (C e).map φ = (Δ.terminalReesAt ((IsLocalRing.maximalIdeal T).comap φ) e).map φ) ∧
    (¬ (Δ.ideal ≤ (IsLocalRing.maximalIdeal T).comap φ ∧ Δ.invariantAt ((IsLocalRing.maximalIdeal T).comap φ) = v) →
      (C e).map φ = ⊤) := by
  set q := (IsLocalRing.maximalIdeal T).comap φ with hq
  have hqp : q.IsPrime := Ideal.comap_isPrime φ _
  have hunit : ∀ u, u ∉ q → IsUnit (φ u) := fun u hu => by
    by_contra h
    exact hu ((IsLocalRing.mem_maximalIdeal _).mpr h)
  have hle : ∀ {A B : Ideal M}, (∀ y ∈ A, ∃ u ∉ q, u * y ∈ B) → A.map φ ≤ B.map φ := by
    intro A B h
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    obtain ⟨u, hu, huy⟩ := h y hy
    obtain ⟨w, hw⟩ := hunit u hu
    have h1 : φ (u * y) ∈ B.map φ := Ideal.mem_map_of_mem φ huy
    rw [map_mul, ← hw] at h1
    show φ y ∈ B.map φ
    have : φ y = ((w⁻¹ : Tˣ) : T) * ((w : T) * φ y) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ h1
  refine ⟨fun hz => ?_, fun hnz => ?_⟩
  · have hE := (hC q hqp hU).1 hz
    exact le_antisymm (hle (hE.1 e)) (hle (hE.2 e))
  · have hT := (hC q hqp hU).2 hnz
    obtain ⟨f, hf, hfq⟩ := SetLike.not_le_iff_exists.mp (hT e)
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem φ hf) (hunit f hfq)

theorem eq_of_equivInvariantPair {n : ℕ} {x y : List ℚ} (h : Foliation.AllRanks.Global.Stages.EquivInvariantPair (n, x) (n, y)) : x = y := by
  obtain ⟨k, k', h1, h2⟩ := h
  have hk : k = k' := by simpa using h1
  subst hk
  exact List.append_cancel_left h2

end Loc2

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

def chartIdealSpan {CS : Foliation.AllRanks.Global.Stages.ChartSystem k E K} {n : ℕ} (sys : Foliation.AllRanks.Global.Stages.StageSystem K CS n) (Js : (a : sys.ι) → ℚ → Ideal (sys.datum a).M)
    (N : ℕ) (a : sys.ι) : Set E :=
  spanIn (sys.chart K a) ((sys.datum a).π '' (Js a N : Set (sys.datum a).M))

theorem datum_pi_mem_chart {CS : Foliation.AllRanks.Global.Stages.ChartSystem k E K} {n : ℕ} (sys : Foliation.AllRanks.Global.Stages.StageSystem K CS n) (a : sys.ι) (m : (sys.datum a).M) :
    (sys.datum a).π m ∈ sys.chart K a :=
  Foliation.AllRanks.Global.Stages.self_le_normE _ (Algebra.subset_adjoin (Set.mem_range_self m))

theorem exists_ideal_eq_chartIdealSpan {CS : Foliation.AllRanks.Global.Stages.ChartSystem k E K} {n : ℕ} (sys : Foliation.AllRanks.Global.Stages.StageSystem K CS n) (Js : (a : sys.ι) → ℚ → Ideal (sys.datum a).M)
    (N : ℕ) (a : sys.ι) : ∃ I : Ideal (sys.chart K a), Foliation.AllRanks.Global.Stages.chartIdealSpan K sys Js N a = Foliation.AllRanks.Global.Stages.idealSet I := by
  have hS : (sys.datum a).π '' (Js a N : Set (sys.datum a).M) ⊆ sys.chart K a := by
    rintro _ ⟨m, -, rfl⟩
    exact Foliation.AllRanks.Global.Stages.datum_pi_mem_chart K sys a m
  refine ⟨(Submodule.span (sys.chart K a) ((sys.datum a).π '' (Js a N : Set (sys.datum a).M))).comap
    (Algebra.linearMap (sys.chart K a) E), ?_⟩
  ext x
  constructor
  · intro hx
    have hxR : x ∈ sys.chart K a := Foliation.AllRanks.Global.Stages.spanIn_subset_subalgebra_of_subset hS hx
    exact ⟨⟨x, hxR⟩, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

theorem exists_etale_nbhd_spanIn_chartIdealSpan_eq {CS : Foliation.AllRanks.Global.Stages.ChartSystem k E K} {ρ n : ℕ} {P : Foliation.AllRanks.Global.Stages.PresentationSystem K CS ρ n} {F : Submodule K (Derivation k K K)}
    {X : Model k K} {π : IdealSheaf k K}
    {Yi : Model k K} {sys : Foliation.AllRanks.Global.Stages.StageSystem K CS n} {v : List ℚ} (hsys : sys.IsStageSystem K P F X π Yi) (hmax : sys.IsMaxValue K v)
    (N : ℕ) (Js : (a : sys.ι) → ℚ → Ideal (sys.datum a).M) (hJ : ∀ a, Foliation.AllRanks.Global.Stages.ChartIdealFamilyClause K sys v a (Js a)) :
    ∀ a a' (σ : E ≃ₐ[K] E) (P'' : Ideal (Foliation.AllRanks.Global.Stages.fibreProductNormalization K (sys.chart K a) (sys.chart K a') σ)), P''.IsPrime →
      ∃ B'' : Subalgebra k E, ∃ Q'' : Ideal B'', Q''.IsPrime ∧
        Foliation.AllRanks.Global.Stages.fibreProductNormalization K (sys.chart K a) (sys.chart K a') σ ≤ B'' ∧ Foliation.AllRanks.Global.Stages.IsNormalDomE B'' ∧
        Foliation.AllRanks.Global.Stages.idealSet Q'' ∩ (Foliation.AllRanks.Global.Stages.fibreProductNormalization K (sys.chart K a) (sys.chart K a') σ : Set E) = Foliation.AllRanks.Global.Stages.idealSet P'' ∧
        Foliation.AllRanks.Global.Stages.IsEtaleOverAt (sys.chart K a) B'' (Foliation.AllRanks.Global.Stages.idealSet Q'') ∧ Foliation.AllRanks.Global.Stages.IsEtaleOverAt (Foliation.AllRanks.Global.Stages.autImage K σ (sys.chart K a')) B'' (Foliation.AllRanks.Global.Stages.idealSet Q'') ∧
        spanIn (Foliation.AllRanks.Global.Stages.locE B'' Q'') (Foliation.AllRanks.Global.Stages.chartIdealSpan K sys Js N a) = spanIn (Foliation.AllRanks.Global.Stages.locE B'' Q'') (σ '' Foliation.AllRanks.Global.Stages.chartIdealSpan K sys Js N a') := by
  intro a a' σ P'' hP
  obtain ⟨-, -, B'', Q'', hQ, hle, hnorm, hover, het1, het2, h, h', hz⟩ := hsys.2.2.2.2.1 a a' σ P'' hP
  refine ⟨B'', Q'', hQ, hle, hnorm, hover, het1, het2, ?_⟩
  letI := hQ
  have hc := Foliation.AllRanks.Global.Stages.zigzagPreservesInvariants.{u, u} _ _ hz

  let T := Localization.AtPrime Q''
  let φ : (sys.datum a).M →+* T :=
    (algebraMap B'' T).comp (((RingHom.id E).comp (sys.datum a).π).codRestrict B'' h)
  let φ' : (sys.datum a').M →+* T :=
    (algebraMap B'' T).comp (((σ.toAlgHom.toRingHom).comp (sys.datum a').π).codRestrict B'' h')
  have hφ : ∀ m, Foliation.AllRanks.Global.Stages.localizationAtPrimeLift B'' Q'' (φ m) = (sys.datum a).π m := fun m => Foliation.AllRanks.Global.Stages.localizationAtPrimeLift_algebraMap B'' Q'' _
  have hφ' : ∀ m, Foliation.AllRanks.Global.Stages.localizationAtPrimeLift B'' Q'' (φ' m) = σ ((sys.datum a').π m) := fun m => Foliation.AllRanks.Global.Stages.localizationAtPrimeLift_algebraMap B'' Q'' _
  let q := (IsLocalRing.maximalIdeal T).comap φ
  let q' := (IsLocalRing.maximalIdeal T).comap φ'
  have hinv : (sys.datum a).Δ.invariantAt q = (sys.datum a').Δ.invariantAt q' := Foliation.AllRanks.Global.Stages.eq_of_equivInvariantPair hc.1
  have hJeq : ((sys.datum a).Δ.terminalReesAt q N).map φ = ((sys.datum a').Δ.terminalReesAt q' N).map φ' := hc.2 N

  have hker : RingHom.ker (sys.datum a).π ≤ q := by
    intro m hm
    rw [RingHom.mem_ker] at hm
    have e : φ m = algebraMap B'' T ⟨(RingHom.id E) ((sys.datum a).π m), h m⟩ := rfl
    have : (⟨(RingHom.id E) ((sys.datum a).π m), h m⟩ : B'') = 0 := Subtype.ext (by
      show (RingHom.id E) ((sys.datum a).π m) = 0
      rw [RingHom.id_apply]
      exact hm)
    show φ m ∈ IsLocalRing.maximalIdeal T
    rw [e, this, map_zero]
    exact Ideal.zero_mem _
  have hker' : RingHom.ker (sys.datum a').π ≤ q' := by
    intro m hm
    rw [RingHom.mem_ker] at hm
    have e : φ' m = algebraMap B'' T ⟨(σ.toAlgHom.toRingHom) ((sys.datum a').π m), h' m⟩ := rfl
    have : (⟨(σ.toAlgHom.toRingHom) ((sys.datum a').π m), h' m⟩ : B'') = 0 := Subtype.ext (by
      show (σ.toAlgHom.toRingHom) ((sys.datum a').π m) = 0
      rw [hm, map_zero])
    show φ' m ∈ IsLocalRing.maximalIdeal T
    rw [e, this, map_zero]
    exact Ideal.zero_mem _
  have hqp : q.IsPrime := Ideal.comap_isPrime φ _
  have hqp' : q'.IsPrime := Ideal.comap_isPrime φ' _
  have hR : (sys.datum a).Δ.ideal ≤ q := le_trans (hsys.1 a).2.2.2.2.2.2.1 hker
  have hR' : (sys.datum a').Δ.ideal ≤ q' := le_trans (hsys.1 a').2.2.2.2.2.2.1 hker'
  have hU : ¬ ((sys.datum a).Δ.ideal ≤ q ∧ InvariantLexLt v ((sys.datum a).Δ.invariantAt q)) :=
    fun h2 => Foliation.AllRanks.Global.Stages.not_invariantLexLt_swap_of_invariantLexLe (hmax.2 a q hqp hker) h2.2
  have hU' : ¬ ((sys.datum a').Δ.ideal ≤ q' ∧ InvariantLexLt v ((sys.datum a').Δ.invariantAt q')) :=
    fun h2 => Foliation.AllRanks.Global.Stages.not_invariantLexLt_swap_of_invariantLexLe (hmax.2 a' q' hqp' hker') h2.2
  have M1 := Foliation.AllRanks.Global.Stages.map_eq_terminalRees_or_top_of_not_invariantLexLt (sys.datum a).Δ φ (Js a) v N (hJ a).2 hU
  have M2 := Foliation.AllRanks.Global.Stages.map_eq_terminalRees_or_top_of_not_invariantLexLt (sys.datum a').Δ φ' (Js a') v N (hJ a').2 hU'
  have key : (Js a N).map φ = (Js a' N).map φ' := by
    by_cases hv : (sys.datum a).Δ.invariantAt q = v
    · have hv' : (sys.datum a').Δ.invariantAt q' = v := hinv ▸ hv
      rw [M1.1 ⟨hR, hv⟩, M2.1 ⟨hR', hv'⟩]
      exact hJeq
    · have hv' : ¬ (sys.datum a').Δ.invariantAt q' = v := fun h2 => hv (hinv.trans h2)
      rw [M1.2 (fun h2 => hv h2.2), M2.2 (fun h2 => hv' h2.2)]

  have hcB : sys.chart K a ≤ B'' := fun x hx => hle (Foliation.AllRanks.Global.Stages.self_le_normE _ (Algebra.subset_adjoin (Or.inl hx)))
  have hcB' : Foliation.AllRanks.Global.Stages.autImage K σ (sys.chart K a') ≤ B'' := fun x hx => hle (Foliation.AllRanks.Global.Stages.self_le_normE _ (Algebra.subset_adjoin (Or.inr hx)))
  have hL := Foliation.AllRanks.Global.Stages.self_le_locE B'' Q''
  unfold Foliation.AllRanks.Global.Stages.chartIdealSpan
  rw [Foliation.AllRanks.Global.Stages.spanIn_spanIn_of_le (le_trans hcB hL), Foliation.AllRanks.Global.Stages.spanIn_image_spanIn_of_autImage_le K σ (le_trans hcB' hL),
    Foliation.AllRanks.Global.Stages.spanIn_image_eq_spanIn_image_map (Foliation.AllRanks.Global.Stages.locE B'' Q'') (Foliation.AllRanks.Global.Stages.localizationAtPrimeLift B'' Q'') (Foliation.AllRanks.Global.Stages.localizationAtPrimeLift_mem_locE B'' Q'') φ _ hφ (Js a N), key, ← Set.image_comp]
  exact (Foliation.AllRanks.Global.Stages.spanIn_image_eq_spanIn_image_map (Foliation.AllRanks.Global.Stages.locE B'' Q'') (Foliation.AllRanks.Global.Stages.localizationAtPrimeLift B'' Q'') (Foliation.AllRanks.Global.Stages.localizationAtPrimeLift_mem_locE B'' Q'') φ' (⇑σ ∘ ⇑(sys.datum a').π) hφ'
    (Js a' N)).symm

theorem exists_ne_zero_mem_chartIdealSpan {CS : Foliation.AllRanks.Global.Stages.ChartSystem k E K} {ρ n : ℕ} {P : Foliation.AllRanks.Global.Stages.PresentationSystem K CS ρ n} {F : Submodule K (Derivation k K K)}
    {X : Model k K} {π : IdealSheaf k K} {Yi : Model k K} {sys : Foliation.AllRanks.Global.Stages.StageSystem K CS n} {v : List ℚ} (hP : P.IsPresentation K F X π)
    (hsys : sys.IsStageSystem K P F X π Yi) (hmax : sys.IsMaxValue K v) (hfin : ¬ Foliation.AllRanks.Global.Stages.IsFinishedValue n v)
    (N : ℕ) (Js : (a : sys.ι) → ℚ → Ideal (sys.datum a).M) (hJ : ∀ a, Foliation.AllRanks.Global.Stages.ChartIdealFamilyClause K sys v a (Js a)) (a : sys.ι) :
    ∃ f ∈ Foliation.AllRanks.Global.Stages.chartIdealSpan K sys Js N a, f ≠ 0 := by
  let _ := Foliation.AllRanks.Global.Stages.algebraOfLe (P.base_le (sys.pair a))
  have hinv : (sys.datum a).Δ.invariantAt (RingHom.ker (sys.datum a).π) = List.replicate n 1 :=
    Foliation.AllRanks.Global.Stages.stageInvAllOnes.{u, u} (P.δ (sys.pair a)) (P.structConst (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a))
      (CS.chart (sys.pair a)).val.toRingHom (hP (sys.pair a)).1 Subtype.val_injective (P.polyAction (sys.pair a))
      (hP (sys.pair a)).2.1 (sys.datum a) (hsys.1 a)
  have hq : (RingHom.ker (sys.datum a).π).IsPrime := RingHom.ker_isPrime _
  have hne : (sys.datum a).Δ.invariantAt (RingHom.ker (sys.datum a).π) ≠ v := by
    intro h2
    apply hfin
    rw [← h2, hinv]
    exact List.prefix_refl _
  have hU : ¬ ((sys.datum a).Δ.ideal ≤ RingHom.ker (sys.datum a).π ∧ InvariantLexLt v ((sys.datum a).Δ.invariantAt (RingHom.ker (sys.datum a).π))) :=
    fun h2 => Foliation.AllRanks.Global.Stages.not_invariantLexLt_swap_of_invariantLexLe (hmax.2 a _ hq le_rfl) h2.2
  have hT := ((hJ a).2 _ hq hU).2 (fun h2 => hne h2.2)
  obtain ⟨f, hf, hfq⟩ := SetLike.not_le_iff_exists.mp (hT N)
  exact ⟨(sys.datum a).π f, Submodule.subset_span ⟨f, hf, rfl⟩, hfq⟩

theorem chartIdealsGlue_of_etaleDescentOfIdeals (Good : Foliation.AllRanks.Global.Stages.CoverGoodness k E) (hDesc : Foliation.AllRanks.Global.Stages.EtaleDescentOfIdeals.{u}) : Foliation.AllRanks.Global.Stages.ChartIdealsGlue Good := by
  intro hk h0 hE K hKE F X π V Y CS hCP ρ n P hP Yi sys hsys hW v hmax hfin N hN Js hJs
  obtain ⟨j, hj, hjA⟩ := hDesc hk h0 hE K hKE (sys.charts K) (Foliation.AllRanks.Global.Stages.chartIdealSpan K sys Js N)
    (fun a => ⟨Foliation.AllRanks.Global.Stages.exists_ideal_eq_chartIdealSpan K sys Js N a, Foliation.AllRanks.Global.Stages.exists_ne_zero_mem_chartIdealSpan K hP hsys hmax hfin N Js hJs a⟩)
    (fun a a' σ P'' hP'' => ⟨(hsys.2.2.2.2.1 a a' σ P'' hP'').1, (hsys.2.2.2.2.1 a a' σ P'' hP'').2.1⟩)
    (Foliation.AllRanks.Global.Stages.exists_etale_nbhd_spanIn_chartIdealSpan_eq K hsys hmax N Js hJs)
  exact ⟨j, hj, hjA⟩

end Foliation.AllRanks.Global.Stages

end
