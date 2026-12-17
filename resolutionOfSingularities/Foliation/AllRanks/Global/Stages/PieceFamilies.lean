import Foliation.AllRanks.Global.Stages.LowInvariantPieceExists

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages Polynomial

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem localizedHom_mem {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n) (h : D.M) (hh : D.π h ≠ 0)
    (x : Localization.Away h) : localizedHom D h hh x ∈ awayE (normE (Algebra.adjoin k (Set.range D.π))) (D.π h) := by
  rw [← chart_localize_eq_awayE D h hh (isIntClosedInFracE_normE _)]
  exact self_le_normE _ (Algebra.subset_adjoin ⟨x, rfl⟩)

theorem spanIn_image_span {R : Type u} [CommRing R] (ψ : R →+* E) (Bh : Subalgebra k E) (hψ : ∀ x, ψ x ∈ Bh)
    (G : Set R) : spanIn Bh (ψ '' (Submodule.span R G : Set R)) = spanIn Bh {z | ∃ g ∈ G, ψ g ≠ 0 ∧ z = ψ g} := by
  apply le_antisymm
  · intro z hz
    have hz' : z ∈ Submodule.span Bh (ψ '' (Submodule.span R G : Set R)) := hz
    show z ∈ Submodule.span Bh {z | ∃ g ∈ G, ψ g ≠ 0 ∧ z = ψ g}
    clear hz
    refine Submodule.span_le.2 ?_ hz'
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ Submodule.span R G := hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem g hg =>
      by_cases h0 : ψ g = 0
      · rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨g, hg, h0, rfl⟩
    | zero => rw [_root_.map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [_root_.map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, _root_.map_mul]
      have := (Submodule.span Bh {z | ∃ g ∈ G, ψ g ≠ 0 ∧ z = ψ g}).smul_mem (⟨ψ c, hψ c⟩ : Bh) hx
      rwa [Algebra.smul_def] at this
  · intro z hz
    have hz' : z ∈ Submodule.span Bh {z | ∃ g ∈ G, ψ g ≠ 0 ∧ z = ψ g} := hz
    show z ∈ Submodule.span Bh (ψ '' (Submodule.span R G : Set R))
    refine Submodule.span_mono ?_ hz'
    rintro _ ⟨g, hg, -, rfl⟩
    exact ⟨g, Submodule.subset_span hg, rfl⟩

set_option maxHeartbeats 4000000 in
theorem rootPiece_family [IsAlgClosed E] {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    (F0 : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (hPres : P.IsPresentation K F0 X π)
    (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ) (j : Subalgebra k E → Set E) (a : sys.ι)
    (hSt : letI := algebraOfLe (P.base_le (sys.pair a));
      (sys.datum a).IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom)
    (h : (sys.datum a).M) (hh : (sys.datum a).π h ≠ 0) (Dh : Fin (sys.datum a).Δ.rank → IntDerivation (Localization.Away h))
    (hcomp : (sys.datum a).Δ.CompatibleDerivations (algebraMap (sys.datum a).M (Localization.Away h)) Dh)
    (ci : BlowupChartData (Localization.Away h) (sys.datum a).Δ.rank) (hci : ci.ChartHypotheses (localizedDatum (sys.datum a) h Dh) rfl v)
    (hw : ci.denominator = w) (hN : ci.exponent = N) (hwN : 0 < w * N)
    (hjB : j (awayE (sys.chart K a) ((sys.datum a).π h)) =
      spanIn (awayE (sys.chart K a) ((sys.datum a).π h)) (localizedHom (sys.datum a) h hh '' (ci.reesIdeal ci.exponent : Set (Localization.Away h))))
    (hjnz : ∃ f ∈ j (awayE (sys.chart K a) ((sys.datum a).π h)), f ≠ 0) :
    ∃ (T : Type) (_ : Fintype T) (Dn : T → StageDatum E (CS.admissibleCover (sys.pair a)) n) (ph t : T → E),
      (∀ x, (letI := algebraOfLe (P.base_le (sys.pair a));
          (Dn x).IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom) ∧
        IsPieceWith K sys v w N j a (Dn x) (ph x) (t x) ∧ ph x ≠ 0 ∧
        ph x ∈ j (awayE (sys.chart K a) ((sys.datum a).π h)) ∧ t x ^ (w * N) = ph x ∧
        stageDatumChart k (Dn x) = rootChart (awayE (sys.chart K a) ((sys.datum a).π h))
          (j (awayE (sys.chart K a) ((sys.datum a).π h))) (ph x) (t x)) ∧
      j (awayE (sys.chart K a) ((sys.datum a).π h)) = spanIn (awayE (sys.chart K a) ((sys.datum a).π h)) (Set.range ph) ∧
      Nonempty T := by
  classical
  haveI : IsNoetherianRing (sys.datum a).M := hSt.1.1
  haveI : IsNoetherianRing (Localization.Away h) :=
    IsLocalization.isNoetherianRing (Submonoid.powers h) _ inferInstance
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (ci.reesIdeal ci.exponent) : (ci.reesIdeal ci.exponent).FG)
  have hroot : ∀ y : E, ∃ z : E, z ^ (w * N) = y := fun y => IsAlgClosed.exists_pow_nat_eq y hwN
  choose rt hrt using hroot
  set G' := G.filter (fun F => localizedHom (sys.datum a) h hh F ≠ 0) with hG'
  let T := Fin G'.card
  let Fx : T → Localization.Away h := fun x => (G'.equivFin.symm x).1
  have hFx : ∀ x : T, Fx x ∈ G' := fun x => (G'.equivFin.symm x).2
  have hmem : ∀ x : T, Fx x ∈ ci.reesIdeal ci.exponent ∧ localizedHom (sys.datum a) h hh (Fx x) ≠ 0 := by
    intro x
    obtain ⟨hxG, hx0⟩ := Finset.mem_filter.1 (hFx x)
    exact ⟨hG ▸ Submodule.subset_span hxG, hx0⟩
  have hex : ∀ x : T, ∃ Dn : StageDatum E (CS.admissibleCover (sys.pair a)) n,
      (letI := algebraOfLe (P.base_le (sys.pair a));
        Dn.IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom) ∧
      IsRootChartPiece (sys.chart K a) j (sys.datum a) h hh Dh v w N Dn (localizedHom (sys.datum a) h hh (Fx x))
        (rt (localizedHom (sys.datum a) h hh (Fx x))) :=
    fun x => rootPiece_exists K P F0 X π hPres sys v w N j a hSt h hh Dh hcomp ci hci hw hN hjB (Fx x) (hmem x).1
      (hmem x).2 _ (hrt _)
  choose Dn hDn using hex
  have hψ := localizedHom_mem (k := k) (sys.datum a) h hh
  have hspan : j (awayE (sys.chart K a) ((sys.datum a).π h)) = spanIn (awayE (sys.chart K a) ((sys.datum a).π h))
      (Set.range (fun x : T => localizedHom (sys.datum a) h hh (Fx x))) := by
    rw [hjB, ← hG, spanIn_image_span (localizedHom (sys.datum a) h hh) (awayE (sys.chart K a) ((sys.datum a).π h)) hψ]
    congr 1
    ext z
    constructor
    · rintro ⟨g, hg, hg0, rfl⟩
      have hg' : g ∈ G' := Finset.mem_filter.2 ⟨hg, hg0⟩
      refine ⟨G'.equivFin ⟨g, hg'⟩, ?_⟩
      show localizedHom (sys.datum a) h hh (G'.equivFin.symm (G'.equivFin ⟨g, hg'⟩)).1 = _
      rw [Equiv.symm_apply_apply]
    · rintro ⟨x, rfl⟩
      exact ⟨Fx x, (Finset.mem_filter.1 (hFx x)).1, (Finset.mem_filter.1 (hFx x)).2, rfl⟩
  refine ⟨T, inferInstance, Dn, fun x => localizedHom (sys.datum a) h hh (Fx x), fun x => rt (localizedHom (sys.datum a) h hh (Fx x)),
    fun x => ?_, hspan, ?_⟩
  · obtain ⟨hSt1, hk⟩ := hDn x
    have hk' := hk
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hphj, hch⟩ := hk'
    exact ⟨hSt1, ⟨h, hh, Dh, hcomp, Or.inl hk⟩, (hmem x).2, hphj, hrt _, hch⟩
  · by_contra hne
    rw [not_nonempty_iff] at hne
    obtain ⟨f, hf, hf0⟩ := hjnz
    rw [hspan] at hf
    have hrng : Set.range (fun x : T => localizedHom (sys.datum a) h hh (Fx x)) = ∅ := by
      rw [Set.range_eq_empty_iff]; exact hne
    rw [hrng] at hf
    have hf' : f ∈ Submodule.span (awayE (sys.chart K a) ((sys.datum a).π h)) (∅ : Set E) := hf
    rw [Submodule.span_empty, Submodule.mem_bot] at hf'
    exact hf0 hf'

set_option maxHeartbeats 4000000 in
theorem lowInvPiece_family {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    (F0 : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (hPres : P.IsPresentation K F0 X π)
    (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ) (j : Subalgebra k E → Set E) (a : sys.ι)
    (hSt : letI := algebraOfLe (P.base_le (sys.pair a));
      (sys.datum a).IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom)
    (h : (sys.datum a).M) (hh : (sys.datum a).π h ≠ 0) (Dh : Fin (sys.datum a).Δ.rank → IntDerivation (Localization.Away h))
    (hcomp : (sys.datum a).Δ.CompatibleDerivations (algebraMap (sys.datum a).M (Localization.Away h)) Dh)
    (hk2 : ∀ P : Ideal (sys.datum a).M, P.IsPrime → (sys.datum a).Δ.ideal ≤ P → h ∉ P → InvariantLexLt ((sys.datum a).Δ.invariantAt P) v)
    (hwN : 1 ≤ w * N) (Js : ℚ → Ideal (sys.datum a).M)
    (hJs : ∀ P' : Ideal (sys.datum a).M, P'.IsPrime → ¬ ((sys.datum a).Δ.ideal ≤ P' ∧ InvariantLexLt v ((sys.datum a).Δ.invariantAt P')) →
      (((sys.datum a).Δ.ideal ≤ P' ∧ (sys.datum a).Δ.invariantAt P' = v → FiltrationEqAt P' Js ((sys.datum a).Δ.terminalReesAt P')) ∧
        (¬ ((sys.datum a).Δ.ideal ≤ P' ∧ (sys.datum a).Δ.invariantAt P' = v) → FiltrationTrivialAt P' Js)))
    (hjBh : j (awayE (sys.chart K a) ((sys.datum a).π h)) =
      spanIn (awayE (sys.chart K a) ((sys.datum a).π h)) ((sys.datum a).π '' (Js N : Set (sys.datum a).M))) :
    ∃ (T : Type) (_ : Fintype T) (Dn : T → StageDatum E (CS.admissibleCover (sys.pair a)) n) (ph t : T → E),
      (∀ x, (letI := algebraOfLe (P.base_le (sys.pair a));
          (Dn x).IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom) ∧
        IsPieceWith K sys v w N j a (Dn x) (ph x) (t x) ∧ ph x ≠ 0 ∧
        ph x ∈ j (awayE (sys.chart K a) ((sys.datum a).π h)) ∧ t x ^ (w * N) = ph x ∧
        stageDatumChart k (Dn x) = rootChart (awayE (sys.chart K a) ((sys.datum a).π h))
          (j (awayE (sys.chart K a) ((sys.datum a).π h))) (ph x) (t x)) ∧
      j (awayE (sys.chart K a) ((sys.datum a).π h)) = spanIn (awayE (sys.chart K a) ((sys.datum a).π h)) (Set.range ph) ∧
      Nonempty T := by
  have hlift : ∀ m, localizedHom (sys.datum a) h hh (algebraMap (sys.datum a).M (Localization.Away h) m) = (sys.datum a).π m :=
    fun m => IsLocalization.Away.lift_eq h (isUnit_iff_ne_zero.mpr hh) m
  have hψ := localizedHom_mem (k := k) (sys.datum a) h hh
  have hRker : (sys.datum a).Δ.ideal ≤ RingHom.ker (sys.datum a).π := hSt.2.2.2.2.2.2.1

  have h1 : (1 : E) ∈ j (awayE (sys.chart K a) ((sys.datum a).π h)) := by
    rw [hjBh]
    have hsub := spanIn_le_of_local (algebraMap (sys.datum a).M (Localization.Away h)) (sys.datum a).π
      (localizedHom (sys.datum a) h hh) hlift (awayE (sys.chart K a) ((sys.datum a).π h)) hψ (Js N) ⊤ (fun P hP hker => by
        right
        have hqP := Ideal.comap_isPrime (algebraMap (sys.datum a).M (Localization.Away h)) P
        have hker' : RingHom.ker (sys.datum a).π ≤ P.comap (algebraMap (sys.datum a).M (Localization.Away h)) := by
          intro m hm
          apply hker
          rw [RingHom.mem_ker, hlift]; exact hm
        have hRq := hRker.trans hker'
        have hhq : h ∉ P.comap (algebraMap (sys.datum a).M (Localization.Away h)) := by
          intro hmem
          have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h
          exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
        have hlt := hk2 _ hqP hRq hhq
        have hnot : ¬ ((sys.datum a).Δ.ideal ≤ P.comap (algebraMap (sys.datum a).M (Localization.Away h)) ∧
            InvariantLexLt v ((sys.datum a).Δ.invariantAt (P.comap (algebraMap (sys.datum a).M (Localization.Away h))))) :=
          fun hh' => not_invariantLexLt_swap_of_invariantLexLe (Or.inr hlt) hh'.2
        have hne : (sys.datum a).Δ.invariantAt (P.comap (algebraMap (sys.datum a).M (Localization.Away h))) ≠ v := by
          intro heq; rw [heq] at hlt; unfold InvariantLexLt at hlt; exact lt_irrefl _ hlt
        have hT := (hJs _ hqP hnot).2 (fun hh' => hne hh'.2)
        obtain ⟨z, hz, hzq⟩ := SetLike.not_le_iff_exists.1 (hT (N : ℚ))
        exact ⟨z, hz, hzq⟩)
    apply hsub
    exact Submodule.subset_span ⟨1, Submodule.mem_top, _root_.map_one _⟩
  have hjsub : j (awayE (sys.chart K a) ((sys.datum a).π h)) ⊆ awayE (sys.chart K a) ((sys.datum a).π h) := by
    rw [hjBh]
    refine spanIn_subset_of_subset ?_
    rintro _ ⟨m, -, rfl⟩
    exact subalgebra_le_awayE _ _ (self_le_normE _ (Algebra.subset_adjoin (Set.mem_range_self m)))
  obtain ⟨Dn, hSt1, hk⟩ := lowInvPiece_exists K P F0 X π hPres sys v w N j a hSt h hh Dh hcomp hk2 hwN h1 hjsub
  have hk' := hk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hch⟩ := hk'
  refine ⟨Unit, inferInstance, fun _ => Dn, fun _ => 1, fun _ => 1, fun _ => ⟨hSt1, ⟨h, hh, Dh, hcomp, Or.inr hk⟩,
    one_ne_zero, h1, one_pow _, hch⟩, ?_, ⟨()⟩⟩
  have hrng : Set.range (fun _ : Unit => (1 : E)) = {1} := Set.range_const
  rw [hrng]
  apply Set.Subset.antisymm
  · intro x hx
    have hxB := hjsub hx
    show x ∈ Submodule.span (awayE (sys.chart K a) ((sys.datum a).π h)) {(1 : E)}
    refine Submodule.mem_span_singleton.2 ⟨⟨x, hxB⟩, ?_⟩
    rw [Algebra.smul_def, mul_one]; rfl
  · intro x hx
    have hx' : x ∈ Submodule.span (awayE (sys.chart K a) ((sys.datum a).π h)) {(1 : E)} := hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
    rw [hjBh] at h1 ⊢
    have := (Submodule.span (awayE (sys.chart K a) ((sys.datum a).π h)) ((sys.datum a).π '' (Js N : Set (sys.datum a).M))).smul_mem c h1
    exact this

end Foliation.AllRanks.Global.Stages

end
