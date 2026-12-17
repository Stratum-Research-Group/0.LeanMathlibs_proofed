import Desingularization.SemistableReduction.SeriesFamilies.ComposeExpandRename
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeWords
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma dominates_trans {a b c : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates a b) (h2 : Desingularization.LogRegularModels.Dominates b c) : Desingularization.LogRegularModels.Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

lemma dominates_comap (i : K →ₐ[k] K') {R : Subalgebra k K} {z' : Subalgebra k K'}
    (h : Desingularization.LogRegularModels.Dominates z' (R.map i)) : Desingularization.LogRegularModels.Dominates (z'.comap i) R := by
  refine ⟨fun f hf => h.1 ⟨f, hf, rfl⟩, ?_⟩
  rintro f ⟨hfR, hfu⟩
  have hmem : i f ∈ R.map i := ⟨f, hfR, rfl⟩
  have hn : i f ∈ Desingularization.LogRegularModels.nonUnits (R.map i) := by
    refine ⟨hmem, ?_⟩
    rintro ⟨-, h0, ⟨g, hg, hgi⟩⟩
    apply hfu
    have hf0 : f ≠ 0 := fun e => h0 (by simp [e])
    refine ⟨hfR, hf0, ?_⟩
    have : g = f⁻¹ := by
      apply i.toRingHom.injective
      exact hgi.trans (map_inv₀ i f).symm
    exact this ▸ hg
  obtain ⟨h1, h2⟩ := h.2 hn
  refine ⟨h1, ?_⟩
  rintro ⟨hf0', hf0, hinv⟩
  apply h2
  refine ⟨h1, fun e => hf0 (i.toRingHom.injective (by simpa using e)), ?_⟩
  have : i f⁻¹ = (i f)⁻¹ := map_inv₀ i f
  rw [← this]
  exact hinv

lemma presentationsAt_mono {V : Desingularization.LogRegularModels.Model k K} (M : PresentationFamily V) {R R' : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates R' R)
    {p : LocalPresentation k K} (hp : p ∈ M.presentationsAt R) : p ∈ M.presentationsAt R' := by
  obtain ⟨j, rfl, R₀, hR₀, hd⟩ := hp
  exact ⟨j, rfl, R₀, hR₀, dominates_trans h hd⟩

lemma exists_injective_expand_eq_rename_of_inducesFixing {ι : Type} (i : K →ₐ[k] K') (v : ι → K') {p : LocalPresentation k K} {p' : LocalPresentation k K'} (h : InducesFixing i v p p') :
    ∃ e : Fin p.N → Fin p'.N, Function.Injective e ∧ ∀ f, p'.τ (i f) = rename e (map i.toRingHom (p.τ f)) := by
  obtain ⟨⟨hN, -, -, hc⟩, -⟩ := h
  refine ⟨Fin.cast hN.symm, Fin.cast_injective _, fun f => ?_⟩
  ext d
  have hd : d = Finsupp.mapDomain (Fin.cast hN.symm) (Finsupp.equivMapDomain (finCongr hN) d) := by
    rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    have : (Fin.cast hN.symm ∘ ⇑(finCongr hN)) = id := by funext x; simp
    rw [this, Finsupp.mapDomain_id]
  obtain ⟨hf, e⟩ := hc ⟨f, trivial⟩ d
  conv_rhs => rw [hd, coeff_mapDomain_rename (Fin.cast_injective _), coeff_map]
  exact e

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_composeList_lift {ι : Type} (i : K →ₐ[k] K') (v : ι → K') {V : Desingularization.LogRegularModels.Model k K} {V' : Desingularization.LogRegularModels.Model k K'}
    (R : Subalgebra k K) (z' : Subalgebra k K') (hz' : z' ∈ V') (hd : Desingularization.LogRegularModels.Dominates (z'.comap i) R) :
    ∀ (M : List (PresentationFamily V)) (M' : List (PresentationFamily V')) (l₀ : List (LocalPresentation k K)), LiftsChain i v M M' →
      List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) M l₀ →
      ∃ l₀' : List (LocalPresentation k K'), List.Forall₂ (fun (m' : PresentationFamily V') p' => p' ∈ m'.presentationsAt z') M' l₀' ∧
        ∃ e : (composeList l₀).σ → (composeList l₀').σ, Function.Injective e ∧
          (∀ f, (composeList l₀').τ (i f) = rename e (map i.toRingHom ((composeList l₀).τ f))) ∧
          ∀ a, (composeList l₀').τ (v a) = C (v a) := by
  intro M M' l₀ hL hF
  induction hL generalizing l₀ with
  | nil =>
    cases hF
    refine ⟨[], List.Forall₂.nil, (id : Empty → Empty), fun _ _ h => h, fun f => ?_, fun a => rfl⟩
    show C (i f) = rename (id : Empty → Empty) (map i.toRingHom (C f))
    rw [map_C, rename_C (e := (id : Empty → Empty)) Function.injective_id]
    rfl
  | @cons m m' M M' hmm' _ ih =>
    cases hF with
    | cons hp hF' =>
      rename_i p l₀
      obtain ⟨p', hp', hind⟩ := (hmm' z' hz').2 p (presentationsAt_mono m hd hp)
      obtain ⟨l₀', h', e, he, h1, h2⟩ := ih l₀ hF'
      obtain ⟨e₀, he₀, hτ⟩ := exists_injective_expand_eq_rename_of_inducesFixing i v hind
      refine ⟨p' :: l₀', List.Forall₂.cons hp' h', (Sum.map e₀ e : Fin p.N ⊕ (composeList l₀).σ → Fin p'.N ⊕ (composeList l₀').σ),
        Sum.map_injective.mpr ⟨he₀, he⟩, fun f => ?_, fun a => ?_⟩
      · show compExpand p'.τ (composeList l₀').τ (i f) = rename (Sum.map e₀ e) (map i.toRingHom (compExpand p.τ (composeList l₀).τ f))
        exact compExpand_map_eq_rename_map i.toRingHom he₀ he p.τ (composeList l₀).τ p'.τ (composeList l₀').τ (map_zero _) hτ h1 f
      · show compExpand p'.τ (composeList l₀').τ (v a) = C (v a)
        rw [compExpand_eq_rename_inl_of_eq_C _ _ _ (map_zero _) (h2 a), hind.2 a, rename_C Sum.inl_injective]

end
end Desingularization.SemistableReduction.BallFamilies.CubeWords
