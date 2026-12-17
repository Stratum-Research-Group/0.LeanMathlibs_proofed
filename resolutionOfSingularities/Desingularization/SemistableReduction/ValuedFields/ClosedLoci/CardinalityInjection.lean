import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ClosedLocus
open scoped Topology TensorProduct
open Filter Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ClopenFiniteLocus

lemma exists_inj_of_le_encard {X : Type*} (s : Set X) (N : ℕ) (h : (N : ℕ∞) ≤ s.encard) :
    ∃ g : Fin N → X, Function.Injective g ∧ ∀ i, g i ∈ s := by
  obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq h
  have hfin : t.Finite := Set.finite_of_encard_eq_coe htc
  have hn : Nat.card t = N := by
    rw [Nat.card_coe_set_eq]
    have := hfin.cast_ncard_eq
    rw [htc] at this
    exact_mod_cast this
  have := hfin.to_subtype
  let eqv := (Finite.equivFin t).trans (finCongr hn)
  exact ⟨fun i => (eqv.symm i).1, Subtype.val_injective.comp eqv.symm.injective,
    fun i => hts (eqv.symm i).2⟩

variable {p j : ℕ} {P : Type u} [NormedField P] {G : GlobalFrame p j P} {β : Fin j → G.O} {Kh : Subfield G.E}
  {γ l : ℝ} (L : Level p G β Kh γ) {ι : Type u} {U : Ultrafilter ι} {zf : ι → (G.E ⊗[Kh] G.E → ℝ)}
  {Rz : ∀ α, Realization Kh l (zf α)} (D : UniformLimit (fun α => (Rz α).H) U)

theorem iUnion_eq_univ (hγ : 0 < γ) (hl0 : 0 ≤ l) (hlγ : l < γ ^ 2) {ρ s₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hs₀ : 0 < s₀) (N : ℕ) (ιf : ∀ α, G.E →+* (Rz α).H) (hι : ∀ α x, ‖ιf α x‖ = ‖x‖)
    (hb : ∀ α e T, L.point (ιf α) (Rz α).x e T → ‖e‖ ≤ ρ ∧ iso T ∧
      ∀ e' T', L.point (ιf α) (Rz α).x e' T' → e ≠ e' → s₀ ≤ ‖e - e'‖)
    (hc : ∀ α, (N : ℕ∞) ≤ {e | ∃ T, L.point (ιf α) (Rz α).x e T}.encard)
    (hcR : {e | ∃ T, L.point (D.φ.comp (D.family ιf fun α x => (hι α x).le)) (fun m => D.φ (D.pointVector m)) e T}.encard
      ≤ N)
    (e : Fin j → D.S) (T : G.E →+* D.S)
    (he : L.point (D.φ.comp (D.family ιf fun α x => (hι α x).le)) (fun m => D.φ (D.pointVector m)) e T) :
    ∃ (ef : ∀ α, Fin j → (Rz α).H) (Tf : ∀ α, G.E →+* (Rz α).H) (hTf : ∀ α x, ‖Tf α x‖ = ‖x‖),
      (∀ α, L.point (ιf α) (Rz α).x (ef α) (Tf α)) ∧ T = D.φ.comp (D.family Tf fun α x => (hTf α x).le) := by
  classical
  have hg : ∀ α, ∃ g : Fin N → (Fin j → (Rz α).H), Function.Injective g ∧
      ∀ i, g i ∈ {e | ∃ T, L.point (ιf α) (Rz α).x e T} := fun α => exists_inj_of_le_encard _ N (hc α)
  choose g hgi hgp using hg
  choose Tg hTg using hgp
  have hgb : ∀ α i m, ‖g α i m‖ ≤ ρ := fun α i => norm_le_of_forall_apply (hb α _ _ (hTg α i)).1
  have hTgi : ∀ α i x, ‖Tg α i x‖ = ‖x‖ := fun α i => (hb α _ _ (hTg α i)).2.1
  have hx : ∀ α m, ‖(Rz α).x m‖ ≤ l := fun α m => ((Rz α).gauss.1 m).le
  let eL : Fin N → Fin j → D.S := fun i m => D.φ (D.vector (fun α => g α i) ρ (fun α => hgb α i) m)
  have hpt : ∀ i, L.point (D.φ.comp (D.family ιf fun α x => (hι α x).le)) (fun m => D.φ (D.pointVector m)) (eL i)
      (D.φ.comp (D.family (fun α => Tg α i) fun α x => (hTgi α i x).le)) := fun i =>
    D.tendsto_point L hγ hl0 hlγ ιf hι (fun α => (Rz α).x) hx hρ0 hρ (fun α => g α i) (fun α => hgb α i)
      (fun α => Tg α i) (fun α => hTgi α i) (fun α => hTg α i)
  have hinj : Function.Injective eL := by
    intro i i' heq
    by_contra hne
    have hsep : ∀ α, ∃ m, s₀ ≤ ‖g α i m - g α i' m‖ := fun α => by
      have h := (hb α _ _ (hTg α i)).2.2 _ _ (hTg α i') (fun h => hne (hgi α h))
      by_contra hall
      push Not at hall
      have : ‖g α i - g α i'‖ < s₀ := (pi_norm_lt_iff hs₀).2 hall
      linarith
    obtain ⟨m, hm⟩ := (Ultrafilter.eventually_exists_iff (f := U)).1 (Eventually.of_forall hsep)
    have h1 : s₀ ≤ ‖D.φ (D.vector (fun α => g α i) ρ (fun α => hgb α i) m -
        D.vector (fun α => g α i') ρ (fun α => hgb α i') m)‖ :=
      D.le_norm_of_eval (hm.mono fun α h => by simpa using h)
    rw [map_sub] at h1
    have h2 := congrFun heq m
    simp only [eL] at h2
    rw [h2, sub_self, norm_zero] at h1
    linarith
  have hsub : Set.range eL ⊆ {e | ∃ T, L.point (D.φ.comp (D.family ιf fun α x => (hι α x).le))
      (fun m => D.φ (D.pointVector m)) e T} := fun _ ⟨i, hi⟩ => ⟨_, hi ▸ hpt i⟩
  have hrange : (Set.range eL).encard = N := by
    rw [← Set.image_univ, hinj.encard_image, Set.encard_univ]; simp
  have heq := (Set.finite_range eL).eq_of_subset_of_encard_le hsub (hcR.trans hrange.ge)
  obtain ⟨i, hi⟩ : e ∈ Set.range eL := heq ▸ ⟨T, he⟩
  refine ⟨fun α => g α i, fun α => Tg α i, fun α => hTgi α i, fun α => hTg α i, ?_⟩
  ext a
  rw [he.2.2 a, (hpt i).2.2 a, hi]

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ClopenFiniteLocus
